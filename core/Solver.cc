/***************************************************************************************[Solver.cc]
Copyright (c) 2003-2006, Niklas Een, Niklas Sorensson
Copyright (c) 2007-2010, Niklas Sorensson

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the "Software"), to deal in the Software without restriction,
including without limitation the rights to use, copy, modify, merge, publish, distribute,
sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT
NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT
OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
**************************************************************************************************/

#include <math.h>

#include "mtl/Sort.h"
#include "core/Solver.h"

using namespace Minisat;

//=================================================================================================
// Options:


static const char* _cat = "CORE";

static DoubleOption  opt_var_decay         (_cat, "var-decay",   "The variable activity decay factor",            0.95,     DoubleRange(0, false, 1, false));
static DoubleOption  opt_clause_decay      (_cat, "cla-decay",   "The clause activity decay factor",              0.999,    DoubleRange(0, false, 1, false));
static DoubleOption  opt_random_var_freq   (_cat, "rnd-freq",    "The frequency with which the decision heuristic tries to choose a random variable", 0, DoubleRange(0, true, 1, true));
static DoubleOption  opt_random_seed       (_cat, "rnd-seed",    "Used by the random variable selection",         91648253, DoubleRange(0, false, HUGE_VAL, false));
static IntOption     opt_ccmin_mode        (_cat, "ccmin-mode",  "Controls conflict clause minimization (0=none, 1=basic, 2=deep)", 2, IntRange(0, 2));
static IntOption     opt_phase_saving      (_cat, "phase-saving", "Controls the level of phase saving (0=none, 1=limited, 2=full)", 2, IntRange(0, 2));
static BoolOption    opt_rnd_init_act      (_cat, "rnd-init",    "Randomize the initial activity", false);
static BoolOption    opt_luby_restart      (_cat, "luby",        "Use the Luby restart sequence", true);
static IntOption     opt_restart_first     (_cat, "rfirst",      "The base restart interval", 100, IntRange(1, INT32_MAX));
static DoubleOption  opt_restart_inc       (_cat, "rinc",        "Restart interval increase factor", 2, DoubleRange(1, false, HUGE_VAL, false));
static DoubleOption  opt_garbage_frac      (_cat, "gc-frac",     "The fraction of wasted memory allowed before a garbage collection is triggered",  HUGE_VAL, DoubleRange(0, false, HUGE_VAL, false));
static BoolOption    opt_validate          (_cat, "validate",    "Validate UNSAT answers", false);


static void printClause (Clause const &c)
{
  for (int i = 0; i < c.size (); ++i)
    printf ("%s%d ", sign (c[i]) ? "-" : "", var (c[i]));
  printf ("\n");
}


//=================================================================================================
// Constructor/Destructor:

Solver::Solver() :

    // Parameters (user settable):
    //
    verbosity        (0)
  , var_decay        (opt_var_decay)
  , clause_decay     (opt_clause_decay)
  , random_var_freq  (opt_random_var_freq)
  , random_seed      (opt_random_seed)
  , luby_restart     (opt_luby_restart)
  , ccmin_mode       (0)
  , phase_saving     (opt_phase_saving)
  , rnd_pol          (false)
  , rnd_init_act     (opt_rnd_init_act)
  , garbage_frac     (opt_garbage_frac)
  , restart_first    (opt_restart_first)
  , restart_inc      (opt_restart_inc)
  , validate         (opt_validate)

    // Parameters (the rest):
    //
  , learntsize_factor((double)1/(double)3), learntsize_inc(1.1)

    // Parameters (experimental):
    //
  , learntsize_adjust_start_confl (100)
  , learntsize_adjust_inc         (1.5)

    // Statistics: (formerly in 'SolverStats')
    //
  , solves(0), starts(0), decisions(0), rnd_decisions(0), propagations(0), conflicts(0)
  , dec_vars(0), clauses_literals(0), learnts_literals(0), max_literals(0), tot_literals(0)

  , max_a_id(-1)

  , ok                 (true)
  , cla_inc            (1)
  , var_inc            (1)
  , watches            (WatcherDeleted(ca))
  , qhead              (0)
  , phead (0)
  , simpDB_assigns     (-1)
  , simpDB_props       (0)
  , order_heap         (VarOrderLt(activity, max_a_id, shared))
  , progress_estimate  (0)
  , remove_satisfied   (true)

    // Resource constraints:
    //
  , conflict_budget    (-1)
  , propagation_budget (-1)
  , asynch_interrupt   (false)
{}


Solver::~Solver()
{
}

struct scopped_validate
{
  Solver &m_s;
  bool m_validate;
  
  scopped_validate (Solver &s, bool validate) : m_s (s) 
  {
    m_validate = m_s.validate;
    m_s.validate = validate;
  }
  ~scopped_validate () { m_s.validate = m_validate; }
};
  

bool Solver::valid ()
{
  if (!validate) return true;
  assert (!ok);

  // -- turn validate mode off temporarily so that the proof is not
  // -- logged while validation is hapenning
  scopped_validate sv(*this, false);
  
  if (proof.size () == 0) return true;


  // -- mark variables that have core literals on the trail
  core_vars.clear ();
  core_vars.growTo (nVars (), false);

  // -- final conflict clause is in the core
  Clause &last = ca [proof.last ()];
  last.core (1);
  // -- mark all reasons for the final conflict as core
  for (int i = 0; i < last.size (); i++)
    {
      // -- validate that the clause is really a conflict clause
      if (value (last [i]) != l_False) return false;
      markCore (var (last [i]));
    }

  int trail_sz = trail.size ();
  ok = true;
  // -- move back through the proof, shrinking the trail and
  // -- validating the clauses
  for (int i = proof.size () - 2; i >= 0; i--)
    {
      if (verbosity >= 2) fflush (stdout);
      CRef cr = proof [i];
      assert (cr != CRef_Undef);
      Clause &c = ca [cr];
      
      //if (verbosity >= 2) printf ("Validating lemma #%d ... ", i);

      // -- resurect deleted clauses
      if (c.mark () == 1)
        {
          // -- undelete
          c.mark (0);
          Var x = var (c[0]);
          // -- check if this was a reason clause
          if (c.size () > 1 && 
              value (c[0]) == l_True &&
              reason (x) == CRef_Undef)
            {
              assert (0);
              // -- check that the clause is unit under current assignment
              bool unit = true;
              for (int j = 1; unit && j < c.size (); j++)
                unit = (value(c[j]) == l_False);
              if (unit) 
                {
                  // -- check that the clause is unit at the time c[0]
                  // -- is assigned
                  for (int j = 1; j < c.size (); j++) seen [var (c[j])] = 1;
                  
                  // -- check if all assigned literals of c appear before c[0]
                  bool dummy = false;
                  for (int j = trail.size () - 1; !dummy && j >= 0; j--)
                    {
                      Var y = var (trail [j]);
                      if (y == var (c[0])) break;
                      dummy = (seen [y] == 1);
                    }
                  
                  if (!dummy)
                    {
                      // -- make into a reason
                      vardata [x].reason = cr;
                      // -- mark as core if the variable was core
                      if (core_vars [x]) 
                        { 
                          c.core (1);
                          core_vars [x] = false;
                        }
                    }

                  for (int j = 1; j < c.size (); j++) seen [var (c[j])] = 0;
                }              
            }
          // -- if non-unit clause, attach it
          if (c.size () > 1) attachClause (cr);
          else // -- if unit clause, enqueue it
            { 
              bool res = enqueue (c[0], cr);
              assert (res);
            }
          if (verbosity >= 2) printf ("^");
          continue;
        }

      // -- detach the clause
      if (locked (c))
        {
          // -- undo the bcp
          while (trail[trail_sz - 1] != c[0]) 
            {
              Var x = var (trail [trail_sz - 1]);
              assigns [x] = l_Undef;
              insertVarOrder (x);
              trail_sz--;

              CRef r = reason (x);
              assert (r != CRef_Undef || !core_vars[x]);
              // -- mark literals of core clause as core
              if (r != CRef_Undef && ca [r].core ())
                {
                  Clause &rc = ca [r];
                  for (int j = 1; j < rc.size (); ++j)
                    markCore (var (rc [j]));
                }
            }
          assert (c[0] == trail [trail_sz - 1]);
          // -- unassign the variable
          assigns [var (c[0])] = l_Undef;
          // -- put it back in order heap in case we want to restart
          // -- solving in the future
          insertVarOrder (var (c[0]));
          trail_sz--;
        }
      // -- unit clauses don't need to be detached from watched literals
      if (c.size () > 1) detachClause (cr);
      // -- mark clause deleted
      c.mark (1);

            
      if (c.core () == 1)
        {
          assert (value (c[0]) == l_Undef);
          // -- put trail in a good state
          trail.shrink (trail.size () - trail_sz);
          qhead = trail.size ();
          trail_lim [0] = trail.size ();
          if (verbosity >= 2) printf ("V");
          if (!validLemma (cr)) return false;
        }
      else if (verbosity >= 2) printf ("-");

      
    }
  if (verbosity >= 2) printf ("\n");

  // find core clauses in the rest of the trail
  for (int i = trail.size () - 1; i <= 0; --i)
    {
      assert (reason (var (trail [i])) != CRef_Undef);
      Clause &c = ca [reason (var (trail [i]))];
      // -- if c is core, mark all clauses it depends as core
      if (c.core () == 1)
        for (int j = 1; j < c.size (); ++j)
          markCore (var (c[j]));
    }

  printf ("Finished validation\n");
  /// start validation
  return true;
}

bool Solver::validLemma (CRef cr)
{
  assert (decisionLevel () == 0);
  assert (ok);
  
  Clause &lemma = ca [cr];
  assert (lemma.core ());
  assert (!locked (lemma));

  // -- go to decision level 1
  newDecisionLevel ();
  //bool hasUndef = false;
  for (int i = 0; i < lemma.size (); ++i)
    {
      //  hasUndef = hasUndef || value (lemma [i]) == l_Undef;
      // -- using checked enqueue because some literals
      // -- might already by on the trail
      enqueue (~lemma [i]);
    }
  //  assert (hasUndef);
  
  // -- go to decision level 2
  newDecisionLevel ();
  
  CRef confl = propagate ();
  if (confl == CRef_Undef) 
    { 
      printf ("No Conflict from propagate()\n");
      return false;
    }
  Clause &conflC = ca [confl];
  conflC.core (1);
  for (int i = 0; i < conflC.size (); ++i)
    {
      Var x = var (conflC [i]);
      // -- if the variable got value by propagation, 
      // -- mark it to be unrolled
      if (level (x) > 1) seen [x] = 1;
      else if (level (x) <= 0) markCore (x);
    }

  for (int i = trail.size () - 1; i >= trail_lim[1]; i--)
    {
      Var x = var (trail [i]);
      if (!seen [x]) continue;
      
      seen [x] = 0;
      assert (reason (x) != CRef_Undef);
      Clause &c = ca [reason (x)];
      c.core (1);

      assert (value (c[0]) == l_True);
      // -- for all other literals in the reason
      for (int j = 1; j < c.size (); ++j)
        {
          Var y = var (c [j]);
          assert (value (c [j]) == l_False);

          // -- if the literal is assigned at level 2, 
          // -- mark it for processing
          if (level (y) > 1) seen [y] = 1;
          // -- else if the literal is assigned at level 0,
          // -- mark its reason clause as core
          else if (level (y) <= 0)
            // -- mark the reason for y as core
            markCore (y);
        }
    }
  // reset
  cancelUntil (0);
  ok = true;
  return true;

}
/// replays the final proof from the leaves to the empty clause
/// precondition: Solver::validate() has been ran
CRef Solver::replay ()
{
  if (verbosity >= 2) printf ("REPLAYING: ");
  CRef confl = propagate (true);
  // -- assume that initial clause database is consistent
  assert (confl == CRef_Undef);
  
  if (!validate) return true;

  // -- turn validate mode off temporarily so that the proof is not
  // -- logged while validation is hapenning
  // -- we need purity marks in uncheckedEnqueue
  // scopped_validate sv(*this, false);

  if (proof.size () == 0) return CRef_Undef;

  for (int i = 0; i < proof.size (); ++i)
    {
      if (verbosity >= 2) fflush (stdout);
      
      CRef cr = proof [i];
      assert (cr != CRef_Undef);
      Clause &c = ca [cr];

      // -- delete clause that was deleted before (except for locked clauses)
      if (c.mark () == 0 && !locked (c))
        {
          if (c.size () > 1) detachClause (cr);
          c.mark (1);
          if (verbosity >= 2) printf ("-");
          continue;
        }
      // -- if current clause is not core or already present, continue
      if (c.core () == 0 || c.mark () == 0) 
        {
          if (verbosity >= 2) printf ("-");
          continue;
        }
      
      
      if (verbosity >= 2) printf ("v");
      
      // -- at least one literal must be undefined
      assert (value (c[0]) == l_Undef);

      newDecisionLevel (); // decision level 1
      for (int j = 0; j < c.size (); ++j) enqueue (~c[j]);
      newDecisionLevel (); // decision level 2
      CRef p = propagate (true);
      assert (p != CRef_Undef);
      // -- XXX Here can run analyze() to rebuild the resolution
      // -- proof, extract interpolants, etc.
      // -- trail at decision level 0 is implied by the database
      // -- trail at decision level 1 are the decision forced by the clause
      // -- trail at decision level 2 is derived from level 1

      // undo
      cancelUntil (0);
      
      // -- undelete the clause and attach it to the database
      c.mark (0);
      // -- if unit clause, add to trail and propagate
      if (c.size () <= 1 || value (c[1]) == l_False) 
        {
          uncheckedEnqueue (c[0], cr);
          confl = propagate (true);
          // -- if got a conflict at level 0, bail out
          if (confl != CRef_Undef) break;

        }
      else attachClause (cr);
    }

  if (verbosity >= 2)
    {
      printf ("\n");
      fflush (stdout);
    }
 
  if (confl != CRef_Undef) printf ("Replay was successful\n");
  return confl;
}

void Solver::interpolate ()
{
  if (verbosity >= 2) printf ("INTERPOLATING: ");
  CRef confl = propagate (true);
  // -- assume that initial clause database is consistent
  assert (confl == CRef_Undef);
  
  assert (validate);
  assert (proof.size () > 0);

  itpTrail ();

  for (int i = 0; i < proof.size (); ++i)
    {
      if (verbosity >= 2) fflush (stdout);
      
      CRef cr = proof [i];
      assert (cr != CRef_Undef);
      Clause &c = ca [cr];

      // -- delete clause that was deleted before (except for locked clauses)
      if (c.mark () == 0 && !locked (c))
        {
          if (c.size () > 1) detachClause (cr);
          c.mark (1);
          if (verbosity >= 2) printf ("-");
          continue;
        }
      // -- if current clause is not core or already present, continue
      if (c.core () == 0 || c.mark () == 0) 
        {
          if (verbosity >= 2) printf ("-");
          continue;
        }
      
      
      if (verbosity >= 2) printf ("v");
      
      // -- at least one literal must be undefined
      assert (value (c[0]) == l_Undef);

      if (!c.pure ())
        {
          if (verbosity >= 3) printf ("interpolate: impure learnt clause\n");
          newDecisionLevel (); // decision level 1
          for (int j = 0; j < c.size (); ++j) enqueue (~c[j]);
          newDecisionLevel (); // decision level 2
          CRef p = propagate (true);
          assert (p != CRef_Undef);
          // -- XXX Here can run analyze() to rebuild the resolution
          // -- proof, extract interpolants, etc.
          // -- trail at decision level 0 is implied by the database
          // -- trail at decision level 1 are the decision forced by the clause
          // -- trail at decision level 2 is derived from level 1
          

          if (c.part () == 0 && ca[p].part () == 0)
            {
              if (verbosity >= 3) printf ("Got A clause to interpolate\n");
              cr = purifyReason (p, cr);
              // -- undelete c, it is virtually replaced by ca[cr]
              c.mark (0);
              if (verbosity >= 4)
                {
                  printClause (c);
                  printf ("Interpolated into\n");
                  printClause (ca [cr]);
                }
            }
          else
            {
              printf ("Got B clause to analyze and interpolate:\n");
              analyzeItp (p, itp);
            }
          // undo
          cancelUntil (0);
        }

      // cr may have changed, so we get a new reference to it
      // from this point on, 'c' is invalid and 'nc' should be used instead
      Clause &nc = ca [cr];
      // -- undelete the clause and attach it to the database
      nc.mark (0);
      // -- if unit clause, add to trail and propagate
      if (nc.size () <= 1 || value (nc[1]) == l_False) 
        {
          //assert (nc.size () == 1 && "Remove this assert");
#ifndef NDEBUG
          if (nc.size () > 1)
            for (int i = 1; i < nc.size (); ++i)
              assert (value (nc[i]) == l_False);
#endif
          uncheckedEnqueue (nc[0], cr);
          confl = propagate (true);
          if (confl == CRef_Undef) itpTrail ();
          // -- if got a conflict at level 0, bail out
          if (confl != CRef_Undef) break;

        }
      else attachClause (cr);
    }

  if (verbosity >= 2)
    {
      printf ("\n");
      fflush (stdout);
    }

  assert (confl != CRef_Undef);
  Clause &cc = ca[confl];
  if (verbosity >= 3) printf ("Analyzing empty clause\n");
  if (cc.part () == 0)
    {
      confl = purifyReason (confl);
      itp.push (confl);
    }
  else
    {
      for (int i = 0; i < cc.size (); ++i)
        {
          Var x = var (cc[i]);
          if (ca [reason (x)].part () == 0)
            {
              if (verbosity >= 3)
                printf ("ITP CLS (2): %d\n", reason (x));
              itp.push (reason (x));
            }
        }
    }
  
  if (confl != CRef_Undef) printf ("Interpolate was successful\n");
}



void Solver::_interpolate (vec<CRef> &itp)
{
  assert (validate);
  // -- purification head
  int phead = 0;

  if (proof.size () == 0) return;

  CRef confl = propagate ();
  assert (confl == CRef_Undef);
  phead = purifyCore (phead, itp);
  

  for (int i = 0; i < proof.size (); ++i)
    {
      CRef cr = proof [i];
      Clause *c = ca.lea (cr);
      
      // -- delete clause that was deleted before (except for locked clauses)
      if (c->mark () == 0 && !locked (*c))
        {
          detachClause (cr);
          c->mark (1);
          continue;
        }
      // -- if current clause is not core or already present, continue
      if (c->core () == 0 || c->mark () == 0) continue;
      
      if (!c->pure ())
        {
          newDecisionLevel ();
          for (int j = 0; j < c->size (); ++j) enqueue (~(*c)[j]);
          newDecisionLevel ();
          CRef p = propagate ();
          assert (p != CRef_Undef);
          
          // -- if impure part0 clause, purify 
          if (c->part () == 0 && ca[p].part () == 0)
            cr = purifyClause (p, cr);
          else // if impure part1 clause, interpolate
            analyzeItp (p, itp);
          c = ca.lea (cr);
          cancelUntil (0);
        }
      
      if (c->size () <= 1 || value ((*c)[1]) == l_False)
        {
          uncheckedEnqueue (*c[0], cr);
          confl = propagate ();
          phead = purifyCore (phead, itp);
          if (confl != CRef_Undef)  break;
        }   
      else
        {
          attachClause (cr);
          c->mark (0);
        }
      
    }
  assert (confl != CRef_Undef);
  
  // -- interpolate the last conflict
  Clause *conflC = ca.lea (confl);

  // -- ensure the conflict clause is pure if from part0
  if (conflC->part () == 0)
    {
      confl = purifyClause (confl);
      conflC = ca.lea (confl);
      itp.push (confl);
    }  
  else 
    {
      for (int i = 0; i < conflC->size (); ++i)
        {
          Var x = var (*conflC[i]);
          Clause &r = ca [reason (x)];

          if (r.part () == 0) itp.push (reason (x));
        }
    }  
}

void Solver::analyzeItp (CRef confl, vec<CRef> &out_itp)
{
  Lit p = lit_Undef;
  int pathC = 0;
  int index = trail.size () - 1;
  
  while (true)
    {
      assert (confl != CRef_Undef);
      Clause *c = ca.lea (confl);

      // if part0 clause, purify (if necessary) and add to the interpolant
      if (c->part () == 0)
        {
          if (!c->pure ())
            {
              if (verbosity >= 4)
                {
                  printf ("Purifying in analyzeItp: %d\n", confl);
                  printClause (*c);
                }
              confl = purifyReason (confl);
              c = ca.lea (confl);
              if (verbosity >= 4)
                {
                  printf ("After pure: %d: ", confl);
                  printClause (*c);
                }
            }
          assert (confl != CRef_Undef);
          if (verbosity >= 3) printf ("ITP CLS (1): %d\n", confl);
          out_itp.push (confl);
          // -- can mark confl as pure part1 at this point
        }
      
      for (int j = (p == lit_Undef ? 0 : 1); j < c->size (); ++j)
        {
          Lit q = *c[j];
          if (!seen [var (q)] && level (var (q)) > 0)
            if (level (var(q)) >= decisionLevel ())
              {
                seen [var (q)] = 1;
                pathC++;
              }
        }

      if (pathC <= 0) break;          
      while (!seen [var (trail [index--])]);
          
      p = trail [index + 1];
      confl = reason (var (p));
      seen [var (p)] = 0;
      pathC--;
      
    }
}

void Solver::itpTrail ()
{
  if (verbosity >= 3) printf ("itpTrail\n");
  if (phead >= trail.size ()) return;

  for (int i = phead; i < trail.size (); ++i)
    {
      Var x = var (trail [i]);
      assert (level (x) == 0);
      CRef cr = reason (x);
      Clause *c = ca.lea (cr);
      
      if (!c->core ()) continue;
      
      /** core clause **/

      // pure unit literal. it is its own reason
      if (pure_vars [x])
        {
          if (c->size () >= 1)
            {
              if (verbosity >= 3) printf ("Fixing pure unit\n");
              add_tmp.clear ();
              add_tmp.push (*c[0]);
              cr = ca.alloc (add_tmp, c->learnt ());
              c = ca.lea (cr);
              c->pure (true);
              c->part (part_vars [x]);
              c->mark (0);
              c->core (1);
              vardata [x].reason = cr;
            }
        }
      else if (c->part () == 0)
        {
          if (verbosity >= 3) 
            printf ("itpTrail: part0 clause: %d, sz:%d\n", cr, c->size ());

          add_tmp.clear ();
          pure_todo.clear ();
          add_tmp.push (*c[0]);
          bool dirty = false;
          
          for (int j = 1; j < c->size (); j++)
            {
              Var y = var (*c[j]);
              if (pure_seen [y]) continue;

              if (part_vars [y] == 1) 
                {
                  assert (shared [y]);
                  pure_seen [y] = 1;
                  add_tmp.push (*c[j]);
                }
              else if (pure_vars [y])
                {
                  dirty = true;
                  continue;
                }
              else 
                {
                  pure_seen [y] = 1;
                  dirty = true;
                  pure_todo.push (*c[j]);
                  // part0 impure , resolve with reason
                  CRef rr = reason (y);
                  Clause &r = ca [rr];
                  for (int k = 1; k < r.size (); ++k)
                    if (!pure_seen [var (r[k])])
                      add_tmp.push (r[k]);
                }
            }
          
          for (int j = 0; j < add_tmp.size (); ++j)
            pure_seen [var (add_tmp [j])] = 0;
          
          if (dirty)
            {
              for (int j = 0; j < pure_todo.size (); ++j)
                pure_seen [var (pure_todo [j])] = 0;
              pure_todo.clear ();

              if (verbosity >= 3) printf ("itpTrail: purify part0 reason\n");
              cr = ca.alloc (add_tmp, c->learnt ());
              c = ca.lea (cr);
              c->core (1);
              c->mark (0);
              c->part (0);
              c->pure (true);
              vardata[x].reason = cr;
              add_tmp.clear ();
            }
          else
            if (verbosity >= 3) 
              printf ("itpTrail: part0 clause already pure\n");
        }
      else 
        {
          if (verbosity >= 3) 
            printf ("itpTrail: part1 clause: %d, sz:%d, core:%d, pure=%d\n", 
                    cr, c->size (), c->core (), c->pure ());

          assert (c->part () == 1);
          assert (c->core ());
          for (int j = 1; j < c->size (); ++j)
            {
              Var y = var (*c[j]);
              assert (reason(y) != CRef_Undef);
              if (!ca [reason (y)].core ())
                printf ("\nNot in core var: %d reason %d\n", y, reason (y));
              assert (ca [reason (y)].core ());
              
              if (part_vars [y] == 0)
                {
                  assert (shared [y]);
                  itp.push (reason (y));
                  if (verbosity >= 3)
                    printf ("itpTrail: got interpolant: %d\n", reason (y));
                }
            }    
        }
    }
  
  phead = trail.size ();
}

int Solver::purifyCore (int phead, vec<CRef> &out_itp)
{
  assert (phead <= trail.size ());
  if (phead >= trail.size ()) return phead;
  
  for (int i = phead; i < trail.size (); ++i)
    {
      Var x = var (trail [i]);
      assert (level (x) == 0);
      CRef cr = reason (x);
      Clause &c = ca [cr];

      if (!c.core ()) continue;

      
      // -- part0 clause
      if (c.part () == 0)
        {
          assert (c.pure ());
          // -- purify even pure clauses to remove local part0 variables
          vardata[x].reason = purifyClause (cr);
          assert (reason (x) != CRef_Undef);
        }
      // -- part1 clause (impure)
      else if (c.part () == 1 && !pure_vars [x])
        {
          // -- find contribution of part0, and log it as part of an
          // -- interpolant
          for (int j = 1; j < c.size (); ++j)
            {
              CRef rr = reason (var (c[j]));
              Clause &r = ca [ rr ];
              if (r.part () == 0) 
                { 
                  assert (r.pure ()); 
                  out_itp.push (rr);
                }
            }
        }
    }
}

CRef Solver::purifyReason (CRef rr, CRef cls)
{
  assert (rr != CRef_Undef);
  Clause &rc = ca[rr];
  
  assert (rc.size () > 0);
  assert (value (rc[0]) == l_True || value (rc[0]) == l_False);
  
  bool dirty = false;
  
  add_tmp.clear ();
  pure_todo.clear ();

  int cls_cnt = 0;
  if (cls != CRef_Undef)
    {
      Clause &lc = ca[cls];
      cls_cnt = lc.size ();
      for (int i = 0; i < lc.size (); ++i)
        {
          assert (level (var (lc [i])) == 1);
          add_tmp.push (lc [i]);
        }
    }
  

  CRef confl = rr;
  Lit p = value (rc[0]) == l_True ? rc [0] : lit_Undef;
  if (p != lit_Undef) 
    {
      if (cls == CRef_Undef)
        add_tmp.push (rc[0]);
      else 
        cls_cnt--;
    }
  

  if (p == lit_Undef) printf ("Purifying conflict\n");

  int index = trail.size () - 1;
  int pathC = 0;
  bool purity = true;
  
  while (true)
    {
      assert (confl != CRef_Undef);
      Clause &c = ca[confl];
      if (verbosity >= 4)
        {
          printf ("Purify Reason Processing: part %d: ", c.part ());
          printClause (c);
        }
      
      purity = purity && c.pure () && c.part () == rc.part ();
      for (int i = (p == lit_Undef ? 0 : 1); purity && i < c.size (); ++i)
        {
          Lit q = c[i];
          Var x = var (q);
          if (pure_seen [x]) continue;
          
          pure_seen [x] = 1;
          if (level (x) == 0) 
            {
              dirty = true;
              pure_todo.push (q);
            }
          else if (level (x) == 1) 
            {
              if (cls == CRef_Undef)
                add_tmp.push (q);
              else
                cls_cnt--;
            }
          else
            {
              assert (level (x) == 2);
              dirty = true;
              pathC++;
            }
        }
      if (!purity) 
        {
          assert (value (~p) == l_False);
          add_tmp.push (~p);
          pure_seen [var (p)] = 1;
          purity = true;
        }
      
      if (pathC <= 0) break;
      while (!pure_seen [var (trail [index--])]);
      
      p = trail [index + 1];
      confl = reason (var (p));
      pure_seen [var (p)] = 0;
      pathC--;
    }
  
  assert (cls_cnt == 0 && "Missed some original literals");
  for (int i = 0; i < pure_todo.size (); ++i)
    pure_seen [var (pure_todo [i])] = 0;
  
  // -- process level 0 literals
  for (int i = 0; i < pure_todo.size (); ++i)
    {
      assert (value (pure_todo [i]) == l_False);
      Var x = var (pure_todo [i]);
      if (pure_seen [x]) continue;

      pure_seen [x] = 1;
      if (pure_vars [x] && part_vars [x] == rc.part ()) continue;
      else if (shared [x] && part_vars [x] != rc.part ()) 
        add_tmp.push (pure_todo [i]);
      else // resolve with shared reason of x
        {
          CRef xcr = reason (x);
          assert (xcr != CRef_Undef);
          Clause &xc = ca[xcr];
          purity = purity && xc.pure () && xc.part () == rc.part ();
          for (int j = 1; j < xc.size (); j++)
            if (!pure_seen [var (xc [j])]) 
              {
                pure_seen [var (xc [j])] = 1;
                assert (value (xc[j]) == l_False);
                add_tmp.push (xc [j]);
              }
        } 
    }
  for (int i = 0; i < add_tmp.size (); ++i) 
    pure_seen [var (add_tmp [i])] = 0;
  for (int i = 0; i < pure_todo.size (); ++i)
    pure_seen [var (pure_todo [i])] = 0;
  
  if (!dirty) return rr;
  
  CRef res = ca.alloc (add_tmp, true);
  ca [res].pure (purity);
  ca [res].part (rc.part ());
  ca [res].mark (1);

  if (cls != CRef_Undef)
    ca [res].core (ca [cls].core ());
  
  return res;
}

CRef Solver::purifyClause (CRef confl, CRef cls)
{
  // -- true indicates that a new clause must be created
  bool dirty = false;
  add_tmp.clear ();
  pure_todo.clear ();
  
  Clause &cc = ca[confl];
  
  if (cls != CRef_Undef)
    {
      // -- the following code ensures that cls will be a subsequence
      // -- of the pure clause created by this method


      Clause &lc = ca [cls];
      for (int i = 0; i < lc.size (); ++i)
        {
          assert (level (var (lc [i])) == 1);
          add_tmp.push (lc [i]);
        }
    }

  Lit p = lit_Undef;
  int index = trail.size () - 1;
  int pathC = 0;
  // -- purity of the clause. Assume true initially
  bool purity = true;
  do
    {
      assert (confl != CRef_Undef);
      Clause &c = ca [confl];
      purity = purity && c.pure () && c.part () == cc.part ();
      for (int i = (p == lit_Undef ? 0 : 1); purity && i < c.size (); ++i)
        {
          Var x = var (c[i]);
          if (pure_seen [x]) continue;

          pure_seen [x] = 1;
          if (level (x) == 0) pure_todo.push (c[i]);
          else if (level (x) == 1) 
            { if (cls == CRef_Undef) add_tmp.push (c [i]); }
          else 
            {
              assert (level (x) == 2);
              pathC++;
              pure_seen [x] = 1;
            }
        }

      // -- do not allow impure resolutions
      if (!purity)
        {
          purity = true;
          assert (value (~p) == l_False);
          add_tmp.push (~p);
        }
      
      if (pathC <= 0) break;
      while (!pure_seen [var (trail [index--])]);
      
      p = trail [index + 1];
      confl = reason (var (p));
      pure_seen [var(p)] = 0;
      pathC--;
    }
  while (true);

#ifndef NDEBUG
  // -- check that we got the original lemma
  if (cls != CRef_Undef)
    {
      Clause &lc = ca [cls];
      for (int i = 0; i < lc.size (); ++i)
        assert (pure_seen [var (lc [i])]);
    }
#endif

  // -- clear pure_seen
  for (int i = 0; i < pure_todo.size (); ++i) 
    pure_seen [var (pure_todo [i])] = 0;
  
  // -- process all level 0 literals
  for (int i = 0; i < pure_todo.size (); ++i)
    {
      Var x = var (pure_todo [i]);
      if (pure_seen [x]) continue;

      pure_seen [x] = 1;
      if (pure_vars [x] && part_vars [x] == cc.part ()) continue;
      else if (shared [x] && part_vars [x] != cc.part ()) 
        {
          dirty = true;
          add_tmp.push (pure_todo [i]);
        }
      else // resolve with shared reason of x
        {
          CRef xcr = reason (x);
          assert (xcr != CRef_Undef);
          Clause &xc = ca[xcr];
          purity = purity && xc.pure () && xc.part () == cc.part ();
          for (int j = 1; j < xc.size (); j++)
            if (!pure_seen [var (xc [j])]) 
              {
                dirty = true;
                pure_seen [var (xc [j])] = 1;
                add_tmp.push (xc [j]);
              }
        } 
    }
  for (int i = 0; i < add_tmp.size (); ++i) 
    pure_seen [var (add_tmp [i])] = 0;
  for (int i = 0; i < pure_todo.size (); ++i)
    pure_seen [var (pure_todo [i])] = 0;

  if (!dirty) return cls != CRef_Undef ? cls : confl;
  
  CRef res = ca.alloc (add_tmp, true);
  ca [res].pure (purity);
  ca [res].part (cc.part ());
  // -- mark as deleted so that the caller can decide to reattach and
  // -- resurect the purified clause
  ca [res].mark (1);
  return res;
}

//=================================================================================================
// Minor methods:


// Creates a new SAT variable in the solver. If 'decision' is cleared, variable will not be
// used as a decision variable (NOTE! This has effects on the meaning of a SATISFIABLE result).
//
Var Solver::newVar(bool sign, bool dvar)
{
    int v = nVars();
    watches  .init(mkLit(v, false));
    watches  .init(mkLit(v, true ));
    assigns  .push(l_Undef);
    vardata  .push(mkVarData(CRef_Undef, 0));
    //activity .push(0);
    activity .push(rnd_init_act ? drand(random_seed) * 0.00001 : 0);
    seen     .push(0);
    pure_seen.push (0);
    polarity .push(sign);
    decision .push();
    trail    .capacity(v+1);
    shared   .push(false);
    pure_vars.push (false);
    part_vars.push (0);
    setDecisionVar(v, dvar);

    // if (max_a_id < 0 && v >= 10000) 
    //   {
    //     markCurrentAsA();
    //     if (verbosity >= 3) printf ("A variables are <= %d\n", v);
    //   }
    

    return v;
}


bool Solver::addClause_(vec<Lit>& ps)
{
    assert(decisionLevel() == 0);
    if (!ok) return false;

    // Check if clause is satisfied and remove false/duplicate literals:
    sort(ps);
    Lit p; int i, j;
    for (i = j = 0, p = lit_Undef; i < ps.size(); i++)
        if (value(ps[i]) == l_True || ps[i] == ~p)
            return true;
        else if (value(ps[i]) != l_False && ps[i] != p)
            ps[j++] = p = ps[i];
    ps.shrink(i - j);

    if (ps.size() == 0)
        return ok = false;
    else if (ps.size() == 1){
        if (max_a_id != -1) {
            Var v = var(ps[0]);
            if (toInt(v) <= max_a_id)
                shared[v] = true;
        }
        if (validate)
          {
            CRef cr = ca.alloc (ps, false);            
            Clause &c = ca[cr];
            c.pure (1);
            c.part (max_a_id == -1 ? 0 : 1);

            clauses.push (cr);
            uncheckedEnqueue (ps[0], cr);

            if (c.part () > 0 && toInt (var (ps[0])) <= max_a_id)
              shared [var (ps[0])] = true;
          }
        else
          uncheckedEnqueue(ps[0]);
        return ok = (propagate() == CRef_Undef);
    }else{
        CRef cr = ca.alloc(ps, false);        
        clauses.push(cr);
        attachClause(cr);

        // Clause is added, take care of the A,B stuff.
        Clause& c = ca[cr];
        c.pure (1);
        c.part (max_a_id == -1 ? 0 : 1);

        if (c.part () > 0) {
            for (i = 0; i < ps.size(); i++) {
                Var v = var(ps[i]);
                if (toInt(v) <= max_a_id)
                    shared[v] = true;
            }
        }
    }

    return true;
}


void Solver::attachClause(CRef cr) {
    const Clause& c = ca[cr];
    assert(c.size() > 1);
    watches[~c[0]].push(Watcher(cr, c[1]));
    watches[~c[1]].push(Watcher(cr, c[0]));
    if (c.learnt()) learnts_literals += c.size();
    else            clauses_literals += c.size(); }


void Solver::detachClause(CRef cr, bool strict) {
    const Clause& c = ca[cr];
    assert(c.size() > 1);
    
    if (strict){
        remove(watches[~c[0]], Watcher(cr, c[1]));
        remove(watches[~c[1]], Watcher(cr, c[0]));
    }else{
        // Lazy detaching: (NOTE! Must clean all watcher lists before garbage collecting this clause)
        watches.smudge(~c[0]);
        watches.smudge(~c[1]);
    }

    if (c.learnt()) learnts_literals -= c.size();
    else            clauses_literals -= c.size(); }


void Solver::removeClause(CRef cr) {
    // Log clause deletion
    if (validate) proof.push (cr);
    Clause& c = ca[cr];
    assert (c.size () > 1);
    // -- do not detach units
    if (c.size () > 1) detachClause(cr);
    // Don't leave pointers to free'd memory!
    if (locked(c) && !validate) vardata[var(c[0])].reason = CRef_Undef;
    c.mark(1); 
    ca.free(cr);
}


bool Solver::satisfied(const Clause& c) const {
    for (int i = 0; i < c.size(); i++)
        if (value(c[i]) == l_True)
            return true;
    return false; }


// Revert to the state at given level (keeping all assignment at 'level' but not beyond).
//
void Solver::cancelUntil(int level) {
    if (decisionLevel() > level){
        for (int c = trail.size()-1; c >= trail_lim[level]; c--){
            Var      x  = var(trail[c]);
            assigns [x] = l_Undef;
            if (phase_saving > 1 || (phase_saving == 1) && c > trail_lim.last())
                polarity[x] = sign(trail[c]);
            insertVarOrder(x); 

            if (validate)
              {
                // -- backtracking over unit clause, removes it
                CRef cr = reason (x);
                if (cr != CRef_Undef && ca[cr].learnt () && ca[cr].size () == 1)
                  {
                    assert (0);
                    ca[cr].mark (1);
                    proof.push (cr);
                  }
              }
            
        }
        qhead = trail_lim[level];
        trail.shrink(trail.size() - trail_lim[level]);
        trail_lim.shrink(trail_lim.size() - level);
    }
}


//=================================================================================================
// Major methods:


Lit Solver::pickBranchLit()
{
    Var next = var_Undef;

    // Random decision:
    if (drand(random_seed) < random_var_freq && !order_heap.empty()){
        next = order_heap[irand(random_seed,order_heap.size())];
        if (value(next) == l_Undef && decision[next])
            rnd_decisions++; }

    // Activity based decision:
    while (next == var_Undef || value(next) != l_Undef || !decision[next])
        if (order_heap.empty()){
            next = var_Undef;
            break;
        }else
            next = order_heap.removeMin();

    return next == var_Undef ? lit_Undef : mkLit(next, rnd_pol ? drand(random_seed) < 0.5 : polarity[next]);
}


/*_________________________________________________________________________________________________
|
|  analyze : (confl : Clause*) (out_learnt : vec<Lit>&) (out_btlevel : int&)  ->  [void]
|  
|  Description:
|    Analyze conflict and produce a reason clause.
|  
|    Pre-conditions:
|      * 'out_learnt' is assumed to be cleared.
|      * Current decision level must be greater than root level.
|  
|    Post-conditions:
|      * 'out_learnt[0]' is the asserting literal at level 'out_btlevel'.
|      * If out_learnt.size() > 1 then 'out_learnt[1]' has the greatest decision level of the 
|        rest of literals. There may be others from the same level though.
|  
|________________________________________________________________________________________________@*/
void Solver::analyze(CRef confl, vec<Lit>& out_learnt, int& out_btlevel, 
                     uint32_t &part, bool &purity)
{
    int pathC = 0;
    Lit p     = lit_Undef;
    
    /** A-local queue */
    int pathA = 0;
    
    /**
       1. A_MODE and A_CONFLICT : use original analyze. it will just work.
       2. A_MODE and B_CONFLICT : not possible, that's why 1 just works.
       3. B_MODE and B_CONFLICT : use original analyze but apply analyzeShared for any A_LOCAL literals
       4. B_MODE and A_CONFLICT : find A-lemma c, add it to B, apply analyze (3) on that.
                 find A-lemma by apply analyzeShared to A_LOCAL varialbes in A_CONFLICT
                 add lemma to clause database. Mark it as A-lemma.
                 call Solver::analyze on it
     */
    
    // remain in B mode while the decisions are in B
    bool inBMode = !isLocalA(last_decision_var ());

    // part==0, i.e., A-clause, only if not in B-mode
    part = inBMode ? 1 : 0;

    // -- initialy pure
    purity = true;
    /**
       1         2        3
       . . . . . . . . . . . . . . . . . .     trail
           !       ! !         !   !   !       seen
           T         H
     */

    

    // Generate conflict clause:
    //
    out_learnt.push();      // (leave room for the asserting literal)
    int index   = trail.size() - 1;
    do{
        assert(confl != CRef_Undef); // (otherwise should be UIP)
        Clause& c = ca[confl];

        // -- pure if all clauses used in resolution are from the
        // -- expected partiotion
        purity = purity && c.pure () && (c.part () == part);

        if (c.learnt())
            claBumpActivity(c);

        for (int j = (p == lit_Undef) ? 0 : 1; j < c.size(); j++){
            Lit q = c[j];

            if (!seen[var(q)]){
              if (level(var(q)) > 0)
                {
                  varBumpActivity(var(q));
                  seen[var(q)] = 1;
                  if (level(var(q)) >= decisionLevel())
                    pathC++;
                  /*  if in B_MODE, put A-locals into a special queue */
                  else if (inBMode && isLocalA (var (q)))
                    pathA++;
                  else
                    out_learnt.push(q);
                }
              else
                // -- 0-level units contribute to purity 
                purity = pure_vars [var (q)] && (part_vars [var(q)] == part);
            }
        }
        
        // Select next clause to look at:
        while (!seen[var(trail[index--])]);
        p     = trail[index+1];
        confl = reason(var(p));
        seen[var(p)] = 0;
        pathC--;
    }while (pathC > 0 || (inBMode && isLocalA (var (p))));
    out_learnt[0] = ~p;

    /* if not in B_MODE, no A_LOCAL variables are on the queue */
    assert (inBMode || pathA == 0);
    /* reset p */
    p = lit_Undef;
    /* reset confl */
    confl = CRef_Undef;
    /** in B_MODE, process A_LOCAL queue if needed */
    if (inBMode && pathA > 0)
      {
        // -- in B mode and have to resolve A-local literals. Cannot be pure.
        purity = false;
        do
          {
            if (p != lit_Undef)
              {
                Clause& c = ca[confl];

                if (c.learnt())
                  claBumpActivity(c);

                for (int j = 1; j < c.size (); j++) {
                  Lit q = c[j];
                  
                  if (!seen[var(q)] && level(var(q)) > 0) {
                    varBumpActivity (var(q));
                    seen[var(q)] = 1;
                    /* A_LOCAL goes onto queue */
                    if (isLocalA (var (q))) 
                      pathA++;
                    else
                      /* Shared goes into learned clause */
                      out_learnt.push (q);
                  }
                }
              }
            
            /* If nothing else in A-queue, break out */
            if (pathA <= 0)
              {
                p = lit_Undef;
                break;
              }
            while (!seen [var(trail[index])] || 
                   !isLocalA (var(trail[index]))) index--;
            // index points to the last unexplored trail element
            p = trail [index--];
            /* at this point, all variables at the current decision
               level are already processed */
            assert (level (var (p)) < decisionLevel ());
            confl = reason (var (p));
            seen [var (p)] = 0;
            pathA--;
          } while (pathA > 0 || isLocalA (var (p)));
      }
    /* add last element in the A-queue to the learnt clause */
    if (p != lit_Undef) {
      assert (!isLocalA (var(p)));
      out_learnt.push (~p);
    }
    
    
    // Simplify conflict clause:
    //
    int i, j;
    out_learnt.copyTo(analyze_toclear);
    if (ccmin_mode == 2){
      assert (0);
        uint32_t abstract_level = 0;
        for (i = 1; i < out_learnt.size(); i++)
            abstract_level |= abstractLevel(var(out_learnt[i])); // (maintain an abstraction of levels involved in conflict)

        for (i = j = 1; i < out_learnt.size(); i++)
            if (reason(var(out_learnt[i])) == CRef_Undef || !litRedundant(out_learnt[i], abstract_level))
                out_learnt[j++] = out_learnt[i];
        
    }else if (ccmin_mode == 1){
      assert (0);
        for (i = j = 1; i < out_learnt.size(); i++){
            Var x = var(out_learnt[i]);

            if (reason(x) == CRef_Undef)
                out_learnt[j++] = out_learnt[i];
            else{
                Clause& c = ca[reason(var(out_learnt[i]))];
                for (int k = 1; k < c.size(); k++)
                    if (!seen[var(c[k])] && level(var(c[k])) > 0){
                        out_learnt[j++] = out_learnt[i];
                        break; }
            }
        }
    }else
        i = j = out_learnt.size();

    max_literals += out_learnt.size();
    out_learnt.shrink(i - j);
    tot_literals += out_learnt.size();

    // Find correct backtrack level:
    //
    if (out_learnt.size() == 1)
        out_btlevel = 0;
    else{
        int max_i = 1;
        // Find the first literal assigned at the next-highest level:
        for (int i = 2; i < out_learnt.size(); i++)
            if (level(var(out_learnt[i])) > level(var(out_learnt[max_i])))
                max_i = i;
        // Swap-in this literal at index 1:
        Lit p             = out_learnt[max_i];
        out_learnt[max_i] = out_learnt[1];
        out_learnt[1]     = p;
        out_btlevel       = level(var(p));
    }

    for (int j = 0; j < analyze_toclear.size(); j++) seen[var(analyze_toclear[j])] = 0;    // ('seen[]' is now cleared)

}


// Check if 'p' can be removed. 'abstract_levels' is used to abort early if the algorithm is
// visiting literals at levels that cannot be removed later.
bool Solver::litRedundant(Lit p, uint32_t abstract_levels)
{
    analyze_stack.clear(); analyze_stack.push(p);
    int top = analyze_toclear.size();
    while (analyze_stack.size() > 0){
        assert(reason(var(analyze_stack.last())) != CRef_Undef);
        Clause& c = ca[reason(var(analyze_stack.last()))]; analyze_stack.pop();

        for (int i = 1; i < c.size(); i++){
            Lit p  = c[i];
            if (!seen[var(p)] && level(var(p)) > 0){
                if (reason(var(p)) != CRef_Undef && (abstractLevel(var(p)) & abstract_levels) != 0){
                    seen[var(p)] = 1;
                    analyze_stack.push(p);
                    analyze_toclear.push(p);
                }else{
                    for (int j = top; j < analyze_toclear.size(); j++)
                        seen[var(analyze_toclear[j])] = 0;
                    analyze_toclear.shrink(analyze_toclear.size() - top);
                    return false;
                }
            }
        }
    }

    return true;
}


/*_________________________________________________________________________________________________
|
|  analyzeFinal : (p : Lit)  ->  [void]
|  
|  Description:
|    Specialized analysis procedure to express the final conflict in terms of assumptions.
|    Calculates the (possibly empty) set of assumptions that led to the assignment of 'p', and
|    stores the result in 'out_conflict'.
|________________________________________________________________________________________________@*/
void Solver::analyzeFinal(Lit p, vec<Lit>& out_conflict)
{
    out_conflict.clear();
    out_conflict.push(p);

    if (decisionLevel() == 0)
        return;

    seen[var(p)] = 1;

    for (int i = trail.size()-1; i >= trail_lim[0]; i--){
        Var x = var(trail[i]);
        if (seen[x]){
            if (reason(x) == CRef_Undef){
                assert(level(x) > 0);
                out_conflict.push(~trail[i]);
            }else{
                Clause& c = ca[reason(x)];
                for (int j = 1; j < c.size(); j++)
                    if (level(var(c[j])) > 0)
                        seen[var(c[j])] = 1;
            }
            seen[x] = 0;
        }
    }

    seen[var(p)] = 0;
}


void Solver::uncheckedEnqueue(Lit p, CRef from)
{
    assert(value(p) == l_Undef);
    assigns[var(p)] = lbool(!sign(p));
    vardata[var(p)] = mkVarData(from, decisionLevel());
    trail.push_(p);
    
    // for decision level 0, update pure_vars and part_vars arrays
    if (validate && decisionLevel () == 0)
      {
        assert (from != CRef_Undef);        
        Clause &c = ca[from];

        part_vars [var (p)] = c.part ();
        
        // -- compute purity
        bool purity = c.pure ();
        for (int i = 1; purity && i < c.size (); ++i)
          {
            Var x = var (c[i]);
            assert (reason (x) != CRef_Undef);
            purity = pure_vars [x] && (part_vars [x] == c.part ());
          }
        pure_vars [var (p)] = purity;
      }
    
}


/*_________________________________________________________________________________________________
|
|  propagate : [void]  ->  [Clause*]
|  
|  Description:
|    Propagates all enqueued facts. If a conflict arises, the conflicting clause is returned,
|    otherwise CRef_Undef.
|  
|    Post-conditions:
|      * the propagation queue is empty, even if there was a conflict.
|________________________________________________________________________________________________@*/
CRef Solver::propagate(bool coreOnly)
{
    CRef    confl     = CRef_Undef;
    int     num_props = 0;
    watches.cleanAll();

    while (qhead < trail.size()){
        Lit            p   = trail[qhead++];     // 'p' is enqueued fact to propagate.
        vec<Watcher>&  ws  = watches[p];
        Watcher        *i, *j, *end;
        num_props++;

        for (i = j = (Watcher*)ws, end = i + ws.size();  i != end;){
            // Try to avoid inspecting the clause:
            Lit blocker = i->blocker;
            if (value(blocker) == l_True){
                *j++ = *i++; continue; }

            // Make sure the false literal is data[1]:
            CRef     cr        = i->cref;
            Clause&  c         = ca[cr];
            
            // -- skip non-core clauses
            if (coreOnly && !c.core ())
              {
                *j++ = *i++;
                continue;
              }
            

            Lit      false_lit = ~p;
            if (c[0] == false_lit)
                c[0] = c[1], c[1] = false_lit;
            assert(c[1] == false_lit);
            i++;

            // If 0th watch is true, then clause is already satisfied.
            Lit     first = c[0];
            Watcher w     = Watcher(cr, first);
            if (first != blocker && value(first) == l_True){
                *j++ = w; continue; }

            // Look for new watch:
            for (int k = 2; k < c.size(); k++)
                if (value(c[k]) != l_False){
                    c[1] = c[k]; c[k] = false_lit;
                    watches[~c[1]].push(w);
                    goto NextClause; }

            // Did not find watch -- clause is unit under assignment:
            *j++ = w;
            if (value(first) == l_False){
                confl = cr;
                qhead = trail.size();
                // Copy the remaining watches:
                while (i < end)
                    *j++ = *i++;
            }else
                uncheckedEnqueue(first, cr);

        NextClause:;
        }
        ws.shrink(i - j);
    }
    propagations += num_props;
    simpDB_props -= num_props;

    return confl;
}


/*_________________________________________________________________________________________________
|
|  reduceDB : ()  ->  [void]
|  
|  Description:
|    Remove half of the learnt clauses, minus the clauses locked by the current assignment. Locked
|    clauses are clauses that are reason to some assignment. Binary clauses are never removed.
|________________________________________________________________________________________________@*/
struct reduceDB_lt { 
    ClauseAllocator& ca;
    reduceDB_lt(ClauseAllocator& ca_) : ca(ca_) {}
    bool operator () (CRef x, CRef y) { 
        return ca[x].size() > 2 && (ca[y].size() == 2 || ca[x].activity() < ca[y].activity()); } 
};
void Solver::reduceDB()
{
    int     i, j;
    double  extra_lim = cla_inc / learnts.size();    // Remove any clause below this activity

    sort(learnts, reduceDB_lt(ca));
    // Don't delete binary or locked clauses. From the rest, delete clauses from the first half
    // and clauses with activity smaller than 'extra_lim':
    for (i = j = 0; i < learnts.size(); i++){
        Clause& c = ca[learnts[i]];
        if (c.size() > 2 && !locked(c) && (i < learnts.size() / 2 || c.activity() < extra_lim))
            removeClause(learnts[i]);
        else
            learnts[j++] = learnts[i];
    }
    learnts.shrink(i - j);
    checkGarbage();
}


void Solver::removeSatisfied(vec<CRef>& cs)
{
    int i, j;
    for (i = j = 0; i < cs.size(); i++){
        Clause& c = ca[cs[i]];
        // -- do not remove units
        if (c.size () > 1 && satisfied(c))
            removeClause(cs[i]);
        else
            cs[j++] = cs[i];
    }
    cs.shrink(i - j);
}


void Solver::rebuildOrderHeap()
{
    vec<Var> vs;
    for (Var v = 0; v < nVars(); v++)
        if (decision[v] && value(v) == l_Undef)
            vs.push(v);
    order_heap.build(vs);
}


/*_________________________________________________________________________________________________
|
|  simplify : [void]  ->  [bool]
|  
|  Description:
|    Simplify the clause database according to the current top-level assigment. Currently, the only
|    thing done here is the removal of satisfied clauses, but more things can be put here.
|________________________________________________________________________________________________@*/
bool Solver::simplify()
{
    assert(decisionLevel() == 0);

    if (!ok || propagate() != CRef_Undef)
        return ok = false;

    if (nAssigns() == simpDB_assigns || (simpDB_props > 0))
        return true;

    // Remove satisfied clauses:
    removeSatisfied(learnts);
    if (remove_satisfied)        // Can be turned off.
        removeSatisfied(clauses);
    checkGarbage();
    rebuildOrderHeap();

    simpDB_assigns = nAssigns();
    simpDB_props   = clauses_literals + learnts_literals;   // (shouldn't depend on stats really, but it will do for now)

    return true;
}


/*_________________________________________________________________________________________________
|
|  search : (nof_conflicts : int) (params : const SearchParams&)  ->  [lbool]
|  
|  Description:
|    Search for a model the specified number of conflicts. 
|    NOTE! Use negative value for 'nof_conflicts' indicate infinity.
|  
|  Output:
|    'l_True' if a partial assigment that is consistent with respect to the clauseset is found. If
|    all variables are decision variables, this means that the clause set is satisfiable. 'l_False'
|    if the clause set is unsatisfiable. 'l_Undef' if the bound on number of conflicts is reached.
|________________________________________________________________________________________________@*/
lbool Solver::search(int nof_conflicts)
{
    assert(ok);
    int         backtrack_level;
    int         conflictC = 0;
    vec<Lit>    learnt_clause;
    uint32_t  part; // partition to which learnt clause belongs
    bool purity; // purity of the learnt clause
    starts++;

    for (;;){
        CRef confl = propagate();
        if (confl != CRef_Undef){
            // CONFLICT
            conflicts++; conflictC++;
            if (decisionLevel() == 0) 
              {
                if (validate) proof.push (confl);
                return l_False;
              }
            
            learnt_clause.clear();
            analyze(confl, learnt_clause, backtrack_level, part, purity);
            cancelUntil(backtrack_level);

            if (learnt_clause.size() == 1){
                if (validate) 
                  {
                    // Need to log learned unit clauses in the proof
                    CRef cr = ca.alloc (learnt_clause, true);
                    ca [cr].part (part);
                    ca [cr].pure (purity);
                    proof.push (cr);
                    uncheckedEnqueue (learnt_clause [0], cr);
                  }
                else 
                  uncheckedEnqueue(learnt_clause[0]);
                

            }else{
                CRef cr = ca.alloc(learnt_clause, true);
                learnts.push(cr);
                if (validate) 
                  {
                    ca [cr].part (part);
                    ca [cr].pure (purity);
                    proof.push(cr);
                  }
                attachClause(cr);
                claBumpActivity(ca[cr]);
                uncheckedEnqueue(learnt_clause[0], cr);
            }

            varDecayActivity();
            claDecayActivity();

            if (--learntsize_adjust_cnt == 0){
                learntsize_adjust_confl *= learntsize_adjust_inc;
                learntsize_adjust_cnt    = (int)learntsize_adjust_confl;
                max_learnts             *= learntsize_inc;

                if (verbosity >= 1)
                    printf("| %9d | %7d %8d %8d | %8d %8d %6.0f | %6.3f %% |\n", 
                           (int)conflicts, 
                           (int)dec_vars - (trail_lim.size() == 0 ? trail.size() : trail_lim[0]), nClauses(), (int)clauses_literals, 
                           (int)max_learnts, nLearnts(), (double)learnts_literals/nLearnts(), progressEstimate()*100);
            }

        }else{
            // NO CONFLICT
            if (nof_conflicts >= 0 && conflictC >= nof_conflicts || !withinBudget()){
                // Reached bound on number of conflicts:
                progress_estimate = progressEstimate();
                cancelUntil(0);
                return l_Undef; }

            // Simplify the set of problem clauses:
            if (decisionLevel() == 0 && !simplify())
                return l_False;

            if (learnts.size()-nAssigns() >= max_learnts)
                // Reduce the set of learnt clauses:
                reduceDB();

            Lit next = lit_Undef;
            while (decisionLevel() < assumptions.size()){
                // Perform user provided assumption:
                Lit p = assumptions[decisionLevel()];
                if (value(p) == l_True){
                    // Dummy decision level:
                    newDecisionLevel();
                }else if (value(p) == l_False){
                    analyzeFinal(~p, conflict);
                    return l_False;
                }else{
                    next = p;
                    break;
                }
            }

            if (next == lit_Undef){
                // New variable decision:
                decisions++;
                next = pickBranchLit();

                if (next == lit_Undef)
                    // Model found:
                    return l_True;
            }

            // Increase decision level and enqueue 'next'
            newDecisionLevel();
            uncheckedEnqueue(next);
        }
    }
}


double Solver::progressEstimate() const
{
    double  progress = 0;
    double  F = 1.0 / nVars();

    for (int i = 0; i <= decisionLevel(); i++){
        int beg = i == 0 ? 0 : trail_lim[i - 1];
        int end = i == decisionLevel() ? trail.size() : trail_lim[i];
        progress += pow(F, i) * (end - beg);
    }

    return progress / nVars();
}

/*
  Finite subsequences of the Luby-sequence:

  0: 1
  1: 1 1 2
  2: 1 1 2 1 1 2 4
  3: 1 1 2 1 1 2 4 1 1 2 1 1 2 4 8
  ...


 */

static double luby(double y, int x){

    // Find the finite subsequence that contains index 'x', and the
    // size of that subsequence:
    int size, seq;
    for (size = 1, seq = 0; size < x+1; seq++, size = 2*size+1);

    while (size-1 != x){
        size = (size-1)>>1;
        seq--;
        x = x % size;
    }

    return pow(y, seq);
}

// NOTE: assumptions passed in member-variable 'assumptions'.
lbool Solver::solve_()
{
    rebuildOrderHeap();
    model.clear();
    conflict.clear();
    if (!ok) return l_False;

    solves++;

    max_learnts               = nClauses() * learntsize_factor;
    learntsize_adjust_confl   = learntsize_adjust_start_confl;
    learntsize_adjust_cnt     = (int)learntsize_adjust_confl;
    lbool   status            = l_Undef;

    if (verbosity >= 1){
        printf("============================[ Search Statistics ]==============================\n");
        printf("| Conflicts |          ORIGINAL         |          LEARNT          | Progress |\n");
        printf("|           |    Vars  Clauses Literals |    Limit  Clauses Lit/Cl |          |\n");
        printf("===============================================================================\n");
    }

    // Search:
    int curr_restarts = 0;
    while (status == l_Undef){
        double rest_base = luby_restart ? luby(restart_inc, curr_restarts) : pow(restart_inc, curr_restarts);
        status = search(rest_base * restart_first);
        if (!withinBudget()) break;
        curr_restarts++;
    }

    if (verbosity >= 1)
        printf("===============================================================================\n");


    if (status == l_True){
        // Extend & copy model:
        model.growTo(nVars());
        for (int i = 0; i < nVars(); i++) model[i] = value(i);
    }else if (status == l_False && conflict.size() == 0)
        ok = false;

    cancelUntil(0);
    return status;
}

//=================================================================================================
// Writing CNF to DIMACS:
// 
// FIXME: this needs to be rewritten completely.

static Var mapVar(Var x, vec<Var>& map, Var& max)
{
    if (map.size() <= x || map[x] == -1){
        map.growTo(x+1, -1);
        map[x] = max++;
    }
    return map[x];
}


void Solver::toDimacs(FILE* f, Clause& c, vec<Var>& map, Var& max)
{
    if (satisfied(c)) return;

    for (int i = 0; i < c.size(); i++)
        if (value(c[i]) != l_False)
            fprintf(f, "%s%d ", sign(c[i]) ? "-" : "", mapVar(var(c[i]), map, max)+1);
    fprintf(f, "0\n");
}


void Solver::toDimacs(const char *file, const vec<Lit>& assumps)
{
    FILE* f = fopen(file, "wr");
    if (f == NULL)
        fprintf(stderr, "could not open file %s\n", file), exit(1);
    toDimacs(f, assumps);
    fclose(f);
}


void Solver::toDimacs(FILE* f, const vec<Lit>& assumps)
{
    // Handle case when solver is in contradictory state:
    if (!ok){
        fprintf(f, "p cnf 1 2\n1 0\n-1 0\n");
        return; }

    vec<Var> map; Var max = 0;

    // Cannot use removeClauses here because it is not safe
    // to deallocate them at this point. Could be improved.
    int cnt = 0;
    for (int i = 0; i < clauses.size(); i++)
        if (!satisfied(ca[clauses[i]]))
            cnt++;
        
    for (int i = 0; i < clauses.size(); i++)
        if (!satisfied(ca[clauses[i]])){
            Clause& c = ca[clauses[i]];
            for (int j = 0; j < c.size(); j++)
                if (value(c[j]) != l_False)
                    mapVar(var(c[j]), map, max);
        }

    // Assumptions are added as unit clauses:
    cnt += assumptions.size();

    fprintf(f, "p cnf %d %d\n", max, cnt);

    for (int i = 0; i < assumptions.size(); i++){
        assert(value(assumptions[i]) != l_False);
        fprintf(f, "%s%d 0\n", sign(assumptions[i]) ? "-" : "", mapVar(var(assumptions[i]), map, max)+1);
    }

    for (int i = 0; i < clauses.size(); i++)
        toDimacs(f, ca[clauses[i]], map, max);

    if (verbosity > 0)
        printf("Wrote %d clauses with %d variables.\n", cnt, max);
}


//=================================================================================================
// Garbage Collection methods:

void Solver::relocAll(ClauseAllocator& to)
{
    // All watchers:
    //
    // for (int i = 0; i < watches.size(); i++)
    watches.cleanAll();
    for (int v = 0; v < nVars(); v++)
        for (int s = 0; s < 2; s++){
            Lit p = mkLit(v, s);
            // printf(" >>> RELOCING: %s%d\n", sign(p)?"-":"", var(p)+1);
            vec<Watcher>& ws = watches[p];
            for (int j = 0; j < ws.size(); j++)
                ca.reloc(ws[j].cref, to);
        }

    // All reasons:
    //
    for (int i = 0; i < trail.size(); i++){
        Var v = var(trail[i]);

        if (reason(v) != CRef_Undef && (ca[reason(v)].reloced() || locked(ca[reason(v)])))
            ca.reloc(vardata[v].reason, to);
    }

    // All learnt:
    //
    for (int i = 0; i < learnts.size(); i++)
        ca.reloc(learnts[i], to);

    // Clausal proof:
    //
    for (int i = 0; i < proof.size (); i++)
      ca.reloc (proof[i], to);
    
    // All original:
    //
    for (int i = 0; i < clauses.size(); i++)
        ca.reloc(clauses[i], to);
}


void Solver::garbageCollect()
{
    // Initialize the next region to a size corresponding to the estimated utilization degree. This
    // is not precise but should avoid some unnecessary reallocations for the new region:
    ClauseAllocator to(ca.size() - ca.wasted()); 

    relocAll(to);
    if (verbosity >= 2)
        printf("|  Garbage collection:   %12d bytes => %12d bytes             |\n", 
               ca.size()*ClauseAllocator::Unit_Size, to.size()*ClauseAllocator::Unit_Size);
    to.moveTo(ca);
}
