/**
 * Interpolation interface.
 */
#include "Solver.h"

#include "aig/gia/gia.h"

namespace Minisat {

class Interpolation {

public:
    Interpolation (const Solver& s) : solver(s)
    {
        m_pGia = Gia_ManStart(100);
        m_pGia->pName = "Interpolant";
    }

    ~Interpolation()
    {
        clause2formula.clear();
        var2formula.clear();
        Gia_ManStop(m_pGia);
    }

    int interpolate(CRef parent, Var resolvent, CRef p1, CRef p2)
    {
        if (clause2formula.has(parent)) return clause2formula[parent];

        int f1 = clause2formula[p1];
        int f2 = clause2formula[p2];
        int f = 0;
        if (solver.isLocalA(resolvent))
            f = Gia_ManAppendOr(m_pGia, f1, f2);
        else
            f = Gia_ManAppendAnd(m_pGia, f1, f2);

        clause2formula.insert(parent, f);
        return f;
    }

    void initInterpolant(CRef clause, const vec<Lit>& lits)
    {
        if (solver.isB(clause))
            clause2formula.insert(clause, Gia_ManConst1Lit());
        else
        {
            int f = Gia_ManConst0Lit();
            for (int i=0; i < lits.size(); i++)
            {
                Lit l = lits[i];
                Var v = var(l);
                if (solver.shared[v] == true)
                {
                    int n = 0;
                    if (var2formula.has(v))
                        n = var2formula[v];
                    else
                    {
                        n = Gia_ManAppendCi(m_pGia);
                        var2formula.insert(v, n);
                    }

                    if (sign(l))
                        n = Abc_LitNot(n);
                    f = Gia_ManAppendOr(m_pGia, f, n);
                }
            }
            clause2formula.insert(clause, f);
        }
    }

    Gia_Man_t* getManager()         { return m_pGia; }
    int getInterpolant(CRef clause) { assert(clause2formula.has(clause)); return clause2formula[clause];}

private:
    Gia_Man_t*     m_pGia;
    const Solver&  solver;
    Map<CRef, int> clause2formula;
    Map<Var, int>  var2formula;
};

}
