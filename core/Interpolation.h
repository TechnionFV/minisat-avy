/**
 * Interpolation interface.
 */
#include "Solver.h"

#include "aig/gia/gia.h"

namespace Minisat {

class Interpolation {

public:
    Interpolation (const Solver& s) : solver(s) {}

    int interpolate(CRef parent, Var resolvent, CRef p1, CRef p2)
    {
        if (clause2formula.has(parent)) return clause2formula[parent];

        int f1 = clause2formula[p1];
        int f2 = clause2formula[p2];
        int f = 0;
        if (solver.isLocalA(resolvent))
        {
            f = Gia_ManAppendOr(m_pGia, f1, f2);
        }
        else
        {
            f = Gia_ManAppendAnd(m_pGia, f1, f2);
        }

        clause2formula.insert(parent, f);
        return f;
    }

    Gia_Man_t* getManager() { return m_pGia; }
    int getInterpolant(CRef clause) { assert(clause2formula.has(clause)); return clause2formula[clause];}

private:
    Gia_Man_t* m_pGia;
    const Solver& solver;
    Map<CRef, int> clause2formula;
};

}
