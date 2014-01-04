/*
 * ProofVisitor.h
 *
 * Proof traversal functionality.
 *
 *  Created on: Jan 4, 2014
 *      Author: yakir
 */

#ifndef PROOF_VISITOR_H_
#define PROOF_VISITOR_H_

#include "SolverTypes.h"

namespace Minisat {

class ProofVisitor
{
    virtual int  visitResolvent (CRef parent, Var resolvent, CRef p1, CRef p2) { return 0; };
    virtual void visitLeaf (CRef cls, const vec<Lit>& lits) {};
};

}

#endif /* PROOF_VISITOR_H_ */
