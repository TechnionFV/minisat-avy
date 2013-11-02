add_library (glucose OBJECT Solver.cc)

install (FILES Solver.h Constants.h BoundedQueue.h SolverTypes.h
  DESTINATION include/minisat/glucose)