#include "../../src/cadical.hpp"

#ifdef NDEBUG
#undef NDEBUG
#endif
#include <cassert>

int main () {
  CaDiCaL::Solver solver;
  assert (solver.set ("verifiedkernel", 1));

  const int variables = 1100;
  solver.add (1);
  solver.add (0);
  for (int v = 2; v <= variables; ++v) {
    solver.add (1 - v);
    solver.add (v);
    solver.add (0);
  }

  assert (solver.solve () == 10);
  assert (solver.val (variables) == variables);
  assert (solver.solve () == 10);
  assert (solver.val (variables) == variables);

  solver.assume (-variables);
  assert (solver.solve () == 20);
  assert (solver.failed (-variables));
  assert (solver.solve () == 10);

  solver.constrain (-variables);
  solver.constrain (0);
  assert (solver.solve () == 20);
  assert (solver.constraint_failed ());
  assert (solver.solve () == 10);

  solver.add (-variables);
  solver.add (0);
  assert (solver.solve () == 20);
  assert (solver.solve () == 20);
}
