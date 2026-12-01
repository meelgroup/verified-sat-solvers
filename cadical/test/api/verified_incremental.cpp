#include "../../src/cadical.hpp"

#ifdef NDEBUG
#undef NDEBUG
#endif
#include <cassert>

static void check_wide_clauses () {
  CaDiCaL::Solver solver;
  assert (solver.set ("verifiedkernel", 1));
  const int tail = 1100;

  // The opposite polarity arrives after the streaming clause builds its index.
  for (int v = 1; v <= 80; ++v)
    solver.add (v);
  solver.add (tail);
  solver.add (-80);
  solver.add (0);

  for (int v = 1; v <= 80; ++v) {
    solver.add (-v);
    solver.add (0);
  }
  solver.assume (-tail);
  assert (solver.solve () == 10);

  // The next wide clause reuses the index. Its last literal is the only one
  // that can satisfy it, so retaining the previous clause's marks is visible.
  for (int v = 1; v <= 80; ++v)
    solver.add (v);
  solver.add (tail);
  solver.add (tail);
  solver.add (0);
  assert (solver.solve () == 10);
  assert (solver.val (tail) == tail);
  solver.assume (-tail);
  assert (solver.solve () == 20);
  assert (solver.failed (-tail));
}

int main () {
  check_wide_clauses ();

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
