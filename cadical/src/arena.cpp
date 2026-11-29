#include "internal.hpp"

namespace CaDiCaL {

Arena::Arena (Internal *i) : internal (i) {
  (void) internal;
  from.clauses_start = from.clauses_top = from.clauses_end = nullptr;
  from.lits_start = from.lits_top = from.lits_end = nullptr;
  to.clauses_start = to.clauses_top = to.clauses_end = nullptr;
  to.lits_start = to.lits_top = to.lits_end = nullptr;
}

Arena::~Arena () {
  delete[] from.clauses_start;
  delete[] from.lits_start;
  delete[] to.clauses_start;
  delete[] to.lits_start;
}

void Arena::prepare (size_t num_clauses, size_t num_lits) {
  LOG ("preparing 'to' space of arena with %zu clauses and %zu literals",
       num_clauses, num_lits);
  assert (!to.clauses_start);
  assert (!to.lits_start);
  to.clauses_top = to.clauses_start =
      num_clauses ? new Clause[num_clauses] : nullptr;
  to.clauses_end = to.clauses_start + num_clauses;
  to.lits_top = to.lits_start = num_lits ? new int[num_lits] : nullptr;
  to.lits_end = to.lits_start + num_lits;
}

void Arena::swap () {
  delete[] from.clauses_start;
  delete[] from.lits_start;
  LOG ("delete 'from' space of arena with %zu clauses",
       (size_t) (from.clauses_end - from.clauses_start));
  from = to;
  to.clauses_start = to.clauses_top = to.clauses_end = nullptr;
  to.lits_start = to.lits_top = to.lits_end = nullptr;
}

} // namespace CaDiCaL
