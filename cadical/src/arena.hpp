#ifndef _arena_hpp_INCLUDED
#define _arena_hpp_INCLUDED

#include "clause.hpp"
#include <cassert>
#include <cstddef>

namespace CaDiCaL {

struct Internal;

// Typed two-pool compacting arena for surviving Clause headers and their
// literal arrays. Eliminates raw char* type punning and memcpy aliasing UB
// while preserving CaDiCaL's cache-friendly copying garbage collector.
class Arena {

  Internal *internal;

  struct Space {
    Clause *clauses_start, *clauses_top, *clauses_end;
    int *lits_start, *lits_top, *lits_end;
  } from, to;

public:
  Arena (Internal *);
  ~Arena ();

  void prepare (size_t num_clauses, size_t num_lits);

  bool contains (const Clause *c) const {
    return (from.clauses_start <= c && c < from.clauses_top) ||
           (to.clauses_start <= c && c < to.clauses_top);
  }

  Clause *copy (const Clause *src) {
    assert (to.clauses_top < to.clauses_end);
    Clause *dst = to.clauses_top++;
    const int n = src->size;
    assert (to.lits_top + n <= to.lits_end);
    int *dst_lits = to.lits_top;
    to.lits_top += n;
    *dst = *src;
    dst->literals = dst_lits;
    for (int i = 0; i < n; i++)
      dst_lits[i] = src->literals[i];
    return dst;
  }

  void swap ();
};

} // namespace CaDiCaL

#endif
