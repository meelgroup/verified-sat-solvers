#ifndef _clause_hpp_INCLUDED
#define _clause_hpp_INCLUDED

#include "scalar_util.hpp"
#include <cassert>
#include <climits>
#include <cstdint>
#include <cstdlib>

namespace CaDiCaL {

/*------------------------------------------------------------------------*/

typedef int *literal_iterator;
typedef const int *const_literal_iterator;

/*------------------------------------------------------------------------*/

// Standard-compliant, BRiCk-verifiable Clause representation:
// - Bitfields replaced by an explicit 32-bit packed 'flags' word (same 4B).
// - Anonymous union { id; copy; } removed; GC forwarding pointers are stored
//   in a temporary side table during 'copy_non_garbage_clauses'.
// - Flexible array member 'int literals[]' replaced by a typed 'int *literals'
//   pointer backed by typed heap or contiguous Arena literal storage.

#define USED_SIZE 5
struct Clause {
  static constexpr uint32_t USED_MASK        = (1u << USED_SIZE) - 1u;
  static constexpr uint32_t CONDITIONED_BIT  = 1u << 5;
  static constexpr uint32_t COVERED_BIT      = 1u << 6;
  static constexpr uint32_t ENQUEUED_BIT     = 1u << 7;
  static constexpr uint32_t FROZEN_BIT       = 1u << 8;
  static constexpr uint32_t GARBAGE_BIT      = 1u << 9;
  static constexpr uint32_t GATE_BIT         = 1u << 10;
  static constexpr uint32_t HYPER_BIT        = 1u << 11;
  static constexpr uint32_t INSTANTIATED_BIT = 1u << 12;
  static constexpr uint32_t MOVED_BIT        = 1u << 13;
  static constexpr uint32_t REASON_BIT       = 1u << 14;
  static constexpr uint32_t REDUNDANT_BIT    = 1u << 15;
  static constexpr uint32_t TRANSRED_BIT     = 1u << 16;
  static constexpr uint32_t SUBSUME_BIT      = 1u << 17;
  static constexpr uint32_t SWEPT_BIT        = 1u << 18;
  static constexpr uint32_t FLUSHED_BIT      = 1u << 19;
  static constexpr uint32_t VIVIFIED_BIT     = 1u << 20;
  static constexpr uint32_t VIVIFY_BIT       = 1u << 21;

  int64_t id;
  uint32_t flags;
  int glue;
  int size;
  int pos;
  int *literals;

  inline void init_flags (bool red) { flags = red ? REDUNDANT_BIT : 0u; }

  inline bool get_flag (uint32_t mask) const { return (flags & mask) != 0; }
  inline void set_flag (uint32_t mask, bool v) {
    if (v)
      flags |= mask;
    else
      flags &= ~mask;
  }

  unsigned used () const { return flags & USED_MASK; }
  void set_used (unsigned u) {
    flags = (flags & ~USED_MASK) | (u & USED_MASK);
  }
  void dec_used () {
    unsigned u = used ();
    if (u > 0)
      set_used (u - 1);
  }

  bool conditioned () const { return get_flag (CONDITIONED_BIT); }
  void set_conditioned (bool v) { set_flag (CONDITIONED_BIT, v); }

  bool covered () const { return get_flag (COVERED_BIT); }
  void set_covered (bool v) { set_flag (COVERED_BIT, v); }

  bool enqueued () const { return get_flag (ENQUEUED_BIT); }
  void set_enqueued (bool v) { set_flag (ENQUEUED_BIT, v); }

  bool frozen () const { return get_flag (FROZEN_BIT); }
  void set_frozen (bool v) { set_flag (FROZEN_BIT, v); }

  bool garbage () const { return get_flag (GARBAGE_BIT); }
  void set_garbage (bool v) { set_flag (GARBAGE_BIT, v); }

  bool gate () const { return get_flag (GATE_BIT); }
  void set_gate (bool v) { set_flag (GATE_BIT, v); }

  bool hyper () const { return get_flag (HYPER_BIT); }
  void set_hyper (bool v) { set_flag (HYPER_BIT, v); }

  bool instantiated () const { return get_flag (INSTANTIATED_BIT); }
  void set_instantiated (bool v) { set_flag (INSTANTIATED_BIT, v); }

  bool moved () const { return get_flag (MOVED_BIT); }
  void set_moved (bool v) { set_flag (MOVED_BIT, v); }

  bool reason () const { return get_flag (REASON_BIT); }
  void set_reason (bool v) { set_flag (REASON_BIT, v); }

  bool redundant () const { return get_flag (REDUNDANT_BIT); }
  void set_redundant (bool v) { set_flag (REDUNDANT_BIT, v); }

  bool transred () const { return get_flag (TRANSRED_BIT); }
  void set_transred (bool v) { set_flag (TRANSRED_BIT, v); }

  bool subsume () const { return get_flag (SUBSUME_BIT); }
  void set_subsume (bool v) { set_flag (SUBSUME_BIT, v); }

  bool swept () const { return get_flag (SWEPT_BIT); }
  void set_swept (bool v) { set_flag (SWEPT_BIT, v); }

  bool flushed () const { return get_flag (FLUSHED_BIT); }
  void set_flushed (bool v) { set_flag (FLUSHED_BIT, v); }

  bool vivified () const { return get_flag (VIVIFIED_BIT); }
  void set_vivified (bool v) { set_flag (VIVIFIED_BIT, v); }

  bool vivify () const { return get_flag (VIVIFY_BIT); }
  void set_vivify (bool v) { set_flag (VIVIFY_BIT, v); }

  // Supports simple range based for loops over clauses.
  literal_iterator begin () { return literals; }
  literal_iterator end () { return literals + size; }

  const_literal_iterator begin () const { return literals; }
  const_literal_iterator end () const { return literals + size; }

  static size_t bytes (int size) {
    assert (size > 1);
    const size_t header_bytes = sizeof (Clause);
    const size_t actual_literal_bytes = (size_t) size * sizeof (int);
    return align (header_bytes + actual_literal_bytes, alignof (Clause *));
  }

  size_t bytes () const { return bytes (size); }

  // Ready to be collected iff marked garbage and not protected as a reason.
  bool collect () const {
    return (flags & (REASON_BIT | GARBAGE_BIT)) == GARBAGE_BIT;
  }
};

struct clause_smaller_size {
  bool operator() (const Clause *a, const Clause *b) {
    return a->size < b->size;
  }
};

struct clause_lit_less_than {
  bool operator() (int a, int b) const {
    using namespace std;
    int s = abs (a), t = abs (b);
    return s < t || (s == t && a < b);
  }
};

} // namespace CaDiCaL

#endif
