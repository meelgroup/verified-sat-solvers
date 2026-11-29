#ifndef _flags_hpp_INCLUDED
#define _flags_hpp_INCLUDED

#include <cstdint>

namespace CaDiCaL {

// Variable flags packed explicitly into a single 32-bit word (exact 4-byte
// footprint, matching the original bitfield layout without C++ bitfields so
// BRiCk models the record completely rather than as an opaque record).
struct Flags {
  enum {
    UNUSED = 0,
    DECLARED = 1,
    ACTIVE = 2,
    FIXED = 3,
    ELIMINATED = 4,
    SUBSTITUTED = 5,
    PURE = 6
  };

  // Single-bit flags (bits 0..12).
  static constexpr uint32_t SEEN_BIT       = 1u << 0;
  static constexpr uint32_t KEEP_BIT       = 1u << 1;
  static constexpr uint32_t POISON_BIT     = 1u << 2;
  static constexpr uint32_t REMOVABLE_BIT  = 1u << 3;
  static constexpr uint32_t SHRINKABLE_BIT = 1u << 4;
  static constexpr uint32_t ADDED_BIT      = 1u << 5;
  static constexpr uint32_t ELIM_BIT       = 1u << 6;
  static constexpr uint32_t SUBSUME_BIT    = 1u << 7;
  static constexpr uint32_t TERNARY_BIT    = 1u << 8;
  static constexpr uint32_t SWEEP_BIT      = 1u << 9;
  static constexpr uint32_t FACTORED_BIT   = 1u << 10;
  static constexpr uint32_t BACKBONE1_BIT  = 1u << 11;
  static constexpr uint32_t BACKBONE0_BIT  = 1u << 12;

  // Multi-bit fields (bits 13..27).
  static constexpr unsigned MARKED_SIGNED_SHIFT = 13u;
  static constexpr unsigned FACTOR_SHIFT        = 15u;
  static constexpr unsigned BLOCK_SHIFT         = 17u;
  static constexpr unsigned SKIP_SHIFT          = 19u;
  static constexpr unsigned ASSUMED_SHIFT       = 21u;
  static constexpr unsigned FAILED_SHIFT        = 23u;
  static constexpr unsigned STATUS_SHIFT        = 25u;

  static constexpr uint32_t MASK2 = 3u;
  static constexpr uint32_t MASK3 = 7u;

  static constexpr uint32_t INIT_BITS =
      SUBSUME_BIT | ELIM_BIT | TERNARY_BIT | (3u << BLOCK_SHIFT);

  static constexpr uint32_t COPY_MASK =
      ELIM_BIT | SUBSUME_BIT | TERNARY_BIT | (MASK2 << BLOCK_SHIFT) |
      SWEEP_BIT | BACKBONE0_BIT | BACKBONE1_BIT | ADDED_BIT |
      (MASK2 << FACTOR_SHIFT);

  uint32_t bits;

  Flags () : bits (INIT_BITS) {}

  inline bool get_bit (uint32_t mask) const { return (bits & mask) != 0; }
  inline void set_bit (uint32_t mask, bool v) {
    if (v)
      bits |= mask;
    else
      bits &= ~mask;
  }

  inline unsigned get_field (unsigned shift, uint32_t mask) const {
    return (bits >> shift) & mask;
  }
  inline void set_field (unsigned shift, uint32_t mask, unsigned v) {
    bits = (bits & ~(mask << shift)) | ((v & mask) << shift);
  }
  inline void or_field (unsigned shift, uint32_t mask, unsigned v) {
    bits |= ((v & mask) << shift);
  }
  inline void clear_field (unsigned shift, uint32_t mask, unsigned v) {
    bits &= ~((v & mask) << shift);
  }

  // Single-bit accessors.
  bool seen () const { return get_bit (SEEN_BIT); }
  void set_seen (bool v) { set_bit (SEEN_BIT, v); }

  bool keep () const { return get_bit (KEEP_BIT); }
  void set_keep (bool v) { set_bit (KEEP_BIT, v); }

  bool poison () const { return get_bit (POISON_BIT); }
  void set_poison (bool v) { set_bit (POISON_BIT, v); }

  bool removable () const { return get_bit (REMOVABLE_BIT); }
  void set_removable (bool v) { set_bit (REMOVABLE_BIT, v); }

  bool shrinkable () const { return get_bit (SHRINKABLE_BIT); }
  void set_shrinkable (bool v) { set_bit (SHRINKABLE_BIT, v); }

  bool added () const { return get_bit (ADDED_BIT); }
  void set_added (bool v) { set_bit (ADDED_BIT, v); }

  bool elim () const { return get_bit (ELIM_BIT); }
  void set_elim (bool v) { set_bit (ELIM_BIT, v); }

  bool subsume () const { return get_bit (SUBSUME_BIT); }
  void set_subsume (bool v) { set_bit (SUBSUME_BIT, v); }

  bool ternary () const { return get_bit (TERNARY_BIT); }
  void set_ternary (bool v) { set_bit (TERNARY_BIT, v); }

  bool sweep () const { return get_bit (SWEEP_BIT); }
  void set_sweep (bool v) { set_bit (SWEEP_BIT, v); }

  bool factored () const { return get_bit (FACTORED_BIT); }
  void set_factored (bool v) { set_bit (FACTORED_BIT, v); }

  bool backbone1 () const { return get_bit (BACKBONE1_BIT); }
  void set_backbone1 (bool v) { set_bit (BACKBONE1_BIT, v); }

  bool backbone0 () const { return get_bit (BACKBONE0_BIT); }
  void set_backbone0 (bool v) { set_bit (BACKBONE0_BIT, v); }

  // Multi-bit field accessors.
  unsigned marked_signed () const {
    return get_field (MARKED_SIGNED_SHIFT, MASK2);
  }
  void set_marked_signed (unsigned v) {
    set_field (MARKED_SIGNED_SHIFT, MASK2, v);
  }
  void or_marked_signed (unsigned v) {
    or_field (MARKED_SIGNED_SHIFT, MASK2, v);
  }
  void clear_marked_signed (unsigned v) {
    clear_field (MARKED_SIGNED_SHIFT, MASK2, v);
  }

  unsigned factor () const { return get_field (FACTOR_SHIFT, MASK2); }
  void set_factor (unsigned v) { set_field (FACTOR_SHIFT, MASK2, v); }
  void or_factor (unsigned v) { or_field (FACTOR_SHIFT, MASK2, v); }
  void clear_factor (unsigned v) { clear_field (FACTOR_SHIFT, MASK2, v); }

  unsigned block () const { return get_field (BLOCK_SHIFT, MASK2); }
  void set_block (unsigned v) { set_field (BLOCK_SHIFT, MASK2, v); }
  void or_block (unsigned v) { or_field (BLOCK_SHIFT, MASK2, v); }
  void clear_block (unsigned v) { clear_field (BLOCK_SHIFT, MASK2, v); }

  unsigned skip () const { return get_field (SKIP_SHIFT, MASK2); }
  void set_skip (unsigned v) { set_field (SKIP_SHIFT, MASK2, v); }
  void or_skip (unsigned v) { or_field (SKIP_SHIFT, MASK2, v); }
  void clear_skip (unsigned v) { clear_field (SKIP_SHIFT, MASK2, v); }

  unsigned assumed () const { return get_field (ASSUMED_SHIFT, MASK2); }
  void set_assumed (unsigned v) { set_field (ASSUMED_SHIFT, MASK2, v); }
  void or_assumed (unsigned v) { or_field (ASSUMED_SHIFT, MASK2, v); }
  void clear_assumed (unsigned v) { clear_field (ASSUMED_SHIFT, MASK2, v); }

  unsigned failed () const { return get_field (FAILED_SHIFT, MASK2); }
  void set_failed (unsigned v) { set_field (FAILED_SHIFT, MASK2, v); }
  void or_failed (unsigned v) { or_field (FAILED_SHIFT, MASK2, v); }
  void clear_failed (unsigned v) { clear_field (FAILED_SHIFT, MASK2, v); }

  unsigned status () const { return get_field (STATUS_SHIFT, MASK3); }
  void set_status (unsigned v) { set_field (STATUS_SHIFT, MASK3, v); }

  bool declared () const { return status () == DECLARED; }
  bool unused () const { return status () == UNUSED; }
  bool active () const { return status () == ACTIVE; }
  bool fixed () const { return status () == FIXED; }
  bool eliminated () const { return status () == ELIMINATED; }
  bool substituted () const { return status () == SUBSTITUTED; }
  bool pure () const { return status () == PURE; }

  // Copy preprocessing/inprocessing flags marked '(*)' in a single word op.
  void copy (Flags &dst) const {
    dst.bits = (dst.bits & ~COPY_MASK) | (bits & COPY_MASK);
  }
};

} // namespace CaDiCaL

#endif
