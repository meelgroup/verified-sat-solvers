#include "minisat_arena.h"
#include "minisat_alloc.h"

/* SPEC: Binary search sorted allocation starts; interior word offsets and
 * the undefined sentinel are not clause references. */
static size_t arena_index(const MsArena *arena, MsCRef reference)
{
    size_t low = 0, high = arena->count;
    while (low < high) {
        size_t mid = low + (high - low) / 2;
        if (arena->slots[mid].reference < reference)
            low = mid + 1;
        else
            high = mid;
    }
    return low < arena->count && arena->slots[low].reference == reference
        ? low : SIZE_MAX;
}

/* SPEC: Reserve at least one additional slot, preserving all owned entries.
 * A failed reallocation preserves the old slot table and its metadata. */
static bool arena_reserve_slot(MsArena *arena)
{
    if (arena->count < arena->capacity)
        return true;
    size_t limit = SIZE_MAX / sizeof(MsAllocation);
    if (arena->capacity >= limit)
        return false;
    size_t add = arena->capacity / 2 + 1;
    size_t capacity = add > limit - arena->capacity
        ? limit : arena->capacity + add;
    MsAllocation *slots = ms_realloc_allocations(arena->slots, capacity);
    if (slots == NULL)
        return false;
    arena->slots = slots;
    arena->capacity = capacity;
    return true;
}

void ms_arena_init(MsArena *arena, bool extra_clause_field)
{
    arena->slots = NULL;
    arena->capacity = 0; arena->count = 0;
    arena->wasted = 0; arena->words = 0;
    arena->extra_clause_field = extra_clause_field;
}

bool ms_arena_alloc(MsArena *arena, const MsIntVec *literals, bool learnt,
                    MsCRef *reference)
{
    if (literals->size > MS_CLAUSE_MAX_LITERALS)
        return false;
    bool extra = learnt || arena->extra_clause_field;
    uint32_t words = 1 + (uint32_t)literals->size + (uint32_t)extra;
    if (words > UINT32_MAX - arena->words)
        return false;
    MsClause clause;
    if (!ms_clause_create(literals, extra, learnt, &clause)) {
        ms_clause_release(&clause);
        return false;
    }
    /* Copy literals before growing the table: literals may belong to a
     * clause in this arena, whose struct address changes on table growth. */
    if (!arena_reserve_slot(arena)) {
        ms_clause_release(&clause);
        return false;
    }
    MsAllocation slot;
    slot.clause = clause;
    slot.reference = arena->words;
    slot.allocated_words = words;
    slot.relocated = false; slot.freed = false;
    slot.relocation = MS_CREF_UNDEF;
    slot.relocation_owner = NULL;
    arena->slots[arena->count] = slot; ++arena->count;
    *reference = arena->words;
    arena->words += words;
    return true;
}

MsClause *ms_arena_get(MsArena *arena, MsCRef reference)
{
    size_t i = arena_index(arena, reference);
    return i == SIZE_MAX ? NULL : &arena->slots[i].clause;
}

const MsClause *ms_arena_get_const(const MsArena *arena, MsCRef reference)
{
    size_t i = arena_index(arena, reference);
    return i == SIZE_MAX ? NULL : &arena->slots[i].clause;
}

bool ms_arena_relocated(const MsArena *arena, MsCRef reference)
{
    size_t i = arena_index(arena, reference);
    return i != SIZE_MAX && arena->slots[i].relocated;
}

bool ms_arena_free(MsArena *arena, MsCRef reference)
{
    size_t i = arena_index(arena, reference);
    if (i == SIZE_MAX || arena->slots[i].freed || arena->slots[i].relocated)
        return false;
    const MsClause *clause = &arena->slots[i].clause;
    uint32_t words = 1 + (uint32_t)clause->literals.size + (uint32_t)clause->has_extra;
    if (words > arena->words - arena->wasted)
        return false;
    arena->wasted += words;
    arena->slots[i].freed = true;
    return true;
}

bool ms_arena_reloc(MsArena *source, MsCRef *reference, MsArena *target)
{
    if (source == target)
        return false;
    size_t i = arena_index(source, *reference);
    if (i == SIZE_MAX)
        return false;
    MsAllocation *slot = &source->slots[i];
    if (slot->relocated) {
        if (slot->relocation_owner != target ||
            ms_arena_get_const(target, slot->relocation) == NULL)
            return false;
        *reference = slot->relocation;
        return true;
    }
    MsCRef relocated;
    if (!ms_arena_alloc(target, &slot->clause.literals, slot->clause.learnt, &relocated))
        return false;
    /* Target allocation cannot invalidate source's table (distinct owners). */
    MsClause *copy = ms_arena_get(target, relocated);
    copy->mark = slot->clause.mark;
    if (copy->learnt)
        copy->extra.activity = slot->clause.extra.activity;
    slot->relocated = true;
    slot->relocation = relocated;
    slot->relocation_owner = target;
    *reference = relocated;
    return true;
}

void ms_arena_release(MsArena *arena)
{
    for (size_t i = 0; i < arena->count; ++i)
        ms_clause_release(&arena->slots[i].clause);
    ms_free_allocations(arena->slots);
    ms_arena_init(arena, arena->extra_clause_field);
}

void ms_arena_move(MsArena *src, MsArena *dst)
{
    if (src == dst)
        return;
    ms_arena_release(dst);
    *dst = *src;
    ms_arena_init(src, src->extra_clause_field);
}
