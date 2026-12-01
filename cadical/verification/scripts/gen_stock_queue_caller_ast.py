#!/usr/bin/env python3
"""Retain stock decision, trail, and queue code with its layout declarations."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


# Names from cpp2v's Clang declaration comments. The declaration terms are
# copied intact. The numeric sharing names are resolved from each extraction.
ANALYZE_DECLARATIONS = {
    "std::vector<long long>",
    "std::vector<long long>::operator[](size_type)",
    "CaDiCaL::Link",
    "CaDiCaL::Vec<CaDiCaL::Link>",
    "CaDiCaL::Vec<CaDiCaL::Link>::operator[](size_t)",
    "CaDiCaL::Queue",
    "CaDiCaL::Queue::dequeue(Links &, int)",
    "CaDiCaL::Queue::enqueue(Links &, int)",
    "CaDiCaL::Stats",
    "CaDiCaL::Internal",
    "CaDiCaL::Internal::link(int)",
    "CaDiCaL::Internal::val(int) const",
    "CaDiCaL::Internal::vidx(int) const",
    "CaDiCaL::Internal::update_queue_unassigned(int)",
    "CaDiCaL::Internal::bump_queue(int)",
}


DECIDE_DECLARATIONS = {
    "CaDiCaL::Link",
    "CaDiCaL::Queue",
    "CaDiCaL::Stats",
    "CaDiCaL::Options",
    "CaDiCaL::Internal",
    "CaDiCaL::Internal::link(int)",
    "CaDiCaL::Internal::val(int) const",
    "CaDiCaL::Internal::use_scores() const",
    "CaDiCaL::Internal::next_decision_variable_on_queue()",
    "CaDiCaL::Internal::next_decision_variable_with_best_score()",
    "CaDiCaL::Internal::next_random_decision()",
    "CaDiCaL::Internal::start_random_sequence()",
    "CaDiCaL::Internal::next_decision_variable()",
    "CaDiCaL::Internal::decide_phase(int, bool)",
    "CaDiCaL::Internal::decide()",
    "CaDiCaL::Internal::new_trail_level(int)",
    "CaDiCaL::Level",
    "CaDiCaL::Level::(unnamed struct)",
    "CaDiCaL::Level::(unnamed struct)::(unnamed struct)()",
    "CaDiCaL::Level::(unnamed struct)::(unnamed struct)((unnamed struct) &&)",
    "CaDiCaL::Level::(unnamed struct)::~(unnamed struct)()",
    "CaDiCaL::Level::~Level()",
    "CaDiCaL::Level::reset()",
    "CaDiCaL::Level::Level(int, int)",
    "std::vector<CaDiCaL::Level>",
    "std::vector<CaDiCaL::Level>::size() const",
    "std::vector<CaDiCaL::Level>::capacity() const",
    "std::vector<CaDiCaL::Level>::data() const",
    "std::vector<CaDiCaL::Level>::__annotate_increase(size_type) const",
    "std::vector<CaDiCaL::Level>::__annotate_delete() const",
    "std::vector<CaDiCaL::Level>::__annotate_new(size_type) const",
    "std::vector<CaDiCaL::Level>::__annotate_contiguous_container(const void *, const void * ) const",
    "std::__annotate_contiguous_container<std::allocator<CaDiCaL::Level>>(const void *, const void *, const void *, const void * )",
    "std::vector<CaDiCaL::Level>::(anonymous struct)",
    "std::vector<CaDiCaL::Level>::emplace_back<CaDiCaL::Level>(CaDiCaL::Level &&)",
    "std::vector<CaDiCaL::Level>::__emplace_back_assume_capacity<CaDiCaL::Level>(CaDiCaL::Level &&)",
    "std::vector<CaDiCaL::Level>::__emplace_back_slow_path<CaDiCaL::Level>(CaDiCaL::Level &&)",
    "std::vector<CaDiCaL::Level>::__recommend(size_type) const",
    "std::vector<CaDiCaL::Level>::max_size() const",
    "std::allocator_traits<std::allocator<CaDiCaL::Level>>::max_size<std::allocator<CaDiCaL::Level>, 0>(const allocator_type &)",
    "std::allocator<CaDiCaL::Level>::max_size() const",
    "std::numeric_limits<long>::max()",
    "std::__libcpp_numeric_limits<long>::max()",
    "std::__libcpp_numeric_limits<long>::__max",
    "std::min<unsigned long>(const unsigned long &, const unsigned long &)",
    "std::min<unsigned long, std::__less<void, void>>(const unsigned long &, const unsigned long &, std::__less<void, void>)",
    "std::__less<>",
    "std::__less<>::__less()",
    "std::__less<>::~__less()",
    "std::__less<>::operator()<unsigned long, unsigned long>(const unsigned long &, const unsigned long &) const",
    "std::vector<CaDiCaL::Level>::__throw_length_error()",
    "std::max<unsigned long>(const unsigned long &, const unsigned long &)",
    "std::max<unsigned long, std::__less<void, void>>(const unsigned long &, const unsigned long &, std::__less<void, void>)",
    "std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>",
    "std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::(anonymous struct)",
    "std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::(anonymous struct)::~(anonymous struct)()",
    "std::__compressed_pair_padding<CaDiCaL::Level *>",
    "std::__compressed_pair_padding<CaDiCaL::Level *>::__compressed_pair_padding()",
    "std::__compressed_pair_padding<CaDiCaL::Level *>::~__compressed_pair_padding()",
    "std::__compressed_pair_padding<std::allocator<CaDiCaL::Level> &>",
    "std::__compressed_pair_padding<std::allocator<CaDiCaL::Level> &>::__compressed_pair_padding()",
    "std::__compressed_pair_padding<std::allocator<CaDiCaL::Level> &>::~__compressed_pair_padding()",
    "std::__allocation_result<CaDiCaL::Level *>",
    "std::__allocation_result<CaDiCaL::Level *>::~__allocation_result()",
    "std::__allocate_at_least<std::allocator<CaDiCaL::Level>>(std::allocator<CaDiCaL::Level> &, size_t)",
    "std::allocator<CaDiCaL::Level>::allocate(size_t)",
    "std::__element_count",
    "std::__libcpp_allocate<CaDiCaL::Level>(__element_count, size_t)",
    "std::__is_overaligned_for_new(size_t)",
    "std::__libcpp_is_constant_evaluated()",
    "__builtin_is_constant_evaluated()",
    "__builtin_operator_new(__size_t)",
    "std::allocator_traits<std::allocator<CaDiCaL::Level>>::deallocate(allocator_type &, pointer, size_type)",
    "std::allocator<CaDiCaL::Level>::deallocate(CaDiCaL::Level *, size_t)",
    "std::__libcpp_deallocate<CaDiCaL::Level>(__type_identity_t<CaDiCaL::Level> *, __element_count, size_t)",
    "__builtin_operator_delete(void * )",
    "std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::__split_buffer(size_type, size_type, __alloc_rr &)",
    "std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::~__split_buffer()",
    "std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::capacity() const",
    "std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::clear()",
    "std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::__destruct_at_end(pointer)",
    "std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::__destruct_at_end(pointer, false_type)",
    "std::integral_constant<bool, false>",
    "std::integral_constant<bool, false>::integral_constant()",
    "std::integral_constant<bool, false>::~integral_constant()",
    "std::vector<CaDiCaL::Level>::__swap_out_circular_buffer(__split_buffer<value_type, allocator_type &> &)",
    "std::__uninitialized_allocator_relocate<std::allocator<CaDiCaL::Level>, CaDiCaL::Level *>(std::allocator<CaDiCaL::Level> &, CaDiCaL::Level *, CaDiCaL::Level *, CaDiCaL::Level * )",
    "std::integral_constant<bool, true>::value",
    "std::__allocator_has_trivial_move_construct_v<std::allocator<CaDiCaL::Level>, CaDiCaL::Level>",
    "std::__allocator_has_trivial_destroy_v<std::allocator<CaDiCaL::Level>, CaDiCaL::Level>",
    "__builtin_memcpy(void *, const void *, __size_t)",
    "std::vector<CaDiCaL::Level>::push_back(value_type &&)",
    "std::vector<CaDiCaL::Level>::_ConstructTransaction",
    "std::vector<CaDiCaL::Level>::_ConstructTransaction::_ConstructTransaction(vector<CaDiCaL::Level> &, size_type)",
    "std::vector<CaDiCaL::Level>::_ConstructTransaction::~_ConstructTransaction()",
    "std::__to_address<CaDiCaL::Level>(CaDiCaL::Level * )",
    "std::allocator_traits<std::allocator<CaDiCaL::Level>>::construct<CaDiCaL::Level, CaDiCaL::Level, 0>(allocator_type &, CaDiCaL::Level *, CaDiCaL::Level &&)",
    "std::allocator<CaDiCaL::Level>::construct<CaDiCaL::Level, CaDiCaL::Level>(CaDiCaL::Level *, CaDiCaL::Level &&)",
    "CaDiCaL::Level::Level(Level &&)",
    "std::forward<CaDiCaL::Level>(__libcpp_remove_reference_t<CaDiCaL::Level> &)",
    "std::move<CaDiCaL::Level &>(CaDiCaL::Level &)",
    "operator new(std::size_t, void * )",
    "CaDiCaL::Phases",
    "std::vector<signed char>",
    "std::vector<signed char>::operator[](size_type)",
    "CaDiCaL::Internal::satisfied()",
    "CaDiCaL::Internal::flags(int)",
    "CaDiCaL::Flags",
    "CaDiCaL::Flags::unused() const",
    "CaDiCaL::Flags::status() const",
    "CaDiCaL::Flags::get_field(unsigned int, uint32_t) const",
    "CaDiCaL::Flags::STATUS_SHIFT",
    "CaDiCaL::Flags::MASK3",
    "CaDiCaL::Flags::(unnamed enum)",
    "CaDiCaL::Flags::UNUSED",
    "std::vector<CaDiCaL::Flags>",
    "std::vector<CaDiCaL::Flags>::operator[](size_type)",
    "CaDiCaL::Random",
    "CaDiCaL::Random::Random(uint64_t)",
    "CaDiCaL::Random::~Random()",
    "CaDiCaL::Random::add(uint64_t)",
    "CaDiCaL::Random::operator+=(uint64_t)",
    "CaDiCaL::Random::next()",
    "std::__math::log<unsigned long long, 0>(unsigned long long)",
    "std::__math::log<long long, 0>(long long)",
    "__builtin_log(double)",
    "CaDiCaL::heap<CaDiCaL::score_smaller>",
    "CaDiCaL::heap<CaDiCaL::score_smaller>::front() const",
    "CaDiCaL::heap<CaDiCaL::score_smaller>::size() const",
    "CaDiCaL::heap<CaDiCaL::score_smaller>::index(unsigned int)",
    "CaDiCaL::heap<CaDiCaL::score_smaller>::exchange(unsigned int, unsigned int)",
    "CaDiCaL::heap<CaDiCaL::score_smaller>::pop_front()",
    "CaDiCaL::heap<CaDiCaL::score_smaller>::check()",
    "CaDiCaL::heap<CaDiCaL::score_smaller>::down(unsigned int)",
    "CaDiCaL::heap<CaDiCaL::score_smaller>::has_left(unsigned int)",
    "CaDiCaL::heap<CaDiCaL::score_smaller>::has_right(unsigned int)",
    "CaDiCaL::heap<CaDiCaL::score_smaller>::left(unsigned int)",
    "CaDiCaL::heap<CaDiCaL::score_smaller>::right(unsigned int)",
    "CaDiCaL::invalid_heap_position",
    "CaDiCaL::score_smaller",
    "CaDiCaL::score_smaller::operator()(unsigned int, unsigned int)",
    "std::vector<double>",
    "std::vector<int>",
    "std::vector<int>::size() const",
    "std::vector<double>::operator[](size_type)",
    "std::move<CaDiCaL::Level *&>(CaDiCaL::Level *&)",
    "std::swap<CaDiCaL::Level *>(CaDiCaL::Level *&, CaDiCaL::Level *&)",
    "std::move<unsigned int &>(unsigned int &)",
    "std::swap<unsigned int>(unsigned int &, unsigned int &)",
    "std::vector<unsigned int>",
    "std::vector<unsigned int>::(anonymous struct)",
    "std::vector<unsigned int>::size() const",
    "std::vector<unsigned int>::capacity() const",
    "std::vector<unsigned int>::data() const",
    "std::vector<unsigned int>::back()",
    "std::vector<unsigned int>::__base_destruct_at_end(pointer)",
    "std::vector<unsigned int>::__destruct_at_end(pointer)",
    "std::vector<unsigned int>::__annotate_shrink(size_type) const",
    "std::vector<unsigned int>::__annotate_contiguous_container(const void *, const void * ) const",
    "std::vector<unsigned int>::pop_back()",
    "std::allocator<unsigned int>",
    "std::allocator<unsigned int>::destroy(pointer)",
    "std::allocator_traits<std::allocator<unsigned int>>::destroy<unsigned int, 0>(allocator_type &, unsigned int * )",
    "std::__to_address<unsigned int>(unsigned int * )",
    "std::__annotate_contiguous_container<std::allocator<unsigned int>>(const void *, const void *, const void *, const void * )",
    "std::vector<unsigned int>::operator[](size_type)",
    "std::vector<unsigned int>::operator[](size_type) const",
}


PROPAGATE_DECLARATIONS = {
    "CaDiCaL::Internal",
    "CaDiCaL::Internal::Mode",
    "CaDiCaL::Internal::SEARCH",
    "CaDiCaL::Internal::decision_reason",
    "CaDiCaL::Internal::get_trail_size() const",
    "CaDiCaL::Internal::new_trail_level(int)",
    "CaDiCaL::Internal::notify_decision()",
    "CaDiCaL::Internal::require_mode(Mode) const",
    "CaDiCaL::Internal::search_assign(int, Clause * )",
    "CaDiCaL::Internal::search_assume_decision(int)",
    "CaDiCaL::Internal::set_val(int, signed char)",
    "CaDiCaL::Internal::var(int)",
    "CaDiCaL::Internal::vidx(int) const",
    "CaDiCaL::Internal::vlit(int) const",
    "CaDiCaL::Internal::watches(int)",
    "CaDiCaL::Internal::watching() const",
    "CaDiCaL::Var",
    "CaDiCaL::Vec<CaDiCaL::Watch>",
    "CaDiCaL::Vec<CaDiCaL::Watch>::empty() const",
    "CaDiCaL::Vec<CaDiCaL::Watch>::operator[](size_t) const",
    "CaDiCaL::Watch",
    "CaDiCaL::sign(int)",
    "__builtin_prefetch(const void * )",
    "std::vector<int>",
    "std::vector<int>::(anonymous struct)",
    "std::vector<int>::push_back(const_reference)",
    "std::vector<int>::emplace_back<const int &>(const int &)",
    "std::vector<int>::__emplace_back_assume_capacity<const int &>(const int &)",
    "std::vector<int>::__emplace_back_slow_path<const int &>(const int &)",
    "std::vector<int>::__swap_out_circular_buffer(__split_buffer<value_type, allocator_type &> &)",
    "std::swap<int *>(int *&, int *&)",
    "std::move<int *&>(int *&)",
    "std::__uninitialized_allocator_relocate<std::allocator<int>, int *>(std::allocator<int> &, int *, int *, int * )",
    "std::integral_constant<bool, true>::value",
    "std::__allocator_has_trivial_move_construct_v<std::allocator<int>, int>",
    "std::__allocator_has_trivial_destroy_v<std::allocator<int>, int>",
    "__builtin_memcpy(void *, const void *, __size_t)",
    "__builtin_operator_delete(void * )",
    "std::__libcpp_deallocate<int>(__type_identity_t<int> *, __element_count, size_t)",
    "std::__split_buffer<int, std::allocator<int> &>::__destruct_at_end(pointer)",
    "std::__split_buffer<int, std::allocator<int> &>::__destruct_at_end(pointer, false_type)",
    "std::__split_buffer<int, std::allocator<int> &>::capacity() const",
    "std::__split_buffer<int, std::allocator<int> &>::clear()",
    "std::__split_buffer<int, std::allocator<int> &>::~__split_buffer()",
    "std::allocator<int>::deallocate(int *, size_t)",
    "std::allocator_traits<std::allocator<int>>::deallocate(allocator_type &, pointer, size_type)",
    "std::integral_constant<bool, false>",
    "std::integral_constant<bool, false>::integral_constant()",
    "std::integral_constant<bool, false>::~integral_constant()",
    "std::__split_buffer<int, std::allocator<int> &>",
    "std::__split_buffer<int, std::allocator<int> &>::(anonymous struct)",
    "std::__split_buffer<int, std::allocator<int> &>::(anonymous struct)::~(anonymous struct)()",
    "std::__split_buffer<int, std::allocator<int> &>::__split_buffer(size_type, size_type, __alloc_rr &)",
    "std::__compressed_pair_padding<int *>",
    "std::__compressed_pair_padding<int *>::__compressed_pair_padding()",
    "std::__compressed_pair_padding<int *>::~__compressed_pair_padding()",
    "std::__compressed_pair_padding<std::allocator<int> &>",
    "std::__compressed_pair_padding<std::allocator<int> &>::__compressed_pair_padding()",
    "std::__compressed_pair_padding<std::allocator<int> &>::~__compressed_pair_padding()",
    "std::__allocation_result<int *>",
    "std::__allocation_result<int *>::~__allocation_result()",
    "std::__allocate_at_least<std::allocator<int>>(std::allocator<int> &, size_t)",
    "std::allocator<int>::allocate(size_t)",
    "std::__element_count",
    "std::__libcpp_allocate<int>(__element_count, size_t)",
    "std::__is_overaligned_for_new(size_t)",
    "std::__libcpp_is_constant_evaluated()",
    "__builtin_is_constant_evaluated()",
    "__builtin_operator_new(__size_t)",
    "std::vector<int>::_ConstructTransaction",
    "std::vector<int>::_ConstructTransaction::_ConstructTransaction(vector<int> &, size_type)",
    "std::vector<int>::_ConstructTransaction::~_ConstructTransaction()",
    "std::vector<int>::__annotate_increase(size_type) const",
    "std::vector<int>::__annotate_delete() const",
    "std::vector<int>::__annotate_new(size_type) const",
    "std::vector<int>::__annotate_shrink(size_type) const",
    "std::vector<int>::__annotate_contiguous_container(const void *, const void * ) const",
    "std::__annotate_contiguous_container<std::allocator<int>>(const void *, const void *, const void *, const void * )",
    "std::vector<int>::data() const",
    "std::vector<int>::size() const",
    "std::vector<int>::capacity() const",
    "std::vector<int>::__recommend(size_type) const",
    "std::vector<int>::max_size() const",
    "std::allocator_traits<std::allocator<int>>::max_size<std::allocator<int>, 0>(const allocator_type &)",
    "std::allocator<int>::max_size() const",
    "std::numeric_limits<long>::max()",
    "std::__libcpp_numeric_limits<long>::max()",
    "std::__libcpp_numeric_limits<long>::__max",
    "std::min<unsigned long>(const unsigned long &, const unsigned long &)",
    "std::min<unsigned long, std::__less<void, void>>(const unsigned long &, const unsigned long &, std::__less<void, void>)",
    "std::max<unsigned long>(const unsigned long &, const unsigned long &)",
    "std::max<unsigned long, std::__less<void, void>>(const unsigned long &, const unsigned long &, std::__less<void, void>)",
    "std::__less<>",
    "std::__less<>::__less()",
    "std::__less<>::~__less()",
    "std::__less<>::operator()<unsigned long, unsigned long>(const unsigned long &, const unsigned long &) const",
    "std::__to_address<int>(int * )",
    "std::forward<const int &>(__libcpp_remove_reference_t<const int &> &)",
    "std::allocator<int>",
    "std::allocator_traits<std::allocator<int>>::construct<int, const int &, 0>(allocator_type &, int *, const int &)",
    "std::allocator<int>::construct<int, const int &>(int *, const int &)",
    "operator new(std::size_t, void * )",
    "std::vector<CaDiCaL::Var>",
    "std::vector<CaDiCaL::Var>::operator[](size_type)",
    "std::vector<CaDiCaL::Vec<CaDiCaL::Watch>>",
    "std::vector<CaDiCaL::Vec<CaDiCaL::Watch>>::empty() const",
    "std::vector<CaDiCaL::Vec<CaDiCaL::Watch>>::operator[](size_type)",
    "std::vector<long long>",
    "std::vector<long long>::(anonymous struct)",
    "std::vector<long long>::clear()",
    "std::vector<long long>::size() const",
    "std::vector<long long>::capacity() const",
    "std::vector<long long>::data() const",
    "std::vector<long long>::__base_destruct_at_end(pointer)",
    "std::vector<long long>::__annotate_shrink(size_type) const",
    "std::vector<long long>::__annotate_contiguous_container(const void *, const void * ) const",
    "std::allocator<long long>",
    "std::allocator<long long>::destroy(pointer)",
    "std::allocator_traits<std::allocator<long long>>::destroy<long long, 0>(allocator_type &, long long * )",
    "std::__to_address<long long>(long long * )",
    "std::__annotate_contiguous_container<std::allocator<long long>>(const void *, const void *, const void *, const void * )",
}


def select_declarations(extracted, selected):
    preamble, unit = extracted.split("\ncpp.prog source\n", 1)
    abi, body = unit.split("  defns\n", 1)
    body = body.rstrip()
    if not body.endswith("."):
        raise ValueError("Unterminated cpp2v declaration list")
    terms = {}
    for term in re.split(r"(?m)(?=^    \(D)", body[:-1]):
        match = re.match(r"^    \(D\w+ \(\* (.*?) \*\)", term)
        if not match:
            continue
        name = re.sub(r"\(unnamed struct at [^)]*:\d+:\d+\)", "(unnamed struct)", match[1])
        if term.startswith(("    (Dstruct ", "    (Ddestructor ")):
            # Clang includes the SDK's absolute path in anonymous-record
            # comments. The record's scoped AST name and layout stay intact.
            name = re.sub(r"\((anonymous|unnamed) struct at [^)]*:\d+:\d+\)", r"(\1 struct)", name)
        if term.startswith("    (Denum "):
            name = re.sub(r"::\(unnamed enum at .*:\d+:\d+\)$", "::(unnamed enum)", name)
        if name not in selected:
            continue
        if name in terms:
            raise ValueError(f"Ambiguous declaration in cpp2v output: {name}")
        term = term[:match.start(1)] + name + term[match.end(1):]
        terms[name] = term.rstrip()
    missing = selected - terms.keys()
    if missing:
        raise ValueError(f"Missing declarations in cpp2v output: {sorted(missing)}")

    sharing = {
        match[1]: match[0]
        for match in re.finditer(
            r"(?m)^#\[local\] Definition ([nt]\d+) : [\s\S]+?\.(?=\n)", preamble
        )
    }
    names = re.compile(r"\b[nt]\d+\b")
    declarations = "\n".join(terms.values())
    needed = set(names.findall(declarations))
    pending = list(needed)
    while pending:
        key = pending.pop()
        if key not in sharing:
            raise ValueError(f"Missing cpp2v sharing definition: {key}")
        dependencies = set(names.findall(sharing[key])) - needed
        needed.update(dependencies)
        pending.extend(dependencies)
    definitions = "\n".join(
        "\n".join(line.rstrip() for line in value.splitlines())
        for key, value in sharing.items() if key in needed
    )
    imports = preamble.split("#[local] Definition", 1)[0]
    return (
        imports
        + definitions
        + "\n#[local] Open Scope pstring_scope.\n\n"
        + "cpp.prog source\n"
        + abi
        + "  defns\n"
        + declarations
        + ".\n"
    )


def extract(src, sdk, raw, unit, selected):
    subprocess.run(
        [
            os.environ.get("CPP2V", "cpp2v"), "--comment", "--no-templates",
            "-o", str(raw), str(src / unit), "--", "-std=c++17",
            "-DQUIET", "-DNDEBUG", "-DNBUILD", "-fno-exceptions",
            "-fno-sized-deallocation",
            "-I" + str(src), "-isysroot", sdk,
        ],
        check=True,
    )
    return select_declarations(raw.read_text(encoding="utf-8"), selected)


def main(output, assignment_level=False, unit_learning=False, propagate=False):
    src = Path(__file__).resolve().parents[2] / "src"
    sdk = os.environ.get("SDKROOT") or subprocess.check_output(
        ["xcrun", "--show-sdk-path"], text=True
    ).strip()
    with tempfile.TemporaryDirectory() as directory:
        raw = Path(directory) / "unit.v"
        if assignment_level:
            body = extract(src, sdk, raw, "propagate.cpp", {
                "CaDiCaL::Internal::assignment_level(int, Clause * )",
                "CaDiCaL::Clause", "CaDiCaL::Clause::begin()", "CaDiCaL::Clause::end()",
            })
            Path(output).write_text(body, encoding="utf-8")
            return
        if unit_learning:
            body = extract(src, sdk, raw, "analyze.cpp", {
                "CaDiCaL::Internal", "CaDiCaL::Internal::learn_unit_clause(int)",
                "CaDiCaL::External", "CaDiCaL::External::check_learned_unit_clause(int)",
            })
            Path(output).write_text(body, encoding="utf-8")
            return
        if propagate:
            body = extract(src, sdk, raw, "propagate.cpp", {
                "CaDiCaL::Internal::propagate()", "CaDiCaL::Watch", "CaDiCaL::Watch::binary() const",
                "CaDiCaL::Clause",
                "CaDiCaL::Clause::GARBAGE_BIT",
                "CaDiCaL::Clause::get_flag(uint32_t) const",
                "CaDiCaL::Clause::garbage() const",
                "std::vector<int>",
                "std::vector<int>::operator[](size_type)",
                "CaDiCaL::Internal::cache_lines(size_t)",
                "CaDiCaL::Internal::cache_lines(size_t, size_t)",
                "CaDiCaL::Internal::build_chain_for_units(int, Clause *, bool)",
                "CaDiCaL::Internal::watch_literal(int, int, Clause * )",
                "CaDiCaL::Watch::Watch(int, Clause * )",
                "CaDiCaL::Watch::Watch()",
                "CaDiCaL::Watch::Watch(const Watch &)",
                "CaDiCaL::Watch::operator=(const Watch &)",
                "CaDiCaL::Watch::~Watch()",
                "CaDiCaL::Vec<CaDiCaL::Watch>",
                "CaDiCaL::Vec<CaDiCaL::Watch>::begin()",
                "CaDiCaL::Vec<CaDiCaL::Watch>::end()",
                "CaDiCaL::Vec<CaDiCaL::Watch>::size() const",
                "CaDiCaL::Vec<CaDiCaL::Watch>::grow(size_t)",
                "CaDiCaL::Vec<CaDiCaL::Watch>::push_back(const CaDiCaL::Watch &)",
                "CaDiCaL::Vec<CaDiCaL::Watch>::resize(size_t)",
            })
            Path(output).write_text(body, encoding="utf-8")
            return
        analyze = extract(src, sdk, raw, "analyze.cpp", ANALYZE_DECLARATIONS)
        decide = extract(src, sdk, raw, "decide.cpp", DECIDE_DECLARATIONS)
        propagation = extract(src, sdk, raw, "propagate.cpp", PROPAGATE_DECLARATIONS)
        external = extract(src, sdk, raw, "extprop.cpp", {
            "CaDiCaL::Internal", "CaDiCaL::Internal::ask_decision()", "CaDiCaL::Internal::notify_decision()",
        })
        variables = extract(src, sdk, raw, "var.cpp", {"CaDiCaL::Internal::check_var_stats()"})
    Path(output).write_text(
        analyze + "\nModule Decision.\n" + decide + "End Decision.\n"
        + "\nModule Propagation.\n" + propagation + "End Propagation.\n"
        + "\nModule External.\n" + external + "End External.\n"
        + "\nModule Variables.\n" + variables + "End Variables.\n",
        encoding="utf-8",
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output")
    fragment = parser.add_mutually_exclusive_group()
    fragment.add_argument("--assignment-level", action="store_true",
                          help="extract the stock reason-clause level calculation")
    fragment.add_argument("--unit-learning", action="store_true",
                          help="extract the stock unit-clause learning method and its external check")
    fragment.add_argument("--propagate", action="store_true",
                          help="extract stock propagation and its watch classification method")
    args = parser.parse_args()
    main(args.output, args.assignment_level, args.unit_learning, args.propagate)
