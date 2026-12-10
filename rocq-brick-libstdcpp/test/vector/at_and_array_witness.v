(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.auto.cpp.prelude.proof.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
From skylabs.brick.libstdcpp Extra Dependency "cpp_environment" as cpp_environment.
Require Import skylabs.brick.libstdcpp.allocator.spec.
Require Import skylabs.brick.libstdcpp.vector.spec.

#[environment="cpp_environment"]
cpp.prog source flags "-std=c++20 -stdlib=libstdc++" prog cpp:{{
  #include <vector>

  int read_at_const(const std::vector<int>& v) {
    return v.at(1);
  }

  void write_at_mut(std::vector<int>& v, int x) {
    v.at(0) = x;
  }
}}.

Section with_cpp.
  Context `{Σ : cpp_logic, σ : genv}.

  cpp.spec "read_at_const(const std::vector<int, std::allocator<int>>&)" from source as read_at_const_spec with
    (\arg{vp} "v" (Vptr vp)
     \with q st a b
     \prepost vp |-> std.vector.R_cap Tint q 2 st [a; b]
     \post[Vint b] emp).

  cpp.spec "write_at_mut(std::vector<int, std::allocator<int>>&, int)" from source as write_at_mut_spec with
    (\arg{vp} "v" (Vptr vp)
     \arg{x} "x" (Vint x)
     \with st a b
     \pre vp |-> std.vector.R_cap Tint 1$m 2 st [a; b]
     \post vp |-> std.vector.R_cap Tint 1$m 2 st [x; b]).

  Lemma read_at_const_ok : verify[source] read_at_const_spec.
  Proof.
    verify_spec; go.
  Qed.

  Lemma write_at_mut_ok : verify[source] write_at_mut_spec.
  Proof.
    verify_spec; go.
  Qed.

  Lemma spineR_buffer_array_type (vp : ptr) q size st :
    (0 < std.vector.capacity st)%Z ->
    vp |-> std.vector.spineR Tint (std.allocator.T Tint) q size st
    |-- type_ptr (Tarray Tint (Z.to_N (std.vector.capacity st))) (std.vector.base_pointer st) **
        vp |-> std.vector.spineR Tint (std.allocator.T Tint) q size st.
  Proof.
    intros Hcap. iIntros "Hs".
    iDestruct (observe (vp |-> pureR ([| (0 < std.vector.capacity st)%Z |] -*
      type_ptr (Tarray Tint (Z.to_N (std.vector.capacity st))) (std.vector.base_pointer st)))
      with "Hs") as "#Hw".
    iFrame "Hs". rewrite _at_pureR. by iApply "Hw".
  Qed.
End with_cpp.
