module
public import P.M55102
public import P.M24509

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem w063229 : w443065 := by
  intro C hC w702947 w516132 W L M f a hΔ hL hM w998263 w510431
  obtain ⟨m, hm1, w154262, hm⟩ := w702947 W M f a hM w998263 w510431
  have hconst := (w516132 M f a hM w510431).2.2.1
  obtain ⟨t, w038255, w371273, ht⟩ := w808361.w874005 (w924160 a) (Gamma1 M) L.lattice
    (fun γ hγ => hconst γ (Gamma1_in_Gamma0 M hγ)) (C * log (2 * M))
    (fun t δ hδ hinj => hC W L M M f a hΔ hL hM dvd_rfl w998263 w510431 t δ hδ hinj)
  refine ⟨m * t, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_, ?_⟩
  · have hm' : (m : ℝ) ≤ 60 := by exact_mod_cast w154262
    have w846707 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    push_cast
    nlinarith
  · intro γ hγ τ
    obtain ⟨γ', hγ', h⟩ := hm γ hγ
    have key := ht γ' hγ' τ
    rw [← h] at key
    push_cast
    convert key using 1
    ring

end w387988
