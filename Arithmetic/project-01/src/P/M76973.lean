import P.M58304
import P.M63034

set_option autoImplicit false
namespace w299695
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w645653

theorem w817462 {R j s : ℕ} (h : Le j R s) (k : ℕ) : Le (j + 3 * k) R (w733626^[k] s) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.add Le.v952775).pow Le.v952775

theorem w094558 {R N : ℕ} (hR : w524132 R) (hN : N ≤ R) : v122270 N ≤ E 2 R := by
  have a : ∀ j, Le j R N := fun _ => Le.v570375 hN
  have s : Le 4 R ((N + 4) * (2 * N + 9) + 1) :=
    ((((a 1).add Le.v952775).mul ((Le.mul Le.v952775 (a 0)).add Le.v952775)).add Le.v952775)
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * ((N * N + (N * N + 3)) * (N * N) + 1 + 1) := ⟨_, rfl⟩
  have w456038 : Le 7 R k := hk ▸ Le.mul Le.v952775 ((((((a 1).mul (a 1)).add (((a 0).mul (a 0)).add Le.v952775)).mul
    ((a 2).mul (a 2))).add Le.v952775).add Le.v952775)
  have K : Le (4 + 3 * k + 1) R (w219224 N) := hk ▸ (w817462 s _).add Le.v952775
  have c : Le (4 + 3 * k + 1 + 4) R (v122270 N) := ((Le.pow Le.v952775 K).add (a _)).add ((K.add Le.v952775).pow Le.v952775)
  have w475049 : Le 11 R (4 + 3 * k + 1 + 4) := ((Le.add Le.v952775 (Le.mul Le.v952775 w456038)).add Le.v952775).add Le.v952775
  exact ((c hR).trans (w249048 (w938564 hR w475049.mono) R)).trans (w566885 _ (w633640 1 R))

end w645653

theorem w201251 : w595886 := fun ι _ _ R hR hι => by
  refine ⟨w645653.v122270 (Fintype.card ι), w645653.w094558 hR hι, fun 𝔫 q δ U hp hq _ hU H x hx ht i j => ?_⟩
  have := w645653.v044035 𝔫.toSubmodule δ _ U q x rfl ⟨fun a ha b hb => 𝔫.lie_mem ha hb, hp, fun u hu => (hU u hu).1,
    fun u hu => (hU u hu).2, fun r hr x hx h i j => Int.natAbs_dvd.1 (H r.natAbs
      (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 hr)) x hx (fun u hu => Int.natAbs_dvd.2 (h u hu)) i j)⟩
    (Int.natCast_ne_zero.2 hq.ne') hx (fun w hw => trace_mul_comm x w ▸ ht w hw) i j
  exact_mod_cast this

end w299695
