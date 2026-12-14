import P.M80115
import P.M79095

namespace w439130.w906888

open Matrix

theorem w043517 : w168295 := by
  classical
  intro d N M y hy
  obtain ⟨r, w, ρ, -, w354601, w077748, -⟩ := w262924 M
  let e : Fin N → Fin N → ℤ := fun j => ρ (Pi.single j 1)
  have hint : ∀ j, ∃ m : ℤ, ∑ i, y i * (e j i : ℝ) = m := fun j => hy _ (w354601 _)
  choose m hm using hint
  refine ⟨m, fun k hk => ?_⟩
  have hk' : k = ∑ j, k j • e j := by
    have h : ρ k = ∑ j, k j • e j := by
      conv_lhs => rw [← Finset.univ_sum_single k]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show Pi.single j (k j) = k j • (Pi.single j 1 : Fin N → ℤ) by
        ext i; by_cases h : i = j <;> simp [h], map_zsmul]
    exact (w077748 k hk).symm.trans h
  have hki : ∀ i, (k i : ℝ) = ∑ j, (k j : ℝ) * (e j i : ℝ) := by
    intro i
    have h := congrFun hk' i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    exact_mod_cast h
  calc ∑ i, y i * (k i : ℝ) = ∑ i, y i * ∑ j, (k j : ℝ) * (e j i : ℝ) :=
        Finset.sum_congr rfl fun i _ => by rw [← hki i]
    _ = ∑ j, (k j : ℝ) * ∑ i, y i * (e j i : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ j, ((m j * k j : ℤ) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hm j]
        push_cast
        ring

end w439130.w906888
