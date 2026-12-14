module
public import P.M46938
public import P.M82955
public import P.M90872

@[expose] public section

noncomputable section
namespace w387988.w898504
open Finset Real NumberField IsDedekindDomain Module
open scoped Classical

theorem v478784 : w353198 := by
  intro K K' _ _ _ _ φ S
  let _ : Algebra K' K := φ.toAlgebra
  have hφ : ∀ x, φ x = algebraMap K' K x := fun _ => rfl
  obtain ⟨u, e, f, he, hf, w472461, hnorm, hsurj, hsum⟩ := w353198.w148971.w904187 K' K
  have w795580 : (finrank ℚ K : ℝ) = finrank K' K * finrank ℚ K' := by
    rw [← Module.finrank_mul_finrank ℚ K' K]; push_cast; ring
  have hd' : (0 : ℝ) < finrank ℚ K' := by exact_mod_cast Module.finrank_pos
  have hd : (0 : ℝ) < finrank K' K := by exact_mod_cast Module.finrank_pos
  have w463900 : ∀ {L : Type} [Field L] [NumberField L] (p : HeightOneSpectrum (𝓞 L)), 0 ≤ w370835 p :=
    fun p => Real.log_natCast_nonneg _
  refine ⟨fun x => ?_, S.image u, ?_, fun x => ?_, fun x hx hS p hp => ?_⟩
  · simp only [v818239, hφ, w353198.w815615.w995114, w795580]
    field_simp
  · have h1 : ∑ p ∈ S.image u, w370835 p ≤ ∑ q ∈ S, w370835 q := by
      refine (Finset.sum_image_le_of_nonneg fun p _ => w463900 p).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [hnorm q]
      have : (1 : ℝ) ≤ f q := by exact_mod_cast hf q
      nlinarith [w463900 (u q)]
    have h0 : 0 ≤ ∑ p ∈ S.image u, w370835 p := Finset.sum_nonneg fun p _ => w463900 p
    rw [div_le_iff₀ hd']
    have : (1 : ℝ) ≤ finrank ℚ K' := by exact_mod_cast Module.finrank_pos
    nlinarith
  · set g : HeightOneSpectrum (𝓞 K') → ℝ := fun p => (max 0 (v121985 p x) : ℝ) * w370835 p with hg
    have hg0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (le_max_left _ _) (w463900 p)
    have w220495 : ∀ q ∈ S, (max 0 (v121985 q (φ x)) : ℝ) * w370835 q = (e q * f q : ℕ) * g (u q) := by
      intro q _
      rw [hφ, w472461, hnorm]
      have hm : max 0 ((e q : ℝ) * v121985 (u q) x) = e q * max 0 (v121985 (u q) x : ℝ) := by
        rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero]
      simp only [hg, Int.cast_mul, Int.cast_natCast, hm, Nat.cast_mul]
      ring
    have w137697 : ∑ q ∈ S, (max 0 (v121985 q (φ x)) : ℝ) * w370835 q ≤
        finrank K' K * ∑ p ∈ S.image u, g p := by
      rw [Finset.sum_congr rfl w220495,
        ← Finset.sum_fiberwise_of_maps_to (g := u) (t := S.image u) (fun q hq => Finset.mem_image_of_mem u hq),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have w423081 : ∀ q ∈ S.filter (fun q => u q = p), ((e q * f q : ℕ) : ℝ) * g (u q) = (e q * f q : ℕ) * g p := by
        intro q hq; rw [(Finset.mem_filter.1 hq).2]
      rw [Finset.sum_congr rfl w423081, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hg0 p)
      exact_mod_cast hsum p _ fun q hq => (Finset.mem_filter.1 hq).2
    rw [w795580, div_le_div_iff₀ (by positivity) hd']
    calc (∑ q ∈ S, (max 0 (v121985 q (φ x)) : ℝ) * w370835 q) * finrank ℚ K'
        ≤ (finrank K' K * ∑ p ∈ S.image u, g p) * finrank ℚ K' :=
          mul_le_mul_of_nonneg_right w137697 hd'.le
      _ = (∑ p ∈ S.image u, g p) * (finrank K' K * finrank ℚ K') := by ring
  · obtain ⟨q, rfl⟩ := hsurj p
    have hq : q ∉ S := fun h => hp (Finset.mem_image_of_mem u h)
    have := hS q hq
    rw [hφ, w472461] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast (he q).ne')
    · exact h

end w387988.w898504
