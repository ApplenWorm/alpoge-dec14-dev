import P.M01260

noncomputable section

namespace w439130.w902588.Pair.w111220

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : v752461 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

theorem w897692 (hM : w476863 L t) {j : V ≃+ V'} {ν : w267866 L t → V → ℝ≥0} {ν' : w267866 L t → V' → ℝ≥0}
    {e : Fin r → V} (w895881 : w905897 N σ j ν ν' e) {b : w267866 L t} (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c)
    {H : Matrix (Fin r) (Fin r) Ω} (hH : ∀ i l, H i l ∈ N.1) (w041700 : w430315 b.1 (ν b) fun i => ∑ l, H i l • e l) :
    w430315 b.1 (ν' b) fun i => j (∑ l, H i l • e l) := by
  obtain ⟨b', hb'⟩ := hM.move σ b
  obtain ⟨γ, hγ⟩ := hM.conj N b b' fun a ha => by rw [hb' a, hcol a ha]
  intro a
  have hj : ∑ i, a i • j (∑ l, H i l • e l) = j (∑ i, σ.symm (a i) • ∑ l, H i l • e l) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w895881.w144029, AlgEquiv.apply_symm_apply]
  rw [hj, w895881.conj b b' hb', v801307.v761929 w895881.w129731 hH γ b b' hγ, w041700]
  congr 1
  funext i
  rw [← hγ, hb', AlgEquiv.apply_symm_apply]

theorem w440430 (N : v752461 L t) (l : L) : algebraMap L Ω l ∈ N.1 :=
  N.1.algebraMap_mem ⟨algebraMap L Ω l, L⟮t⟯.algebraMap_mem l⟩

theorem w725604 (hM : w476863 L t) {b : w267866 L t} {w : Ω} (hw : w553964 (b.1 w) = b.v791575 N) :
    0 < b.1 w ∧ b.1 w < 1 ∧ ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-b.v791575 N) := by
  have hpos := (hM.w405995 N b).1
  have h0 : b.1 w ≠ 0 := by
    intro h
    rw [h, w299637] at hw
    linarith
  have hp : (0 : ℝ) < b.1 w := by exact_mod_cast pos_iff_ne_zero.mpr h0
  have w463900 : Real.log (b.1 w) = -b.v791575 N := by
    unfold w553964 at hw
    linarith
  refine ⟨pos_iff_ne_zero.mpr h0, ?_, ?_⟩
  · have : Real.log (b.1 w) < 0 := by linarith
    exact_mod_cast (Real.log_neg_iff hp).mp this
  · rw [← w463900, Real.exp_log hp]

theorem w071392 (hM : w476863 L t) {b : w267866 L t} (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) {w : Ω}
    (hw : w553964 (b.1 w) = b.v791575 N) {c : Ω} (hc : c ∈ N.1) (hc1 : b.1 c ≤ 1) : b.1 (σ c - c) ≤ b.1 w := by
  obtain ⟨l, hl⟩ := hM.residue b c hc1
  have w644470 : σ (algebraMap L Ω l) = algebraMap L Ω l := σ.commutes ⟨algebraMap L Ω l, L⟮t⟯.algebraMap_mem l⟩
  have hmN : c - algebraMap L Ω l ∈ N.1 := sub_mem hc (w440430 N l)
  have hs : σ c - c = σ (c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by
    rw [map_sub, w644470]
    ring
  have key : b.1 (c - algebraMap L Ω l) ≤ b.1 w := by
    by_cases hm0 : c - algebraMap L Ω l = 0
    · rw [hm0, Valuation.map_zero]
      exact zero_le
    obtain ⟨w398848, -, -⟩ := w725604 hM hw
    obtain ⟨hunit, -, w098827⟩ := hM.w405995 N b
    obtain ⟨n, hn⟩ := w098827 _ hmN
    have hp : (0 : ℝ) < b.1 (c - algebraMap L Ω l) := by
      exact_mod_cast pos_iff_ne_zero.mpr ((b.1.ne_zero_iff).mpr hm0)
    have hlt : Real.log (b.1 (c - algebraMap L Ω l)) < 0 :=
      Real.log_neg hp (by exact_mod_cast hl)
    have hn1 : (1 : ℝ) ≤ n := by
      have h1 : (0 : ℝ) < n * b.v791575 N := by
        rw [← hn]
        unfold w553964
        linarith
      have h2 : (0 : ℝ) < n := pos_of_mul_pos_left h1 hunit.le
      exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast h2)
    have hle : w553964 (b.1 w) ≤ w553964 (b.1 (c - algebraMap L Ω l)) := by
      rw [hw, hn]
      nlinarith
    have hle' : Real.log (b.1 (c - algebraMap L Ω l)) ≤ Real.log (b.1 w) := neg_le_neg_iff.mp hle
    exact_mod_cast (Real.log_le_log_iff hp (by exact_mod_cast w398848)).mp hle'
  rw [hs]
  exact (b.1.map_sub _ _).trans (max_le ((hcol _ hmN).trans_le key) key)

end w439130.w902588.Pair.w111220
