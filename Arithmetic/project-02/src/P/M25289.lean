import P.M82316
import P.M33241
import P.M32220
import P.M18351

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w736454 : w062755 := by
  intro hC hK w436837 hB L Ω F _ _ _ _ _ _ b S V hb hV f β hn hβ a ha
  have ch := w436837 L Ω F b S V hb hV f hn.full
  obtain ⟨R, hR⟩ := ch.ring
  let M : Submonoid F :=
    { carrier := {s | s ∈ V.A Ω f ∧ V.ev β s = 1}
      mul_mem' h h' := ⟨hR.le (R.mul_mem (hR.ge h.1) (hR.ge h'.1)),
        by rw [ch.w254328 β hβ _ h.1 _ h'.1, h.2, h'.2, one_mul]⟩
      one_mem' := ⟨hR.le R.one_mem, by simpa using ch.w046667 β 1 1 (by simp)⟩ }
  have kill : ∀ x : w877358 Ω F, x.v494659 0 f → ¬V.w056596 b f β x → ∃ s ∈ M, x.v494659 1 s := fun x hx h => by
    obtain ⟨g, hg, h1⟩ : ∃ g ∈ V.A Ω f, 1 ≤ b (x.val g - algebraMap L Ω (V.ev β g)) := by
      by_contra hh
      push Not at hh
      exact h ⟨hβ, hx, hh⟩
    set c := x.val g - algebraMap L Ω (V.ev β g) with hc
    have c0 : c ≠ 0 := fun h0 => by simp [h0] at h1
    have ci := ch.const (-c⁻¹) (by rw [Valuation.map_neg, map_inv₀]; exact inv_le_one_of_one_le₀ h1)
    have cm := ch.const _ (hb.v159485 (-V.ev β g))
    have m1 : g + w220534 Ω (-V.ev β g) ∈ V.A Ω f := hR.le (R.add_mem (hR.ge hg) (hR.ge cm))
    have w066881 := hR.le (R.mul_mem (hR.ge m1) (hR.ge ci))
    refine ⟨_, ⟨hR.le (R.add_mem R.one_mem (hR.ge w066881)), ?_⟩, ?_⟩
    · rw [ch.w265443 β hβ _ M.one_mem.1 _ w066881, M.one_mem.2, ch.w254328 β hβ _ m1 _ ci, ch.w265443 β hβ _ hg _ cm,
        ch.w046667 β _ (-V.ev β g) (by simp), add_neg_cancel, zero_mul, add_zero]
    · have := x.w058150 hC.w633397 (x.w424189 hC (hg.1 x hx)) (x.w133803 hC.w041664 (-c⁻¹))
      rw [add_zero] at this
      convert this using 1
      have e : algebraMap Ω F c * (algebraMap Ω F c)⁻¹ = 1 := mul_inv_cancel₀ (by simpa using c0)
      nth_rewrite 1 [hc] at e
      simp only [w220534, map_neg, map_inv₀, map_sub] at e ⊢
      linear_combination -e
  choose! σ hσ hσ' using kill
  obtain ⟨s, hs, -, -, s1, s2, -⟩ := hB L Ω F b S V hb hV f β 0 hn hβ (Or.inl rfl)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i, V.v i (s ^ n * a) ≤ 1 := by
    have : ∀ i, ∃ n : ℕ, V.v i s ^ n * V.v i a ≤ 1 := fun i => by
      by_cases h : V.v i a ≤ 1
      · exact ⟨0, by simpa using h⟩
      · have h0 : 0 < V.v i a := zero_lt_one.trans (not_le.1 h)
        obtain ⟨n, h1⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h0)
          (s2 i (by rintro rfl; exact h ha.2.1) (by rintro rfl; exact h ha.2.2))
        exact ⟨n, (mul_le_mul_left h1.le _).trans (inv_mul_cancel₀ h0.ne').le⟩
    choose n hn using this
    refine ⟨Finset.univ.sup n, fun i => ?_⟩
    rw [map_mul, map_pow]
    exact (mul_le_mul_left (pow_le_pow_of_le_one zero_le (hs.2 i) (Finset.le_sup (Finset.mem_univ i))) _).trans (hn i)
  have fin : {x : w877358 Ω F | x.v494659 0 f ∧ ¬x.v494659 0 a}.Finite := by
    by_cases h0 : a = 0
    · simp [h0, w877358.v494659]
    · exact (hC.w907986 Ω F a h0).subset fun x h h1 => h.2 (Or.inr h1.ge)
  have tm : ∀ T ⊆ fin.toFinset, ∏ x ∈ T, σ x ^ (-x.v121985 a).toNat ∈ M := fun T hT => M.prod_mem fun x hx =>
    M.pow_mem (hσ x (fin.mem_toFinset.1 (hT hx)).1 fun h => (fin.mem_toFinset.1 (hT hx)).2 (ha.1 x h)) _
  have w942729 := M.pow_mem (x := s) ⟨hs, s1⟩ n
  have w204465 := M.mul_mem (tm _ subset_rfl) w942729
  refine ⟨_, w204465.1, w204465.2, fun x hx => ?_, fun i => mul_assoc _ _ a ▸ hV.w585049 ((tm _ subset_rfl).1.2 i) (hn i)⟩
  by_cases h : x.v494659 0 a
  · simpa using x.w058150 hC.w633397 (w204465.1.1 x hx) h
  · rw [← Finset.mul_prod_erase _ _ (fin.mem_toFinset.2 ⟨hx, h⟩)]
    refine x.w826404 ?_ (x.w058150 hC.w633397 (x.w058150 hC.w633397 (x.w058150 hC.w633397
      (w830022 hC x (hσ' x hx fun hh => h (ha.1 x hh)) _) ((tm _ (Finset.erase_subset _ _)).1.1 x hx)) (w942729.1.1 x hx))
      (Or.inr le_rfl))
    omega

end w439130.w902588.w984841
