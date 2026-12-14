import P.M47433
import P.M32220

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w725191 : w231053 := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ
  have hC := G.w482450
  have hV := hM.tow398337
  have w802905 := S.other β (S.w842525.mp hβ)
  refine ⟨fun hg => ?_, fun s s' hs hs' => ?_⟩
  · obtain ⟨y, hy⟩ := approx hC S S.v259673 (fun δ => δ.2.v901826) fun _ => 2
    have w223984 : ∀ δ ∈ S.v259673, δ.2.v121985 (y δ.1) = 1 := fun δ hδ => by
      have p := δ.2.w768506 hC.w477299
      rcases hy δ hδ with h | h
      · rwa [sub_eq_zero.mp h]
      · rw [← add_sub_cancel δ.2.v901826 (y δ.1), δ.2.w762136 hC (δ.2.w211839 hC.w477299) (by omega), p]
    let y' : ∀ i, S.K i := fun i => if i = (S.w224517 β).1 then 0 else y i
    have y2 : ∀ δ ∈ S.v259673, δ.2.v494659 0 (y' δ.1) ∧ δ.2.val (y' δ.1) = 0 := fun δ hδ => w849505 hC _ (by
      simp only [y', map_zero, sub_zero]
      split_ifs
      exacts [.inl rfl, .inr (w223984 δ hδ).ge])
    have w199037 : ∀ δ, M.w199037 (fun _ => (1 : Ω)) (fun _ => 1) δ = 1 := fun δ => by
      rw [w289150.w199037, inv_one, one_smul, hV.w668737]
    obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM (fun _ => 1) (fun _ => 1) {(S.w224517 β).1} ∅ y'
      (fun _ => one_ne_zero) (fun _ _ => ⟨rfl, by simp⟩)
      (fun γ hγ h1 h2 => S.other γ (S.w842525.mp hγ) (h2.trans h1.symm))
      (by
        rintro _ rfl
        rw [hg, Finset.sum_eq_zero fun δ _ => by rw [w199037, δ.2.v976526 hC.w633397]]
        norm_num)
      (fun δ hδ => by
        rw [w199037, w199037, mul_one, mul_one, (y2 δ hδ).2, (y2 _ (S.w093545.mpr hδ)).2]
        exact ⟨(y2 δ hδ).1, rfl⟩)
      fun δ _ h => .inl (if_pos (h.resolve_right (Finset.notMem_empty δ)))
    simp only [one_smul, mul_one] at a1 a2
    have w560602 : β.2.v121985 (M.red β.1 a) = 1 := by rw [(a1 _).2, show y' β.1 = y β.1 from if_neg w802905.symm, w223984 β hβ]
    refine ⟨a, fun x ⟨γ, h1, h2⟩ => ?_, (hV.w978195 (a1 _).1).mpr fun h => ?_, w560602⟩
    · by_cases hγ : γ ∈ S.v259673
      exacts [a2 γ hγ x h2, a3 γ hγ (.inl h1) x h2]
    · rw [h, w877358.v511322] at w560602
      exact zero_ne_one w560602
  have small : ∀ r : Ω, r ≠ 0 → b.1 r < 1 → ∃ g : F, M.v β.1 g = 1 ∧ M.v (S.w224517 β).1 g = b.1 r := by
    intro r w575353 r1
    obtain ⟨-, -, x1, w838305⟩ := K.coord L Ω F t hB X b S M hM β
    have w862646 := (w607921 ((map_ne_zero (M.v (S.w224517 β).1)).mpr fun h => by simp [h] at x1)).mp (w838305 hβ).1
    obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr ((map_ne_zero b.1).mpr w575353)) w862646
    have w450000 : k ≠ 0 := by
      rintro rfl
      exact r1.not_gt (by simpa using hk)
    obtain ⟨ξ, rfl⟩ := hB.v263823 r (Nat.pos_of_ne_zero w450000)
    rw [map_pow] at hk r1
    obtain ⟨d1, -, d3⟩ := (K.clear L Ω F t hB X b S M hM β).1 ξ
      ⟨(pow_lt_one_iff w450000).mp r1, fun _ => lt_of_pow_lt_pow_left₀ k zero_le hk⟩
    exact ⟨_ ^ k, by rw [map_pow, d1, one_pow], by rw [map_pow, map_pow, d3 hβ]⟩
  obtain ⟨g, g1, g2⟩ : ∃ g : F, M.v β.1 g = 1 ∧ M.v (S.w224517 β).1 g = b.1 (s' / s) := by
    rcases lt_trichotomy (b.1 (s' / s)) 1 with h | h | h
    · exact small _ (div_ne_zero hs' hs) h
    · exact ⟨1, map_one _, (map_one _).trans h.symm⟩
    · obtain ⟨g, g1, g2⟩ := small (s' / s)⁻¹ (inv_ne_zero (div_ne_zero hs' hs))
        (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
      exact ⟨g⁻¹, by rw [map_inv₀, g1, inv_one], by rw [map_inv₀, g2, map_inv₀, inv_inv]⟩
  exact ⟨s • g, by rw [hV.w098248, g1, mul_one], by rw [hV.w098248, g2, ← map_mul, mul_div_cancel₀ _ hs]⟩

end w439130.w902588.w281130
