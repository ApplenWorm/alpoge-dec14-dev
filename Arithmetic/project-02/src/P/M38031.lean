import P.M82316
import P.M32220

namespace w439130.w902588.w984841

open Module
open scoped NNReal Classical

private theorem v767216 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (cl : w325526)
    (P : w877358 k F) : P.val 0 = 0 := (P.v089108 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem w481346 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    {P : w877358 k F} {a : F} (h : P.v121985 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.v511322

theorem w441176 : w275090 := by
  intro cl hK hC hS w124500 _ hL L Ω F _ _ _ _ _ _ b S V hb hV X B f β hT hβ
  have K := hK L Ω F b S V hb hV
  have w151962 := hC L Ω F b S V hb hV f hT.full
  obtain ⟨a, w721173, huniq⟩ := w124500 L Ω F b S V hb hV X B f β hT hβ
  obtain ⟨w777486, hsum⟩ := hL L Ω F b S V hb hV X B f β a hT hβ w721173 huniq
  have ht : X.x - algebraMap Ω F a ≠ 0 := fun h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  obtain ⟨T, mem⟩ : ∃ T : Finset S.w931005, ∀ γ, γ ∈ T ↔ V.w993481 Ω f β γ := ⟨_, fun γ => (w151962.fin β).mem_toFinset⟩
  have hnb : V.o097893 Ω f β = T.card := by
    rw [w815563.o097893, ← Set.ncard_coe_finset]
    congr 1
    exact Set.ext fun γ => (mem γ).symm
  have slope : ∀ g, g ≠ 0 → ∑ᶠ (x) (_ : V.w056596 b f β x), x.v121985 g = ∑ γ ∈ T, V.v276258 Ω γ g := fun g hg => by
    rw [hS L Ω F b S V hb hV f β g hT.full hβ hg, w171112 _ _ T fun y h _ => (mem y).2 h,
      Finset.filter_true_of_mem fun y hy => (mem y).1 hy]
  have w813904 : β ∈ T := (mem β).2 (w890668 V hβ)
  have hpos : 0 < T.card := Finset.card_pos.2 ⟨β, w813904⟩
  have none : {y | V.w056596 b f β y ∧ y.v121985 (X.x - algebraMap Ω F a) ≠ 0}.ncard = 0 →
      (∀ y, V.w056596 b f β y → y.v121985 (X.x - algebraMap Ω F a) = 0) ∧ ∑ γ ∈ T, V.v276258 Ω γ (X.x - algebraMap Ω F a) = 0 := by
    intro h
    rw [Set.ncard_eq_zero (w569164 cl _ ht), Set.eq_empty_iff_forall_notMem] at h
    have h' : ∀ y, V.w056596 b f β y → y.v121985 (X.x - algebraMap Ω F a) = 0 := fun y hy => by
      by_contra h0
      exact h y ⟨hy, h0⟩
    refine ⟨h', ?_⟩
    rw [← slope _ ht, w171112 _ _ ∅ fun y h h0 => absurd (h' y h) h0]
    simp
  have single : T.card = 1 → T = {β} := fun h => by
    obtain ⟨γ, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.mem_singleton.1 w813904]
  rw [hsum, hnb]
  constructor
  · by_contra h
    have := (none (by omega)).2
    rw [single (by omega), Finset.sum_singleton] at this
    exact w721173 β (w890668 V hβ) this
  intro h
  by_cases h1 : T.card = 1
  · exact Or.inl fun γ hγ => by simpa [single h1] using (mem γ).2 hγ
  obtain ⟨w472461, w579418⟩ := none (by omega)
  obtain ⟨β', w713276, rfl⟩ : ∃ β', β' ≠ β ∧ T = {β, β'} := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (by omega : T.card = 2)
    rcases Finset.mem_insert.1 w813904 with rfl | h
    · exact ⟨y, hxy.symm, rfl⟩
    · obtain rfl := Finset.mem_singleton.1 h
      exact ⟨x, hxy, Finset.pair_comm _ _⟩
  have g1 := w890668 (Ω := Ω) V hβ
  have g2 := (mem β').1 (by simp)
  rw [Finset.sum_pair w713276.symm] at w579418
  refine Or.inr ⟨β', w713276, fun γ => by rw [← mem]; simp, ?_, a, w472461, fun heq => ?_⟩
  · rw [w777486 β g1, w777486 β' g2]
    omega
  obtain ⟨c, hc⟩ := K.scale β.1 _ ht
  have hc' : V.v β'.1 (c • (X.x - algebraMap Ω F a)) = 1 := by rw [K.smul, ← heq, ← K.smul, hc]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have key : ∀ γ : S.w931005, V.v γ.1 (c • (X.x - algebraMap Ω F a)) = 1 → V.v276258 Ω γ (X.x - algebraMap Ω F a) ≠ 0 →
      c • (X.x - algebraMap Ω F a) - 1 ≠ 0 ∧
        V.v276258 Ω γ (c • (X.x - algebraMap Ω F a) - 1) = min (V.v276258 Ω γ (X.x - algebraMap Ω F a)) 0 := by
    intro γ h hs
    rw [K.w697669 γ _ c h] at hs ⊢
    have e := K.sub γ.1 _ 1 h.le (by simp)
    rw [K.one] at e
    have h0 : V.red γ.1 (c • (X.x - algebraMap Ω F a) - 1) ≠ 0 := fun h0 => by
      rw [sub_eq_zero.1 (e.symm.trans h0)] at hs
      exact hs (γ.2.v976526 cl.w633397)
    have h1 := (hV.w978195 (hV.w719955 h.le (by simp))).2 h0
    refine ⟨fun h => by simp [h] at h1, ?_⟩
    rw [K.w697669 γ _ 1 (by rwa [one_smul]), one_smul, e, sub_eq_add_neg,
      γ.2.w108005 cl (w481346 hs) (by simp) (by rwa [γ.2.w007814 cl.w633397]),
      γ.2.w007814 cl.w633397]
  obtain ⟨w450000, w456038⟩ := key β hc (w721173 β g1)
  have w475049 := (key β' hc' (w721173 β' g2)).2
  have w303567 := w943250 cl (V.w056596 b f β) w450000 fun y hy => y.w305260 cl.w633397 cl.w252861
    (Or.inr (by rw [Algebra.smul_def, y.w107207 cl.w633397 cl.w041664 hc0, w472461 y hy]))
    (Or.inr (y.v976526 cl.w633397).ge)
  rw [slope _ w450000, Finset.sum_pair w713276.symm, w456038, w475049] at w303567
  have := w721173 β g1
  omega

end w439130.w902588.w984841
