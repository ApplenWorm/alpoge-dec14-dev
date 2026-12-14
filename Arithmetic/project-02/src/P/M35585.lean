import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w751233 : w885431 := by
  intro T hb hI hT L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E μ k s t hE hP
  have hC := T.w537204.w482450
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have w283160 := (hb L Ω F t₀ hB X b S M hM k).1
  have id := hI L Ω F t₀ hB X b S M hM
  have w510753 := (T.rings L Ω F t₀ hB X b S M hM).2
  have sk := T.loc.skel L S
  have hS := hE.w093986
  have en : ∀ {β}, β ∈ S.w076362 ↔ β ∈ S.v259673 ∧ 0 < S.d β.1 := Finset.mem_filter
  have fa : ∀ β ∈ S.w076362, S.val (S.w224517 β).1 = 2 ∧ S.w278090 β ∈ S.w076362 := fun β h => (sk.2.2.2.2.1 hS β (en.1 h).1).2 h
  have fb := fun β h => sk.2.2.2.1 β (en.1 h).1 (fa β h).1
  have w355724 := fun γ => M.w766522 hC hM.tow398337 γ hE.small.2.le
  have w654577 := fun β (h : β ∈ E) => hT L Ω F t₀ hB X b S M hM hS β (hE.w755921.1 h)
    ((hE.len β h).1.trans_lt (hE.len β h).2) k
  have sh := fun β (h : β ∈ E) => hP.short _ (fa β (hE.w755921.1 h)).2 ((hE.w755921.2 β (hE.w755921.1 h)).mp h)
  have w684822 := fun β h => w654577 β h s hP.mem.1 (hP.node β (en.1 (hE.w755921.1 h)).1).1 (sh β h).1 μ (hE.len β h).1
  have tt := fun β h => w654577 β h t hP.mem.2.1 (hP.node β (en.1 (hE.w755921.1 h)).1).2 (sh β h).2 μ (hE.len β h).1
  have fl : ∀ γ ∈ S.v259673, ∀ a, w869807 X M (S.w224517 γ) k s t a → w869807 X M γ k s t a := by
    rintro γ hγ _ ⟨u, hu, v, w573381, rfl⟩
    rw [M.w873980] at hu w573381
    have m1 : (-1) ^ k ∈ M.ring hC γ := pow_mem (neg_mem (one_mem _)) _
    refine ⟨_, mul_mem m1 hu, _, mul_mem m1 w573381, ?_⟩
    rw [(T.loc.w140320 L Ω F t₀ hB X b S M hM γ hγ).1, neg_pow]
    ring
  have lo : ∀ β ∈ E, ∀ a, w360801 M β a → w869807 X M β k s t (μ • a) := by
    rintro β hβ _ ⟨a, ha, a', ha', rfl⟩
    have n1 := (en.1 (hE.w755921.1 hβ)).1
    obtain ⟨a1, m1, g1, w066881, -, e1⟩ := (w684822 β hβ).2
    obtain ⟨a0, w894543, w586492, w258653, u0, e0⟩ := (tt β hβ).2
    obtain ⟨l1, w702372⟩ := hP.long β hβ
    obtain ⟨-, -, -, -, -, w674330, w399631, w514551⟩ := id β
    rw [v951689, e1, w514551 n1 _ m1 _ (w674330 μ hE.small.2.le _ w066881)] at l1
    rw [v951689, e0, w514551 n1 _ w894543 _ (w674330 μ hE.small.2.le _ w258653)] at w702372
    have x1 := (hM.par β).2.1
    have x0 : M.red β.1 (M.par β) ≠ 0 := fun h => by simp [h, w877358.v511322] at x1
    have v1 : M.ev β a1 ≠ 0 := by
      have w575353 : M.red β.1 a1 ≠ 0 := fun h => by simp [h, w877358.v511322] at l1
      rw [hC.w633397 _ _ _ _ _ x0 w575353, x1] at l1
      exact (w877358.v385516 _ hC w575353 (hm.value β _ m1).1).mpr (by omega)
    have v0 : M.ev β a0 = 0 := (w877358.v089108 _ hC (hm.value β _ w894543).1).mpr <| by
      by_cases w575353 : M.red β.1 a0 = 0
      · exact .inl w575353
      · rw [w877358.w428718 _ (mul_ne_zero x0 w575353), hC.w633397 _ _ _ _ _ x0 w575353, x1] at w702372
        exact .inr (by omega)
    replace m1 : a1 ∈ M.ring hC β := m1
    replace w894543 : a0 ∈ M.ring hC β := w894543
    replace w066881 : g1 ∈ M.ring hC β := w066881
    replace w258653 : w586492 ∈ M.ring hC β := w258653
    have w087246 := mul_mem m1 w258653
    have w105579 := mul_mem w894543 (neg_mem w066881)
    obtain ⟨d0, d1⟩ := ((w510753 β).2.2.2 _ (add_mem w087246 w105579)).2.2.2.mp (by
      rw [(w399631 _ w087246 _ w105579).1, (w399631 _ m1 _ w258653).2, (w399631 _ w894543 _ (neg_mem w066881)).2, v0, zero_mul, add_zero]
      exact mul_ne_zero v1 u0)
    refine ⟨_, mul_mem (sub_mem (mul_mem w258653 (mul_mem (w355724 β) ha)) (mul_mem w894543 ha')) d1,
      _, mul_mem (sub_mem (mul_mem m1 ha') (mul_mem w066881 (mul_mem (w355724 β) ha))) d1, ?_⟩
    rw [e1, e0, ← mul_assoc _ _ _⁻¹, ← mul_assoc _ _ _⁻¹, ← add_mul, eq_mul_inv_iff_mul_eq₀ d0]
    simp only [Algebra.smul_def]
    ring
  have w059037 : ∀ γ : S.w931005, S.d γ.1 = 0 → S.w224517 γ ∉ E → ∀ a ∈ M.v129527 γ, w869807 X M γ k s t (μ • a) := fun γ h h' a ha => by
    have v2 := sk.1 γ.1
    rw [h, (hS.1 _).2 h] at v2
    obtain ⟨δ, hδ⟩ := Finset.card_pos.mp (show 0 < S.val γ.1 by omega)
    obtain ⟨w930011, w196474⟩ := Finset.mem_filter.mp hδ
    have w802905 : S.w224517 δ ∈ S.w076362 := en.2 ⟨S.w093545.mpr w930011, (hS.2 δ w930011).mp (w196474 ▸ h)⟩
    obtain ⟨β, hβ, e⟩ : ∃ β ∈ E, γ.1 = (S.w224517 β).1 := by
      by_cases h2 : S.w224517 δ ∈ E
      · exact ⟨_, h2, by rw [S.w460929, w196474]⟩
      · obtain ⟨f1, -, -, w816711⟩ := fb _ w802905
        exact ⟨_, not_not.mp (mt (hE.w755921.2 _ w802905).mpr h2), by
          rw [(w816711 _ (S.w093545.mpr f1)).mpr (.inr rfl), S.w460929, w196474]⟩
    obtain ⟨u, hu, e'⟩ := (w684822 β hβ).1 γ e fun h2 => h' (by rwa [h2, S.w460929])
    exact ⟨_, (M.ring hC γ).mul_mem hu ha, 0, (M.ring hC γ).zero_mem, by rw [Algebra.smul_def, e']; ring⟩
  intro γ a ha w513829
  by_cases h1 : γ ∈ E
  · exact lo γ h1 a (w513829 (.inl h1))
  by_cases h2 : S.w224517 γ ∈ E
  · exact fl γ (S.w093545.mp (en.1 (hE.w755921.1 h2)).1) _ (lo _ h2 a (((id γ).1 a).mpr (w513829 (.inr h2))))
  rcases (hS.1 γ.1).1.eq_or_lt with h3 | h3
  · exact w059037 γ h3.symm h2 a ha
  by_cases h4 : γ ∈ S.v259673
  · exact fl γ h4 _ (w059037 _ ((hS.2 _ (S.w093545.mpr h4)).mpr (by rwa [S.w460929])) (by rwa [S.w460929]) a
      (by rwa [M.w873980]))
  have m := (id γ).2.2.2.2.2.1 μ hE.small.2.le a ha
  rcases hP.smooth γ h4 h3 with h | h
  · obtain ⟨d0, d1⟩ := ((w510753 γ).2.2.2 _ ((w283160 s).mp hP.mem.1 γ)).2.2.2.mp h
    exact ⟨_, (M.ring hC γ).mul_mem d1 m, 0, (M.ring hC γ).zero_mem, by rw [mul_inv_cancel_left₀ d0]; ring⟩
  · obtain ⟨d0, d1⟩ := ((w510753 γ).2.2.2 _ ((w283160 t).mp hP.mem.2.1 γ)).2.2.2.mp h
    exact ⟨0, (M.ring hC γ).zero_mem, _, (M.ring hC γ).mul_mem d1 m, by rw [mul_inv_cancel_left₀ d0]; ring⟩

end w439130.w893729.Loc
