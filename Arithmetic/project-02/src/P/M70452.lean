import P.M40050

noncomputable section

namespace w439130.w902588.v581810

open scoped Classical

namespace w538667

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem w021514 (hR : w714992) (X : Frame k F) (P : w877358 k F) : X.v163401 P 0 = 0 := by
  have h := (hR k F X P 0 0 0).1
  simpa using h

theorem w705470 (hP : w478370) {a : Derivation ℤ F F} {D : Finset (w877358 k F)} {N : ℕ}
    (h : w071360 a D (fun P => P.v901826) N) (y : w877358 k F) :
    w071360 a (insert y D) (fun P => P.v901826) (N + 1) := by
  refine ⟨fun P w572634 => ⟨P.w768506 hP, ?_⟩, fun P w572634 => h.2 P fun hm => w572634 (Finset.mem_insert_of_mem hm)⟩
  by_cases hD : P ∈ D
  · exact P.w826404 (by push_cast; omega) (h.1 P hD).2
  · exact P.w826404 (by push_cast; omega) (h.2 P hD)

end w538667

theorem w645219 : w201799 := by
  intro hL w475310 w617083 w230038 w105017 k F _ _ _ _ X d a y c hlift w099518
  obtain ⟨⟨D, N, w944171⟩, -⟩ := w230038 k F X d a hlift
  have w647901 := hL.w477299
  have hM := hL.w633397
  have hA := hL.w252861
  have hDz : ∀ P : w877358 k F, X.D P.v901826 ≠ 0 ∧ X.K P = -(P.v121985 (X.D P.v901826)) := fun P =>
    X.w992032 hL.w041664 hL.w348956 hL.w302471 hL.w381394 P (P.w768506 w647901)
  have w572634 := w538667.w705470 w647901 w944171 y
  let u : w877358 k F → F := fun P => if P = y then algebraMap k F c * P.v901826⁻¹ else 0
  let h : w877358 k F → F := fun P => (u P - a P.v901826) / X.D P.v901826
  have w637352 := (hL.w055158 k F X (-X.K) (insert y D) h).2 ?_
  swap
  · intro q hq
    have w423175 : q ∈ X.R 2 0 := by
      have he : (1 : ℤ) • X.K + -(-X.K) = (2 : ℤ) • X.K + 0 := by
        rw [neg_neg, one_smul, two_smul, add_zero]
      unfold Frame.R at hq ⊢
      rwa [he] at hq
    have hsplit : ∀ P, X.v163401 P (h P * q) =
        X.v163401 P (u P * q / X.D P.v901826) - X.v163401 P (q * a P.v901826 / X.D P.v901826) := by
      intro P
      have e : h P * q = u P * q / X.D P.v901826 + algebraMap k F (-1) * (q * a P.v901826 / X.D P.v901826) := by
        simp only [h, map_neg, map_one]
        ring
      rw [e, (hL.w848692 k F X P _ _ 0).1, (hL.w848692 k F X P _ 0 (-1)).2]
      ring
    rw [Finset.sum_congr rfl (fun P _ => hsplit P), Finset.sum_sub_distrib]
    have h1 : ∑ P ∈ insert y D, X.v163401 P (u P * q / X.D P.v901826) = c * v325187 X 2 y.v901826 y 0 q := by
      rw [Finset.sum_eq_single_of_mem y (Finset.mem_insert_self y D)]
      · simp only [u, ↓reduceIte]
        rw [show algebraMap k F c * y.v901826⁻¹ * q / X.D y.v901826 =
            algebraMap k F c * (y.v901826⁻¹ * q / X.D y.v901826) by ring,
          (hL.w848692 k F X y _ 0 c).2]
        congr 1
        unfold Frame.v163401 v325187
        rw [show y.v901826⁻¹ * q / X.D y.v901826 / X.D y.v901826 =
            y.v901826 ^ (-1 : ℤ) * (q / X.D y.v901826 ^ (2 : ℤ)) by rw [zpow_neg_one, zpow_two]; ring,
          (w475310 k F X y y.v901826 (y.w768506 w647901)).2.2.1]
        norm_num
      · intro P _ w595624
        simp only [u, w595624, ↓reduceIte, zero_mul, zero_div]
        exact w538667.w021514 hL.w848692 X P
    have h2 : ∑ P ∈ insert y D, X.v163401 P (q * a P.v901826 / X.D P.v901826) = w076561 X a q := by
      rw [w105017 k F X d a (insert y D) (fun P => P.v901826) (N + 1) hlift w572634 q w423175]
      refine Finset.sum_congr rfl fun P _ => ?_
      unfold Frame.v163401
      congr 1
      ring
    rw [h1, h2, w099518 q w423175, sub_self]
  obtain ⟨f, w296595, hfN⟩ := w637352
  have w264725 : ∀ P : w877358 k F, P.v494659 0 (a P.v901826 + f * X.D P.v901826 - u P) := by
    intro P
    obtain ⟨hD0, hK⟩ := hDz P
    have hfh : P.v494659 (X.K P) (f - h P) := by
      by_cases hP : P ∈ insert y D
      · simpa [Finsupp.neg_apply] using w296595 P hP
      · have hf := hfN P hP
        simp only [Finsupp.neg_apply, neg_neg] at hf
        have w595624 : P ≠ y := fun e => hP (e ▸ Finset.mem_insert_self y D)
        have ha : P.v494659 0 (a P.v901826) := w944171.2 P fun e => hP (Finset.mem_insert_of_mem e)
        have hi : P.v494659 (X.K P) (X.D P.v901826)⁻¹ := Or.inr (by rw [P.w926864 hM hD0, hK])
        have hh : P.v494659 (X.K P) (h P) := by
          have e : h P = -a P.v901826 * (X.D P.v901826)⁻¹ := by
            simp only [h, u, w595624, ↓reduceIte]
            ring
          rw [e]
          simpa using P.w058150 hM (P.w621548 hM ha) hi
        exact P.w305260 hM hA hf hh
    have e : a P.v901826 + f * X.D P.v901826 - u P = (f - h P) * X.D P.v901826 := by
      simp only [h]
      rw [sub_mul, div_mul_cancel₀ _ hD0]
      ring
    rw [e]
    have hm := P.w058150 hM hfh (show P.v494659 (P.v121985 (X.D P.v901826)) (X.D P.v901826) from Or.inr le_rfl)
    rw [hK] at hm
    simpa using hm
  have w573381 := ((w617083 k F X).2.1 f)
  refine ⟨a + v048733 X f, fun c' => ?_, ?_, fun P w595624 => ?_⟩
  · rw [Derivation.add_apply, hlift c', w573381.1 c']
    simp
  · have e : (a + v048733 X f) y.v901826 - c • y.v901826⁻¹ = a y.v901826 + f * X.D y.v901826 - u y := by
      rw [Derivation.add_apply, w573381.2, Algebra.smul_def]
      simp [u]
    rw [e]
    exact w264725 y
  · have e : (a + v048733 X f) P.v901826 = a P.v901826 + f * X.D P.v901826 - u P := by
      rw [Derivation.add_apply, w573381.2]
      simp [u, w595624]
    rw [e]
    exact w264725 P

end w439130.w902588.v581810
