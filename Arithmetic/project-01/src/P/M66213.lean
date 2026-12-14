import P.M42459
import P.M09232
set_option autoImplicit false

noncomputable section
namespace w249175.P.w754205
open w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix Module

def w482155 {I J : Type} (x : I → ℂ) (y : J → ℂ) : I × J → ℂ := fun p => x p.1 * y p.2

section
variable {I J : Type}

theorem w734947 (c d : ℂ) (x : I → ℂ) (y : J → ℂ) : w482155 (c • x) (d • y) = (c * d) • w482155 x y := by
  funext p
  simp only [w482155, Pi.smul_apply, smul_eq_mul]
  ring

theorem w922441 (c : ℂ) (x : I → ℂ) (y : J → ℂ) : w482155 (c • x) y = c • w482155 x y := by
  funext p
  simp only [w482155, Pi.smul_apply, smul_eq_mul]
  ring

theorem w347695 (c : ℂ) (x : I → ℂ) (y : J → ℂ) : w482155 x (c • y) = c • w482155 x y := by
  funext p
  simp only [w482155, Pi.smul_apply, smul_eq_mul]
  ring

theorem w039350 {x : I → ℂ} {y : J → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : w482155 x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem w391474 {x : I → Q} {y : J → Q} (hx : x ≠ 0) (hy : y ≠ 0) : w401430 x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem w527106 (e : Q →+* ℂ) (a : I → Q) (b : J → Q) : w482155 (e ∘ a) (e ∘ b) = e ∘ w401430 a b := by
  funext p
  simp only [w482155, w401430, Function.comp_apply, map_mul]

theorem w916498 [Fintype I] [Fintype J] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → I → ℂ} {f' : E → J → ℂ}
    (h : Differentiable ℂ f) (h' : Differentiable ℂ f') : Differentiable ℂ fun z => w482155 (f z) (f' z) :=
  differentiable_pi.2 fun p => (differentiable_pi.1 h p.1).mul (differentiable_pi.1 h' p.2)

end

theorem w351302 (χ χ' a b c d : ℂ) (h : a + b = c + d) :
    χ * Complex.exp a * (χ' * Complex.exp b) = χ * Complex.exp c * (χ' * Complex.exp d) := by
  have e : Complex.exp a * Complex.exp b = Complex.exp c * Complex.exp d := by
    rw [← Complex.exp_add, ← Complex.exp_add, h]
  linear_combination χ * χ' * e

variable {g : ℕ}

theorem w741467 (H : Matrix (Fin g) (Fin g) ℂ) (z w l : Fin g → ℂ) : v229546 H (z + w) l = v229546 H z l + v229546 H w l := by
  simp only [v229546, Matrix.mulVec_add, dotProduct_add]

theorem w596599 (H : Matrix (Fin g) (Fin g) ℂ) (z w l : Fin g → ℂ) : v229546 H (z - w) l = v229546 H z l - v229546 H w l := by
  simp only [v229546, Matrix.mulVec_sub, dotProduct_sub]

theorem w044520 (H : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : v229546 H (-z) l = -v229546 H z l := by
  simp only [v229546, Matrix.mulVec_neg, dotProduct_neg]

theorem w641080 (H : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : v229546 H z (-l) = -v229546 H z l := by
  simp only [v229546, star_neg, neg_dotProduct]

theorem w335257 {ι : Type} [Fintype ι] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → ι → ℂ}
    (h : w457959 (RingHom.id ℂ) Λ X) : Cone Set.univ fun p : (Fin g → ℂ) × (Fin g → ℂ) => w482155 (X p.1) (X p.2) := by
  have hd : Differentiable ℂ fun p : (Fin g → ℂ) × (Fin g → ℂ) => w482155 (X p.1) (X p.2) :=
    w916498 (h.diff.comp differentiable_fst) (h.diff.comp differentiable_snd)
  refine ⟨isOpen_univ, isPreconnected_univ, w242173.K.w605986 isOpen_univ hd.differentiableOn,
    fun p _ => w039350 (h.ne _) (h.ne _), ?_, ?_⟩
  · obtain ⟨C, hC, hc⟩ := h.w115587
    refine ⟨C ×ˢ C, hC.prod hC, Set.subset_univ _, fun p _ => ?_⟩
    obtain ⟨z, hz, h1⟩ := hc p.1
    obtain ⟨w, hw, h2⟩ := hc p.2
    obtain ⟨c, e1⟩ := (h.inj _ _).2 h1
    obtain ⟨d, e2⟩ := (h.inj _ _).2 h2
    refine ⟨(z, w), ⟨hz, hw⟩, c * d, ?_⟩
    show w482155 (X p.1) (X p.2) = (c * d) • w482155 (X z) (X w)
    rw [e1, e2, w734947]
  · intro p _ t c hc
    have key : ∀ i j, X p.1 i * fderiv ℂ X p.2 t.2 j + X p.2 j * fderiv ℂ X p.1 t.1 i = c * (X p.1 i * X p.2 j) := by
      intro i j
      have a1 : HasFDerivAt (fun q : (Fin g → ℂ) × (Fin g → ℂ) => X q.1 i)
          (((ContinuousLinearMap.proj i).comp (fderiv ℂ X p.1)).comp (ContinuousLinearMap.fst ℂ _ _)) p :=
        (hasFDerivAt_pi'.1 (h.diff p.1).hasFDerivAt i).comp p hasFDerivAt_fst
      have a2 : HasFDerivAt (fun q : (Fin g → ℂ) × (Fin g → ℂ) => X q.2 j)
          (((ContinuousLinearMap.proj j).comp (fderiv ℂ X p.2)).comp (ContinuousLinearMap.snd ℂ _ _)) p :=
        (hasFDerivAt_pi'.1 (h.diff p.2).hasFDerivAt j).comp p hasFDerivAt_snd
      have a3 := hasFDerivAt_pi'.1 (hd p).hasFDerivAt (i, j)
      have w560602 := a3.unique (a1.mul a2)
      have w531508 : fderiv ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) => w482155 (X p.1) (X p.2)) p t (i, j) =
          X p.1 i * fderiv ℂ X p.2 t.2 j + X p.2 j * fderiv ℂ X p.1 t.1 i := DFunLike.congr_fun w560602 t
      rw [← w531508, hc]
      rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne p.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne p.2)
    rw [Pi.zero_apply] at hi hj
    refine Prod.ext (h.w729444 p.1 t.1 (c - fderiv ℂ X p.2 t.2 j / X p.2 j) ?_)
      (h.w729444 p.2 t.2 (c - fderiv ℂ X p.1 t.1 i / X p.1 i) ?_)
    · funext i'
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hj ?_
      have e := div_mul_cancel₀ (fderiv ℂ X p.2 t.2 j) hj
      linear_combination key i' j + X p.1 i' * e
    · funext j'
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hi ?_
      have e := div_mul_cancel₀ (fderiv ℂ X p.1 t.1 i) hi
      linear_combination key i j' + X p.2 j' * e

variable {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ}

theorem w167194 (h : w292459 Λ H ϑ) {l : Fin g → ℂ} (hl : l ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    w482155 (ϑ (z + l + w)) (ϑ (z + l - w)) = c • w482155 (ϑ (z + w)) (ϑ (z - w)) ∧ w482155 (ϑ (z + l)) (ϑ (z + l)) = c • w482155 (ϑ z) (ϑ z) := by
  obtain ⟨χ, -, e⟩ := h.w443008 l hl
  refine ⟨_, ?_, by rw [e, w734947]⟩
  rw [add_right_comm z l w, add_sub_right_comm z l w, e, e, w734947]
  congr 1
  refine w351302 _ _ _ _ _ _ ?_
  rw [w741467, w596599]
  ring

theorem w911126 (h : w292459 Λ H ϑ) {l : Fin g → ℂ} (hl : l ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    w482155 (ϑ (z + (w + l))) (ϑ (z - (w + l))) = c • w482155 (ϑ (z + w)) (ϑ (z - w)) ∧
      w482155 (ϑ (w + l)) (ϑ (-(w + l))) = c • w482155 (ϑ w) (ϑ (-w)) := by
  obtain ⟨χ, -, e⟩ := h.w443008 l hl
  obtain ⟨χ', -, e'⟩ := h.w443008 (-l) (neg_mem hl)
  refine ⟨_, ?_, by rw [neg_add, e, e', w734947]⟩
  rw [← add_assoc, show z - (w + l) = z - w + -l by abel, e, e', w734947]
  congr 1
  refine w351302 _ _ _ _ _ _ ?_
  simp only [w741467, w596599, w044520, w641080]
  ring

theorem w468830 (h : w292459 Λ H ϑ) {l m : Fin g → ℂ} (hl : l ∈ Λ) (hm : m ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    w482155 (ϑ (z + l + (w + m))) (ϑ (z + l - (w + m))) = c • w482155 (ϑ (z + w)) (ϑ (z - w)) ∧
      w482155 (w482155 (ϑ (z + l)) (ϑ (z + l))) (w482155 (ϑ (w + m)) (ϑ (-(w + m)))) = c • w482155 (w482155 (ϑ z) (ϑ z)) (w482155 (ϑ w) (ϑ (-w))) := by
  obtain ⟨c, h1, h2⟩ := w167194 h hl z (w + m)
  obtain ⟨d, h3, h4⟩ := w911126 h hm z w
  exact ⟨c * d, by rw [h1, h3, smul_smul], by rw [h2, h4, w734947]⟩

end w249175.P.w754205

open w249175.P.w754205 in
theorem w249175.P.w530000 (hk : w249175.w678707) (w914363 : w249175.w665054) (cmp : w249175.w720146) : w249175.w020474 := by
  intro g G _ e Λ u hb I _ H y hs
  obtain ⟨ϑ, hT, w713276, w573381⟩ := hs.ex
  obtain ⟨n, Λ', X, hle, hX⟩ := hb.w314679
  obtain ⟨r, hr⟩ := w239205.T.w280295 hb.w502884
  obtain ⟨B, hB⟩ := cmp ((Fin g → ℂ) × (Fin g → ℂ)) (I × I) ((I × I) × (I × I)) (Fin n × Fin n) e
    (fun p => w482155 (ϑ (p.1 + p.2)) (ϑ (p.1 - p.2))) (fun p => w482155 (w482155 (ϑ p.1) (ϑ p.1)) (w482155 (ϑ p.2) (ϑ (-p.2))))
    (fun p => w482155 (X p.1) (X p.2)) (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r)
    (w916498 (hT.diff.comp (differentiable_fst.add differentiable_snd))
      (hT.diff.comp (differentiable_fst.sub differentiable_snd)))
    (w916498 (w916498 (hT.diff.comp differentiable_fst) (hT.diff.comp differentiable_fst))
      (w916498 (hT.diff.comp differentiable_snd) (hT.diff.comp differentiable_snd.neg)))
    (fun p => ⟨w039350 (w713276 _) (w713276 _), w039350 (w039350 (w713276 _) (w713276 _)) (w039350 (w713276 _) (w713276 _))⟩) (w335257 hX)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (by
      rintro ⟨z, w⟩
      obtain ⟨l, hl, h1⟩ := hr z
      obtain ⟨m, hm, h2⟩ := hr w
      obtain ⟨c, h3, h4⟩ := w468830 hT (neg_mem hl) (neg_mem hm) (z + l) (w + m)
      rw [add_neg_cancel_right, add_neg_cancel_right] at h3 h4
      obtain ⟨c1, e1⟩ := (hX.inj z (z + l)).2 (by rw [sub_add_cancel_left]; exact neg_mem (hle hl))
      obtain ⟨c2, e2⟩ := (hX.inj w (w + m)).2 (by rw [sub_add_cancel_left]; exact neg_mem (hle hm))
      refine ⟨(z + l, w + m), ⟨h1, h2⟩, c, c1 * c2, h3, h4, ?_⟩
      show w482155 (X z) (X w) = (c1 * c2) • w482155 (X (z + l)) (X (w + m))
      rw [← w734947, ← e1, ← e2])
  have hy : ∀ a, y a ≠ 0 := by
    intro a h0
    obtain ⟨z, hz⟩ := hb.w069986 a
    obtain ⟨c, hc⟩ := w573381 z a hz
    refine w713276 z ?_
    rw [hc, h0]
    funext i
    simp
  have main : ∀ a b, |(w249175.ht ∘ y) (a + b) + (w249175.ht ∘ y) (a - b) - 2 * (w249175.ht ∘ y) a - (w249175.ht ∘ y) b -
      (w249175.ht ∘ y) (-b)| ≤ B := by
    intro a b
    obtain ⟨z, hz⟩ := hb.w069986 a
    obtain ⟨w, hw⟩ := hb.w069986 b
    obtain ⟨c1, e1⟩ := w573381 (z + w) (a + b) (add_mem hz hw)
    obtain ⟨c2, e2⟩ := w573381 (z - w) (a - b) (sub_mem hz hw)
    obtain ⟨w915672, w694113⟩ := w573381 z a hz
    obtain ⟨w905775, w033666⟩ := w573381 w b hw
    obtain ⟨w383179, w574061⟩ := w573381 (-w) (-b) (neg_mem hw)
    have h1 := hB (z, w) (w249175.w401430 (y (a + b)) (y (a - b))) (w249175.w401430 (w249175.w401430 (y a) (y a)) (w249175.w401430 (y b) (y (-b))))
      (c1 * c2) (w915672 * w915672 * (w905775 * w383179)) (by
        show w482155 (ϑ (z + w)) (ϑ (z - w)) = _
        rw [e1, e2, w734947, w527106]) (by
        show w482155 (w482155 (ϑ z) (ϑ z)) (w482155 (ϑ w) (ϑ (-w))) = _
        rw [w694113, w033666, w574061, w734947, w734947, w734947, w527106, w527106, w527106])
    rw [(hk I I _ _).2.2.2.1 (hy _) (hy _),
      (hk (I × I) (I × I) _ _).2.2.2.1 (w391474 (hy _) (hy _)) (w391474 (hy _) (hy _)),
      (hk I I (y a) (y a)).2.2.2.1 (hy _) (hy _), (hk I I (y b) (y (-b))).2.2.2.1 (hy _) (hy _)] at h1
    simp only [Function.comp_apply]
    convert h1 using 2
    ring
  obtain ⟨h1, h2⟩ := w914363 G (w249175.ht ∘ y) B (fun a => (hk I I (y a) (y a)).1) main
  exact ⟨h1, 4 * B, h2⟩
