import P.M13863
import P.M88908
import P.M50171
import P.M95535
import P.M78082
import P.M72616

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v645675
variable [w439130.w181769.v080436]
open w903466
variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.w439130.w181769.w603088 {s : Sc} {𝒮 : w439130.w181769.w889322 A n C₀ s} {x} {z ε ε' D D' : ℝ}
    (h : w439130.w181769.w978549 d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : w439130.w181769.w978549 d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w439130.w181769.v412612
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471,
        ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) x (y : A.M.F) (L : w131897 → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (w851296 (𝒮 p).W)) → s.w637976 n C₀ ≤ z → v322820 s.J z L →
        IsRat d y ((w439130.w181769.v594492 s) + 1) D →
    w439130.w181769.w076961 𝒮 ς e y x L → ς ≤ ε → e + s.w109547 1 ≤ ε → w439130.w181769.w978549 d 𝒮 x z ε D := by
  filter_upwards [w439130.w181769.w802824 (A := A) (n := n) h₀ 1
      (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w904956 n (C₀ := C₀) (by omega)]
    with s w305471 w104601 𝒮 x y L z ς e ε D hx hz hL hy hl w772462 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (w305471 𝒮 ς e _ x _ L' hx (w104601 z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.v807956 g)).mono w772462 he⟩
theorem _root_.w439130.w181769.w949448 (C₁ : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] [w439130.w181769.w488775 (C : ℝ)]
        (w297025 : 30 * C₁ + 79 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in
            w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : w131897 → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.w637976 n C₀ ≤ z →
        v322820 s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 →
        (w953472 ς fun p => dist (A.w420401 p.1 w) ((𝒮 p).v133105 (u p)) ≤ e) →
    (∀ p E, w648824 s E L → dist (w831599 L (u p)) ((𝒮 p).T.w950745 j α E) ≤ s.w109547 1) →
    ς + s.w109547 1 ≤ ε → e + 4 * s.w109547 1 ≤ ε → ε ≤ 1 / 2 →
    w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.w950745 j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', w382823, w424751⟩ := w439130.w181769.w625418 (n := n) hA h₀ (C₁ + 1)
      (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [w424751,
    w439130.w181769.w769984 (n := n) hA h₀ 1 (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.v412612 (n := n) hA h₀,
    w439130.w181769.w904956 n (C₀ := C₀) (by omega),
    w439130.w181769.w705811,
    w439130.w181769.w889128,
    w439130.w181769.w739528 n 0 1 (w439130.w181769.w293353 (n : ℝ)),
    w439130.w181769.w194841 1 (w439130.w181769.w056155 (by norm_num))]
    with s w424751 w409173 w592256 w104601 ⟨_, w485201, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL w775088 hD
        w305471 hu w772462 he hε
  clear w297025 w382823
  have w109547 : s.w109547 (C₁ + 1) ≤ s.w109547 1 := anti (by omega)
  have hw₀ : 0 ≤ v489123 (w439130.w181769.v066965 s) := by linarith [hw.w622578, hw.pos]
  obtain ⟨w', w584661, -, w418967⟩ := w424751 𝒮 L w _ D u hL.v807956 w775088 (pow_le_pow_right₀ hl (by omega)) hD
  have lift : w439130.w181769.w076961 𝒮 (ς + s.w109547 1) (e + 2 * s.w109547 1) w' (fun p => (𝒮 p).T.w950745 j α) L :=
    (w305471.v873474 w418967).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).w739804] at h₃
      linarith [dist_triangle (A.w420401 p.1 w') ((𝒮 p).v133105 (w831599 L (u p)))
          ((𝒮 p).v133105 ((𝒮 p).T.w950745 j α E))]
  have unit : √(n * v489123 (w439130.w181769.v066965 s)) ≤ 1 := by
    have h₁ : (w439130.w181769.w485201 s) 1 ≤ 1 := by simpa [w439130.w181769.w485201] using w485201 (Nat.zero_le 1)
    have h₂ : n * v489123 (w439130.w181769.v066965 s) ≤ n * (w439130.w181769.w485201 s) 2 := by gcongr; exact hw.w433810
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := w409173 𝒮 _ _ _ _ w' _ L
      (fun p E hE => ⟨((𝒮 p).T.w793428 j hj α hα E hE).1,
    (w070728 _ hj hα hw₀ hE).trans unit,
        ((w678998 _ hj hα).w252960 E hE).v463997⟩) (w104601 z L hz hL) (by linarith)
    (by linarith [pos 1]) w584661 lift
  exact w592256 𝒮 _ y L z _ _ ε _ (fun p => ⟨(w678998 _ hj hα).eqv, w294548 _ hj hα⟩) hz hL hy hlift w772462
      (by linarith)
end w357961.w080701.v645675
