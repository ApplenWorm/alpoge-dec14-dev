import P.M18618
import P.M84837
import P.M77512

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

private theorem w229972 {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : w446596 φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have w573381 : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [w573381]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem w777301 {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : w673423 φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [v489398, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα

private theorem w092809 {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (v608917 p)) (N : Matrix 𝒜 𝒜' (v608917 p)) (h : w012146 (M * N)) : w012146 M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold w012146 at h ⊢
  rw [key] at h
  exact h.of_comp _

private theorem v574524 {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have w428092 := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at w428092
  rw [← w428092, h]
  simp

private def w255355 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom

private theorem w331218 (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (w255355 q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, v574524 h, Matrix.one_mulVec]

private theorem w516329 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    w255355 q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [w255355, Matrix.mulVec, dotProduct]

private theorem w081254 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : w255355 q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [w255355, Matrix.mulVec, dotProduct]

private theorem w600259 {A : v166225} (P : A.w682678) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.v129527} {w' : σ → 𝒜' → A.v129527} (h : w673423 φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → v608917 P.1) := by
  ext α l'
  simp [Matrix.mul_apply, w777301 h hL α l', map_sum]

theorem w197708 : w280427 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w847536, -, -, -, -, -, -, w479898, w975856, w725063, -, -, w346569,
    w607907, -, w546358, -, -, -, -⟩ := w439130.E.w730737
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have w418967 : ∀ (g : w354531) (x : A.M.F), A.w420401 P (g • x) = g • A.w420401 P x :=
    fun g x => v166225.w925127 P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (w546358 _ Z E p' p hE hp')
    have h2 : dist (A.w420401 P y') (A.w420401 P y) ≤ dist y' y := by
      simpa using (v166225.w586893 P).dist_le_mul y' y
    linarith [dist_triangle (A.w420401 P y') (A.w420401 P y) (S.v749107 w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.w420401 P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.w420401 P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [v166225.w817772, hc.w515110.smul _ _ _ _ hE.1 hF, w903466.v039638]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.w420401 P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.w420401 P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.w420401 P (y ⊞₂ y')) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.w515110.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := w933315 (A.w420401 P y) (A.w420401 P y') u v
    linarith [dist_triangle (A.w420401 P (y ⊞₂ y')) (A.w420401 P y ⊞₂ A.w420401 P y') (u ⊞₂ v)]
  · intro 𝒜' _ _ Z' φ w' g p' w512847 hoff w275348
    obtain ⟨L, R, w646408, hL⟩ := w229972 w275348.1
    have hW := w600259 P w275348 hL
    have hF' : w999350 P w' := by
      refine w092809 _ (R.map (Int.cast : ℤ → v608917 P.1)) ?_
      rw [hW, Matrix.mul_assoc, v574524 w646408, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' w745764 => ?_⟩
    have hq : ∀ ω, w255355 _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (v987712 φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [w516329]
      ext β
      simp [v987712, hL]
    have h1 := w725063 _ Z' E' (p - p') (v987712 φ Z') (w255355 _ L) w745764 (w331218 _ w646408) hq
    have h2 := w479898 _ _ _ _ _ _ h1 (w607907 _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := w975856 _ _ _ _ h2 (fun α => (w512847 α).w205776 g) g⁻¹
    have w518767 : w060389 g⁻¹ (w060389 g Z) = Z := by
      rw [← w847536, inv_mul_cancel]
      rfl
    rw [w518767] at h3
    have h4 : dist (A.w420401 P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => w255355 _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact w081254 _ L _ α
    have w266882 : (fun α => w080701.w205776 g (w080701.w205776 g⁻¹
        (fun ω => w255355 ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => w255355 _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => w255355 ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : w080701.w369767 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [w081254] using h1.1
    change dist (A.w420401 P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.w515110.pull E' L _ a w745764.1 hU hF, ← hΦ, ← w266882, ← hc.w515110.w163620 _ _ a g h3.1 hF,
      w418967, _root_.dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' w512847 ⟨E₀, w636585⟩ hoff w275348 hs
    obtain ⟨L, R, w646408, hL⟩ := w229972 w275348.1
    have hW := w600259 P w275348 hL
    have hF' : w999350 P w' := w092809 _ (L.map (Int.cast : ℤ → v608917 P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' w745764 => ?_⟩
    have hq : ∀ ω, w255355 _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (v987712 φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [w516329]
      ext β
      simp [v987712, hL]
    have h1 := w725063 _ Z E₀ p (v987712 φ Z) (w255355 _ L) w636585 (w331218 _ w646408) hq
    have h2 := w975856 _ _ _ _ h1 (fun β => (w080701.Loc.v361912 w512847).comp fun v => φ v β) g
    have h3 := w479898 _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => w255355 _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact w081254 _ L _ α
    have hU : w080701.w369767 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [w081254] using h1.1
    have w623877 : dist (A.w420401 P (g • y))
        (S.ξ P.1 (fun α => w080701.w205776 g fun ω => w255355 _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.w515110.w163620 _ _ a g h1.1 hF', hΦ, hc.w515110.pull E₀ L _ a w636585.1 hU hF', ← hW, w418967,
        _root_.dist_smul]
      exact hR E₀ w636585
    have w245098 := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 w745764.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg w745764.2
    have w463900 : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.w794754 := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(w080701.H fun ω =>
        w080701.w205776 g (fun ω => w255355 _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.w794754)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := w346569 _ Z' _ E' (p + p') p'' h3 w745764 hs α
      have w911673 := mul_le_mul_of_nonneg_left w463900 (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have w522194 := w245098.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.w420401 P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add w623877 w522194
      _ = _ := by
        rw [v501792.w176568]
        ring

end w439130.w906888.w682013
