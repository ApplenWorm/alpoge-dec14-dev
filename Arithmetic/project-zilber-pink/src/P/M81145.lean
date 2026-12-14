module
public import P.M33943
public import P.M91076
public import P.M10878
public import P.M37865
public import P.M26377
public import P.M67300
public import P.M04298
public import P.M43210
public import P.M44331
public import P.M37162
public import P.M03636
public import P.M30296
public import P.M52070

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w871671
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone
open w883580.Cone.w587673 w883580.Cone.w307353

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : w131897 → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : w131897 → ZMod (p ^ n)}

theorem w726731 {M : w322504.{0} (w702044 p)} {N' : Finset (OnePoint (w702044 p))} {z z' : OnePoint (w702044 p) → M.F}
    {h h' η : w250134 p M} (H : w628217.w421156 N' z h) (H' : w628217.w421156 N' z' h') (hη : η.w106031)
    (hD : w225675 η ^ 2 ≤ w628217.w943908 N' z' η) :
    dist η h ≤ √(w225675 h' ^ 2 - w225675 η ^ 2) + ∑ v ∈ N', dist (z v) (z' v) := by
  have hs := H'.w822533 hη
  have h1 : dist η h' ≤ √(w225675 h' ^ 2 - w225675 η ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 := H.v591684 H'
  calc dist η h ≤ dist η h' + dist h' h := dist_triangle _ _ _
    _ ≤ _ := by rw [dist_comm h' h]; linarith

theorem w013512 {M : w322504.{0} (w702044 p)} {N' : Finset (OnePoint (w702044 p))} {z z' : OnePoint (w702044 p) → M.F}
    {h h' η : w250134 p M} (H : w628217.w421156 N' z h) (H' : w628217.w421156 N' z' h') (hη : η.w106031) :
    h.v201174 ≤ η.v201174 + w225675 η * w225675 h' - w225675 h ^ 2 + (∑ v ∈ N', dist (z v) (z' v)) * w225675 h +
      (∑ v ∈ N', w225675 (z' v)) * dist η h := by
  have heq := H.eq
  have hle := H'.le η hη
  unfold w628217.w943908 at heq hle
  have hip : w530770 η h' ≤ w225675 η * w225675 h' := (le_abs_self _).trans (w248048 _ _)
  have hc1 : ∀ v ∈ N', w628217.v748064 v (z v) h ≤
      w628217.v748064 v (z' v) η + dist (z v) (z' v) * w225675 h + w225675 (z' v) * dist η h := by
    intro v _
    have a1 := w628217.w887848 h v (z v) (z' v)
    have a2 := w628217.w168996 h η v (z' v)
    rw [dist_comm h η] at a2
    linarith
  have hsum := Finset.sum_le_sum hc1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
  linarith

theorem w833369 {M : w322504.{0} (w702044 p)} {N' : Finset (OnePoint (w702044 p))} {z' : OnePoint (w702044 p) → M.F}
    {h h' η : w250134 p M} (H' : w628217.w421156 N' z' h') (hη : η.w106031) (s : OnePoint (w702044 p))
    (x : M.F) {A : ℝ} (hA : w225675 η ^ 2 + A ≤ w628217.w943908 N' z' η + w628217.v748064 s x η) :
    A - w225675 η * (w225675 h' - w225675 η) - w225675 x * dist η h ≤ w628217.v748064 s x h := by
  have hle := H'.le η hη
  have hip : w530770 η h' ≤ w225675 η * w225675 h' := (le_abs_self _).trans (w248048 _ _)
  have a2 := w628217.w168996 η h s x
  have e : w225675 η * (w225675 h' - w225675 η) = w225675 η * w225675 h' - w225675 η ^ 2 := by ring
  linarith

theorem w392843 {a₁ a₂ : ℕ → ℝ → ℝ≥0} (_h₁ : w849085 n a₁) (_h₂ : w849085 n a₂) {δ : ℝ}
    (w840034 : 0 ≤ δ) (h : ∀ m, ∀ μ ∈ v383305 p, |(a₁ m μ : ℝ) - a₂ m μ| ≤ δ) :
    w521941 p n a₁ a₂ ≤ n * δ ^ 2 * (w099946 p).real Set.univ := by
  have := w357961.w560388.w478601.w059650 (p := p)
  unfold w521941
  have w220495 : ∀ i ∈ Finset.range n,
      w629832 p (w883580.v036057 p (a₁ i)) (w883580.v036057 p (a₂ i)) ≤ δ ^ 2 * (w099946 p).real Set.univ := by
    intro i _
    unfold w629832
    have hle : ∀ μ, ((w883580.v036057 p (a₁ i) μ : ℝ) - w883580.v036057 p (a₂ i) μ) ^ 2 ≤ δ ^ 2 := by
      intro μ
      by_cases hμ : μ ∈ v383305 p
      · simp only [w883580.v036057, Set.indicator_of_mem hμ]
        calc ((a₁ i μ : ℝ) - a₂ i μ) ^ 2 = |(a₁ i μ : ℝ) - a₂ i μ| ^ 2 := (sq_abs _).symm
          _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h i μ hμ) 2
      · simp only [w883580.v036057, Set.indicator_of_notMem hμ]
        simp only [NNReal.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    calc ∫ μ, ((w883580.v036057 p (a₁ i) μ : ℝ) - w883580.v036057 p (a₂ i) μ) ^ 2 ∂w099946 p ≤ ∫ _μ, δ ^ 2 ∂w099946 p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) (integrable_const _)
            (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (w099946 p).real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  calc _ ≤ ∑ _i ∈ Finset.range n, δ ^ 2 * (w099946 p).real Set.univ := Finset.sum_le_sum w220495
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem w496295 {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, w849085 n (a w))
    (hc : ∀ w, w849085 n (c w)) (ha' : ∀ w, w849085 n (a' w)) (hc' : ∀ w, w849085 n (c' w))
    (hE : w369767 (v908891 E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (w005232 : ∀ w m, ∀ μ ∈ v383305 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) (y : W.M.F) :
    ∑ w ∈ N, dist (w372404 S n (a w) (c w) E₁ E₂ w ⊞₂ y) (w372404 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      N.card * (√(2 * n * (w099946 p).real Set.univ) * δ) := by
  have w313712 : ∀ w ∈ N, dist (w372404 S n (a w) (c w) E₁ E₂ w ⊞₂ y) (w372404 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      √(2 * n * (w099946 p).real Set.univ) * δ := by
    intro w _
    refine (w903466.w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    rw [show √(2 * n * (w099946 p).real Set.univ) * δ = √(2 * n * (w099946 p).real Set.univ * δ ^ 2) by
      rw [Real.sqrt_mul' _ (sq_nonneg δ), Real.sqrt_sq hδ]]
    apply Real.le_sqrt_of_sq_le
    rw [w514141 S (ha w) (hc w) (ha' w) (hc' w) hE w]
    have h1 := w392843 (ha w) (ha' w) hδ (fun m μ hμ => (w005232 w m μ hμ).1)
    have h2 := w392843 (hc w) (hc' w) hδ (fun m μ hμ => (w005232 w m μ hμ).2)
    linarith
  calc _ ≤ ∑ _w ∈ N, √(2 * n * (w099946 p).real Set.univ) * δ := Finset.sum_le_sum w313712
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem w228736 {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (hac : ∀ w m, ∀ μ ∈ v383305 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (w910096 : ∀ w m, ∀ μ ∈ v383305 p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) {δ : ℝ}
    (w005232 : ∀ w m, ∀ μ ∈ v383305 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (m : ℕ) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    |(w418272 N a c m μ : ℝ) - w418272 N a' c' m μ| ≤ 2 * N.card * δ ∧
      |(w994188 N a c m μ : ℝ) - w994188 N a' c' m μ| ≤ 2 * N.card * δ := by
  set S := ∑ v ∈ N, (a v m μ + c v m μ) with w677583
  set S' := ∑ v ∈ N, (a' v m μ + c' v m μ) with w177208
  have hS : |(S : ℝ) - S'| ≤ N.card * (2 * δ) := by
    rw [w677583, w177208]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v ∈ N, |((a v m μ : ℝ) + c v m μ) - (a' v m μ + c' v m μ)| ≤ ∑ _v ∈ N, 2 * δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h1 := (w005232 v m μ hμ).1
          have h2 := (w005232 v m μ hμ).2
          calc _ = |((a v m μ : ℝ) - a' v m μ) + ((c v m μ : ℝ) - c' v m μ)| := by ring_nf
            _ ≤ _ := (abs_add_le _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hg : |(w441589 N (a - c) m μ : ℝ) - w441589 N (a' - c') m μ| ≤ N.card * (2 * δ) := by
    refine (w283802 (a - c) (a' - c') m μ).trans ?_
    calc ∑ v ∈ N, |(((a - c) v m μ : ℝ≥0) : ℝ) - ((a' - c') v m μ : ℝ≥0)| ≤ ∑ _v ∈ N, 2 * δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          simp only [Pi.sub_apply]
          rw [NNReal.coe_sub (hac v m μ hμ).1, NNReal.coe_sub (w910096 v m μ hμ).1]
          have h1 := (w005232 v m μ hμ).1
          have h2 := (w005232 v m μ hμ).2
          calc _ = |((a v m μ : ℝ) - a' v m μ) - ((c v m μ : ℝ) - c' v m μ)| := by ring_nf
            _ ≤ _ := (abs_sub _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  simp only [w418272, w994188, w883580.v036057, Set.indicator_of_mem hμ]
  rw [← w677583, ← w177208]
  set g := w441589 N (a - c) m μ
  set g' := w441589 N (a' - c') m μ
  constructor
  · rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_add, NNReal.coe_add]
    rw [show ((S : ℝ) + g) / ((2 : ℝ≥0) : ℝ) - ((S' : ℝ) + g') / ((2 : ℝ≥0) : ℝ) =
      (((S : ℝ) - S') + ((g : ℝ) - g')) / 2 by push_cast; ring]
    rw [abs_div, abs_two]
    have := abs_add_le ((S : ℝ) - S') ((g : ℝ) - g')
    linarith
  · rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub_def, NNReal.coe_sub_def]
    rw [show max ((S : ℝ) - g) 0 / ((2 : ℝ≥0) : ℝ) - max ((S' : ℝ) - g') 0 / ((2 : ℝ≥0) : ℝ) =
      (max ((S : ℝ) - g) 0 - max ((S' : ℝ) - g') 0) / 2 by push_cast; ring]
    rw [abs_div, abs_two]
    have h1 := abs_max_sub_max_le_abs ((S : ℝ) - g) ((S' : ℝ) - g') 0
    have h2 : |((S : ℝ) - g) - ((S' : ℝ) - g')| ≤ |(S : ℝ) - S'| + |(g : ℝ) - g'| := by
      rw [show ((S : ℝ) - g) - ((S' : ℝ) - g') = ((S : ℝ) - S') - ((g : ℝ) - g') by ring]
      exact abs_sub _ _
    linarith

theorem w013207 (hW : w356041) {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ w, w849085 n (a w)) (hc : ∀ w, w849085 n (c w))
    (hac : ∀ w m, ∀ μ ∈ v383305 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (ha' : ∀ w, w849085 n (a' w)) (hc' : ∀ w, w849085 n (c' w))
    (w910096 : ∀ w m, ∀ μ ∈ v383305 p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ)
    (hE : w369767 (v908891 E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (w005232 : ∀ w m, ∀ μ ∈ v383305 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (s : OnePoint (ZMod p)) :
    dist (w372404 S n (w418272 N a c) (w994188 N a c) E₁ E₂ s) (w372404 S n (w418272 N a' c') (w994188 N a' c') E₁ E₂ s) ≤
      √(2 * n * (w099946 p).real Set.univ) * (2 * N.card * δ) := by
  have hA := w897255 (N := N) hW ha hc hac
  have hC := w156049 (N := N) hW ha hc hac
  have hA' := w897255 (N := N) hW ha' hc' w910096
  have hC' := w156049 (N := N) hW ha' hc' w910096
  rw [show √(2 * n * (w099946 p).real Set.univ) * (2 * N.card * δ) =
      √(2 * n * (w099946 p).real Set.univ * (2 * N.card * δ) ^ 2) by
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  apply Real.le_sqrt_of_sq_le
  rw [w514141 S hA hC hA' hC' hE s]
  have h1 := w392843 hA hA' (by positivity) (fun m μ hμ => (w228736 hac w910096 w005232 m hμ).1)
  have h2 := w392843 hC hC' (by positivity) (fun m μ hμ => (w228736 hac w910096 w005232 m hμ).2)
  nlinarith

end w883580.w871671
