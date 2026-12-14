module
public import P.M71341
public import P.M92514
public import P.M80661
public import P.M95758
public import P.M50030
public import P.M14974

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field


namespace w037954

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w210264 {R : Type} [CommRing R] {M : v747052 R} {𝒰 𝒱 : Set (M.Sub Unit)} (h𝒰 : 𝒰 ⊆ 𝒱) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : v747052.v968609 𝒰 ι S) : v747052.v968609 𝒱 ι S := by
  induction hS with
  | gen hU => exact .gen (h𝒰 hU)
  | bot ι => exact .bot ι
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | map t _ ih => exact .map t ih
  | comap t _ ih => exact .comap t ih

theorem w203189 (h : Ext L) {y : h.W.M.F} (hy : h.w152852 y) : ∃ I : Finset v642603, w964890 I y := by
  classical
  let f : h.W.M.Sub Unit → Finset v642603 := fun S =>
    if hS : h.W.v968609 S then (w885144 (W := h.W) hS).choose else ∅
  refine ⟨hy.1.toFinset.biUnion f, w494930 fun t => w322504.w684433 ?_⟩
  have hw : h.W.v968609 (y.step t) := hy.2 t
  have hf : v747052.v968609 (w127576 w142571.v818032 h.W.F (f (y.step t))) Unit (y.step t) := by
    simp only [f, hw, ↓reduceDIte]; exact (w885144 (W := h.W) hw).choose_spec
  exact w210264 (w345894 (W := h.W) (Finset.subset_biUnion_of_mem f
    (hy.1.mem_toFinset.mpr ⟨t, rfl⟩))) hf

theorem w456798 (w : w178017 L) {x : w.W.M.F} (hx : w521195 x) {R D ε' δ : ℝ}
    (hy : ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ x ≤ ε') (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ y₁, w.IsRat y₁ (w.w809109 * R) (D + w.w809109 * R * Real.log (2 * R / δ)) ∧
      dist y₁ x ≤ (w.w809109 + 1) * ε' + δ ∧ w225675 (w962033 y₁) ≤ δ := by
  obtain ⟨y₀, hyR, w590547⟩ := hy
  obtain ⟨I, hI⟩ := w203189 w.toExt hyR.fin
  obtain ⟨y₁, J, -, -, w993560, w477685, w832169, -⟩ := w.w949725.w265918 y₀ R D δ I ∅ hyR hI hR hδ hδ1
  refine ⟨y₁, w993560, ?_, w832169⟩
  have hc : (0 : ℝ) ≤ w.w809109 := by linarith [w.w949725.hundred]
  have hx0 : w962033 x = 0 := (w357961.w080701.w999140 x).1 hx
  have hp : w225675 (w962033 y₀) ≤ ε' := by
    have h0 := w849039.w188791 y₀ x
    rw [hx0, w986523, zero_add] at h0
    exact h0.trans w590547
  calc dist y₁ x ≤ dist y₁ y₀ + dist y₀ x := dist_triangle _ _ _
    _ ≤ (w.w809109 * w225675 (w962033 y₀) + δ) + ε' := add_le_add w477685 w590547
    _ ≤ (w.w809109 + 1) * ε' + δ := by nlinarith [mul_le_mul_of_nonneg_left hp hc]

def w371538 (h : v166225 L) (ν : h.v001272) (g : w354531 v642603) : h.v001272 :=
  ⟨ν.supp, fun p => (h.w167406 p).w640331 g (ν.n p), fun p => ((h.w167406 p).w907786 g (ν.n p).pt.2).trans (ν.w907786 p)⟩

theorem w418432 (h : v166225 L) (ν : h.v001272) (g : w354531 v642603) {y : h.W.M.F} (hy : h.w152852 y) :
    h.w664959 (w371538 h ν g) (h.W.v481252 g y) = h.w664959 ν y := by
  unfold v166225.w664959
  rw [Ext.w828727 h.toExt g hy]
  refine congrArg (h.v319926 y - ·) (Finset.sum_congr rfl fun p _ => ?_)
  exact congrArg (h.w866283 p * ·) (v166225.w115964 h p g y (ν.n p))

end w037954

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem v467792 (hI : w595660 w.tov166225) {Γ w035071 : Type} [Fintype Γ] [Fintype w035071] (Θ : v921748 L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (v921748 L))
    (w672854 : (w131897 → Γ) → w.W.M.F) (w913280 : Eqv w672854) (w608411 : ∀ X, w369767 X → w521195 (w672854 X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, w369767 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (w672854 X) ≤ ε') (hζ : ∀ X, w369767 X → w225675 (w672854 X) ≤ ζ)
    (t : v921748 L → (w131897 → Γ × w035071) → w.W.M.F) (ht : ∀ p, w762319 (t p))
    (htp : ∀ p E, w369767 E → w950391 w.tov166225 (t p E))
    (r : (p : v921748 L) → (w131897 → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, w369767 G → w521195 (r p G)) (γ ϱ : v921748 L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : w131897 → Γ) (Rx : w131897 → w035071) (G : w131897 → Θ p), w369767 (v908891 (v908891 X Rx) G) →
      γ p ≤ (w.v485645 p).b (w672854 X) ((w.v485645 p).v885041 (t p (v908891 X Rx) ⊞₂ r p G)))
    (w041845 : ∀ p ∈ Ps, ∀ (X : w131897 → Γ) (Rx : w131897 → w035071) (G : w131897 → Θ p), w369767 (v908891 (v908891 X Rx) G) →
      w225675 (t p (v908891 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ w225675 (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (w220291 : Fin N → w131897 → Γ) (w287636 : Fin N → w131897 → w035071)
    (hU : w369767 fun ω i => (w220291 i ω, w287636 i ω)) (ν : w.v001272) (hν : ν.supp = Ps)
    (w847432 : ∀ p ∈ Ps, ν.n p = (w.v485645 p).v885041 (w381257 Finset.univ fun i => t p (v908891 (w220291 i) (w287636 i)))) :
    let ε'' : ℝ := (w.w809109 + 1) * ε' + δ
    let S : ℝ := N * (w.w809109 * R + 2)
    let w194281 : ℝ := 2 * N * w.w809109 * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + w194281) ∧
      dist y (w381257 Finset.univ fun i => w672854 (w220291 i)) ≤ √N * ε'' + 5 * N * δ ∧
      w.w664959 ν y ≤ N * D - ∑ p ∈ Ps, w.w866283 p *
        (N * (γ p - ε'' * ϱ p) - (√N * (ζ + ε'') + 32 * N ^ 2 * δ) * ϱ p) + w194281 := by
  intro ε'' S w194281
  have hc : (100 : ℝ) ≤ w.w809109 := w.w949725.hundred
  have hR₁ : 1 ≤ w.w809109 * R := by nlinarith
  have hy₁ : ∀ X, w369767 X → ∃ y₁, w.IsRat y₁ (w.w809109 * R) (D + w.w809109 * R * Real.log (2 * R / δ)) ∧
      dist y₁ (w672854 X) ≤ ε'' ∧ w225675 (w962033 y₁) ≤ δ :=
    fun X hX => w037954.w456798 w (w608411 X hX) (hy₀ X hX) hR hδ hδ1
  obtain ⟨w969483, w384548⟩ := (w834876 (E := fun i => v908891 (w220291 i) (w287636 i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := w384548.w731748
  have hU' : w369767 fun ω i => (w205776 g (w220291 i) ω, w205776 g (w287636 i) ω) := hU.w205776 g
  have w944405 : ∀ p ∈ Ps, (w037954.w371538 w.tov166225 ν g).n p =
      (w.v485645 p).v885041 (w381257 Finset.univ fun i => t p (v908891 (w205776 g (w220291 i)) (w205776 g (w287636 i)))) := by
    intro p hp
    show (w.w167406 p).w640331 g (ν.n p) = _
    rw [w847432 p hp, ← v166225.w275783, ← w058570.v050755, w093033]
    congr 2
    funext i
    exact (ht p).eqv g _ (w969483 i)
  obtain ⟨y', w907117, w614543, w733573⟩ := w427813 w hI Θ Ps w672854 w913280 w608411 hR₁ hδ hδ1 hy₁ hζ t ht htp r hr hr0 γ ϱ
    hγ w041845 hN (fun i => w205776 g (w220291 i)) (fun i => w205776 g (w287636 i)) hU' I hIn hId (w037954.w371538 w.tov166225 ν g) hν w944405
  have w595136 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hS : S = N * (w.w809109 * R + 2) := rfl
  have hRS : R ≤ S := by rw [hS]; nlinarith
  have w823810 : 0 ≤ Real.log (2 * R / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have w463900 : Real.log (2 * R / δ) ≤ Real.log (2 * S / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have w399197 : N * (w.w809109 * R * Real.log (2 * R / δ)) ≤ N * w.w809109 * S * Real.log (2 * S / δ) := by
    have h1 : w.w809109 * R * Real.log (2 * R / δ) ≤ w.w809109 * S * Real.log (2 * S / δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRS (by linarith)) w463900 w823810 (by nlinarith)
    nlinarith
  have w575453 : w194281 = 2 * (N * w.w809109 * S * Real.log (2 * S / δ)) := by
    show 2 * N * w.w809109 * S * Real.log (2 * S / δ) = _; ring
  rw [hS] at w399197 w575453
  have w213621 : w.IsRat y' (2 * S) (N * D + w194281) := w907117.mono le_rfl (by rw [w575453]; linarith)
  refine ⟨g⁻¹ • y', by rw [w058570.v050755]; exact w213621.v481252 g⁻¹, ?_, ?_⟩
  · have hB : g • w381257 Finset.univ (fun i => w672854 (w220291 i)) = w381257 Finset.univ fun i => w672854 (w205776 g (w220291 i)) := by
      rw [w093033]
      congr 1
      funext i
      exact w913280 g (w220291 i) (w250976.mp (w969483 i)).1
    rw [← dist_smul g, smul_inv_smul, hB]
    exact w614543
  · have hfin : w.w152852 (g⁻¹ • y') := by rw [w058570.v050755]; exact (w907117.v481252 g⁻¹).fin
    have he := w037954.w418432              w.tov166225 ν g hfin
    rw [← w058570.v050755, smul_inv_smul]   at he
    change w.tov166225.w664959 ν (g⁻¹ • y') ≤ _
    rw [← he]
    rw [w575453]
    linarith

end w883580.Field.v690086
