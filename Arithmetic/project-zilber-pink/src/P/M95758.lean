module
public import P.M35944
public import P.M22467
public import P.M95182

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w427813 (hI : w595660 w.tov166225) {Γ w035071 : Type} [Fintype Γ] [Fintype w035071] (Θ : v921748 L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (v921748 L))
    (w672854 : (w131897 → Γ) → w.W.M.F) (w913280 : Eqv w672854) (w608411 : ∀ X, w369767 X → w521195 (w672854 X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, w369767 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (w672854 X) ≤ ε' ∧ w225675 (w962033 y₀) ≤ δ) (hζ : ∀ X, w369767 X → w225675 (w672854 X) ≤ ζ)
    (t : v921748 L → (w131897 → Γ × w035071) → w.W.M.F) (ht : ∀ p, w762319 (t p))
    (htp : ∀ p E, w369767 E → w950391 w.tov166225 (t p E))
    (r : (p : v921748 L) → (w131897 → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, w369767 G → w521195 (r p G)) (γ ϱ : v921748 L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : w131897 → Γ) (Rx : w131897 → w035071) (G : w131897 → Θ p), w369767 (v908891 (v908891 X Rx) G) →
      γ p ≤ (w.v485645 p).b (w672854 X) ((w.v485645 p).v885041 (t p (v908891 X Rx) ⊞₂ r p G)))
    (w041845 : ∀ p ∈ Ps, ∀ (X : w131897 → Γ) (Rx : w131897 → w035071) (G : w131897 → Θ p), w369767 (v908891 (v908891 X Rx) G) →
      w225675 (t p (v908891 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ w225675 (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (w220291 : Fin N → w131897 → Γ) (w287636 : Fin N → w131897 → w035071)
    (hU : w369767 fun ω i => (w220291 i ω, w287636 i ω))
    (I : Fin N → Finset v642603) (hIn : ∀ i, DependsOn (v908891 (w220291 i) (w287636 i)) (I i : Set v642603))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : w.v001272) (hν : ν.supp = Ps)
    (w847432 : ∀ p ∈ Ps, ν.n p = (w.v485645 p).v885041 (w381257 Finset.univ fun i => t p (v908891 (w220291 i) (w287636 i)))) :
    let S : ℝ := N * (R + 2)
    let w194281 : ℝ := N * w.w809109 * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + w194281) ∧
      dist y (w381257 Finset.univ fun i => w672854 (w220291 i)) ≤ √N * ε' + 5 * N * δ ∧
      w.w664959 ν y ≤ N * D - ∑ p ∈ Ps, w.w866283 p *
        (N * (γ p - ε' * ϱ p) - (√N * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p) + w194281 := by
  intro S w194281
  obtain ⟨y, x, w729198, hy, -, hyb, hb, hx0, hxb, hxn, w780612⟩ := w780291 w hI Θ Ps w672854 w913280 w608411 hy₀ hζ t ht
    htp r hr hr0 γ ϱ hγ w041845 hN w220291 w287636 hU I hIn hId ν w847432
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w494859 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have w050335 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (by positivity)
  have w658205 : √(N : ℝ) ≤ N := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  set ε₁ : ℝ := ε' + √(N : ℝ) * δ with hε₁
  have w689116 : ε' ≤ ε₁ := by rw [hε₁]; have := mul_nonneg w494859 hδ.le; linarith
  have w112671 : dist (w381257 Finset.univ y) (w381257 Finset.univ fun i => w672854 (w220291 i)) ≤ √(N : ℝ) * ε₁ := by
    rw [hε₁, mul_add, ← mul_assoc, w050335]; exact hyb
  have w291390 : ∀ p ∈ Ps, ∀ i, γ p - ε₁ * ϱ p ≤ (w.v485645 p).b (y i) ((w.v485645 p).v885041 (x p)) := by
    intro p hp i
    have := hxb p hp i
    have := mul_le_mul_of_nonneg_right w689116 (w729198 p hp)
    linarith
  obtain ⟨v, w573381, w624778, w889214⟩ := w923185 w hN Ps ν hν hR hδ hδ1 γ ϱ w729198 _ y hy w112671 hb x hx0 w291390 hxn w780612
  refine ⟨v, w573381, ?_, ?_⟩
  · have : √(N : ℝ) * ε₁ + 4 * N * δ = √(N : ℝ) * ε' + 5 * N * δ := by
      rw [hε₁, mul_add, ← mul_assoc, w050335]; ring
    linarith
  · refine w889214.trans ?_
    have w220495 : ∀ p ∈ Ps, w.w866283 p * (N * (γ p - ε' * ϱ p) - (√(N : ℝ) * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p) ≤
        w.w866283 p * (N * (γ p - ε₁ * ϱ p) - (√(N : ℝ) * (ζ + ε₁) + 16 * N ^ 2 * δ) * ϱ p) := by
      intro p hp
      have hl : 0 ≤ w.w866283 p :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (p.1.P.2.one_lt).le)) (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hl
      have w342705 := w729198 p hp
      have w198819 : (N : ℝ) * √(N : ℝ) ≤ N ^ 2 := by nlinarith
      have hNN : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have hk : 0 ≤ δ * ϱ p := mul_nonneg hδ.le w342705
      have e1 : N * (γ p - ε₁ * ϱ p) - (√(N : ℝ) * (ζ + ε₁) + 16 * N ^ 2 * δ) * ϱ p =
          N * (γ p - ε' * ϱ p) - (√(N : ℝ) * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p
            + (16 * N ^ 2 - N * √(N : ℝ) - N) * (δ * ϱ p) := by
        rw [hε₁]; linear_combination (-(δ * ϱ p)) * w050335
      rw [e1]
      have : 0 ≤ (16 * N ^ 2 - N * √(N : ℝ) - N) * (δ * ϱ p) :=
        mul_nonneg (by nlinarith) hk
      linarith
    have := Finset.sum_le_sum w220495
    linarith

end w883580.Field.v690086
