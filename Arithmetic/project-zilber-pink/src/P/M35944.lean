module
public import P.M71341
public import P.M92514
public import P.M80661

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

def w247250 (Ps : Finset (v921748 L)) (x : v921748 L → w.W.M.F) : w.v001272 :=
  ⟨Ps, fun p => (w.v485645 p).v885041 (x p), fun p => ((w.v485645 p).w453492 (x p) 0).2.1⟩

theorem w923185 {N : ℕ} (hN : 1 ≤ N) (Ps : Finset (v921748 L)) (ν : w.v001272) (hν : ν.supp = Ps)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (γ ϱ : v921748 L → ℝ) (w729198 : ∀ p ∈ Ps, 0 ≤ ϱ p)
    (b y : Fin N → w.W.M.F) (hy : ∀ i, w.IsRat (y i) R D)
    (hyb : dist (w381257 Finset.univ y) (w381257 Finset.univ b) ≤ √N * ε')
    (hb : w225675 (w381257 Finset.univ b) ≤ √N * ζ)
    (x : v921748 L → w.W.M.F) (hx0 : ∀ p, w521195 (x p))
    (hxb : ∀ p ∈ Ps, ∀ i, γ p - ε' * ϱ p ≤ (w.v485645 p).b (y i) ((w.v485645 p).v885041 (x p)))
    (hxn : ∀ p ∈ Ps, w225675 (x p) ≤ 3 * N * ϱ p)
    (w780612 : ∀ p ∈ Ps, dist ((w.v485645 p).v885041 (x p)) (ν.n p) ≤ ϱ p) :
    let S : ℝ := N * (R + 2)
    let w194281 : ℝ := N * w.w809109 * S * Real.log (2 * S / δ)
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (N * D + w194281) ∧
      dist v (w381257 Finset.univ b) ≤ √N * ε' + 4 * N * δ ∧
      w.w664959 ν v ≤ N * D - ∑ p ∈ Ps, w.w866283 p *
        (N * (γ p - ε' * ϱ p) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ p) + w194281 := by
  intro S w194281
  obtain ⟨v, w910205, w624778, w889214⟩ := w858911 w (s := (Finset.univ : Finset (Fin N))) (N := N) (by simp) y
    (fun i _ => (hy i).mean) (R := R) (δ := δ) (S := S) (E := 4 * N * δ) (fun _ => D) (fun _ => 0)
    (fun i _ => ⟨y i, hy i, by simp⟩) hδ hδ1 hR rfl (by simp)
  have w881833 : ∑ _i ∈ (Finset.univ : Finset (Fin N)), D = N * D := by simp
  refine ⟨v, ?_, ?_, ?_⟩
  · simpa [w881833] using w910205
  · calc dist v (w381257 Finset.univ b)
        ≤ dist v (w381257 Finset.univ y) + dist (w381257 Finset.univ y) (w381257 Finset.univ b) := dist_triangle _ _ _
      _ ≤ 4 * N * δ + √N * ε' := add_le_add w624778 hyb
      _ = √N * ε' + 4 * N * δ := by ring
  · have w865778 : w225675 v ≤ √N * ε' + 4 * N * δ + √N * ζ := by
      have h1 : dist v 0 ≤ dist v (w381257 Finset.univ b) + dist (w381257 Finset.univ b) 0 := dist_triangle _ _ _
      have h2 : dist v (w381257 Finset.univ b) ≤ dist v (w381257 Finset.univ y) + dist (w381257 Finset.univ y) (w381257 Finset.univ b) :=
        dist_triangle _ _ _
      show dist v 0 ≤ _
      have hb' : dist (w381257 Finset.univ b) 0 ≤ √N * ζ := hb
      linarith
    have h1 := w889214 (w247250 w Ps x)
    have w961853 : v.v463997 = 0 := w910205.mean
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have w522544 : 0 ≤ δ := hδ.le
    have hP : ∀ P ∈ Ps,
        w.w866283 P * (w.v485645 P).b v ((w.v485645 P).v885041 (x P)) - w.w866283 P * (w.v485645 P).b v (ν.n P)
          - ∑ i, w.w866283 P * (w.v485645 P).b (y i) ((w.v485645 P).v885041 (x P))
          + 4 * N * δ * (w.w866283 P * w225675 (x P))
        ≤ -(w.w866283 P * (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P)) := by
      intro P hPs
      have hl : 0 ≤ w.w866283 P := div_nonneg (Real.log_nonneg (by exact_mod_cast (P.1.P.2.one_lt).le)) (Nat.cast_nonneg _)
      have hlip := w091262 (w.v485645 P) w961853 ((w.v485645 P).w453492 (x P) 0).2.1 (ν.w907786 P)
      have w041845 := w729198 P hPs
      have hac : (w.v485645 P).b v ((w.v485645 P).v885041 (x P)) - (w.v485645 P).b v (ν.n P)
          ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P := by
        have := (abs_le.mp hlip).2
        have h3 : w225675 v * dist ((w.v485645 P).v885041 (x P)) (ν.n P) ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P :=
          mul_le_mul w865778 (w780612 P hPs) dist_nonneg (le_trans (w603083 v) w865778)
        linarith
      have w336925 : (N : ℝ) * (γ P - ε' * ϱ P) ≤ ∑ i, (w.v485645 P).b (y i) ((w.v485645 P).v885041 (x P)) := by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => hxb P hPs i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        linarith
      have hxs : 4 * N * δ * w225675 (x P) ≤ 4 * N * δ * (3 * N * ϱ P) :=
        mul_le_mul_of_nonneg_left (hxn P hPs) (by positivity)
      have hsq : √N * (ε' + ζ) = √N * ε' + √N * ζ := by ring
      have hNN : (N : ℝ) * δ * ϱ P ≤ N ^ 2 * δ * ϱ P := by
        have : (N : ℝ) ≤ N ^ 2 := by nlinarith
        have h0 : 0 ≤ δ * ϱ P := mul_nonneg w522544 w041845
        nlinarith
      have w751357 : (w.v485645 P).b v ((w.v485645 P).v885041 (x P)) - (w.v485645 P).b v (ν.n P)
          - ∑ i, (w.v485645 P).b (y i) ((w.v485645 P).v885041 (x P)) + 4 * N * δ * w225675 (x P)
          + (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) ≤ 0 := by
        nlinarith
      have := mul_nonpos_of_nonneg_of_nonpos hl w751357
      rw [← Finset.mul_sum]
      linarith [this]
    have hsum := Finset.sum_le_sum hP
    simp only [v166225.w664959, w228578, v166225.w606687, w247250] at h1
    rw [v166225.w664959, hν]
    have w227239 : ∀ P, dist ((w.v485645 P).v885041 (x P)) v887503.o = w225675 (x P) := fun P => by
      rw [(w.v485645 P).w128974 (x P), w738729 (hx0 P).v463997]
    simp only [w227239] at h1
    have hswap : ∑ i : Fin N, (D - ∑ P ∈ Ps, w.w866283 P * (w.v485645 P).b (y i) ((w.v485645 P).v885041 (x P)))
        = N * D - ∑ P ∈ Ps, ∑ i, w.w866283 P * (w.v485645 P).b (y i) ((w.v485645 P).v885041 (x P)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm]; simp
    rw [hswap] at h1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_neg_distrib] at hsum
    linarith


end w883580.Field.v690086
