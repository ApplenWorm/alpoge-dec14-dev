module

public import P.M99794
public import P.M54775
public import P.M86677
public import P.M41742

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w080701

variable {A : v746865} {k : ℕ}

theorem w709819 (E : v746865.w494126 A k) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, w904492.w327685 (E.z v) (m * s v)) (e : ℕ) : w868010 E s (-(m : ℤ)) e = ⊤ := by
  simp only [w868010, w211527]
  refine iInf_eq_top.mpr fun v => ?_
  have w424931 : ∀ i : Fin e, (E.z v).step (((-(m : ℤ) * (s v : ℤ) : ℤ) : ℝ) - (i : ℝ)) = ⊤ := by
    intro i
    apply top_unique
    rw [← (hm v).2.1]
    apply (E.z v).anti
    push_cast
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  simp only [w424931, w904492.w800802]
  apply v747052.Sub.v012573
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (w904492.w879700 (E.det v) e)

theorem w474286 (d : v622112 A) {y : A.M.F} {R : ℕ} (hy : w904492.w327685 y R) (x : ℤ)
    (hx : x < -(R : ℤ) + 1 ∨ (R : ℤ) + 1 ≤ x) : d.deg (y.step (x : ℝ)) = 0 := by
  rcases hx with hx | hx
  · have : y.step (x : ℝ) = ⊤ := by
      apply top_unique
      rw [← hy.2.1]
      apply y.anti
      have : (x : ℝ) ≤ -(R : ℝ) := by exact_mod_cast (by omega : x ≤ -(R : ℤ))
      exact this
    rw [this, d.w379882]
  · have : y.step (x : ℝ) = ⊥ := by
      apply bot_unique
      rw [← hy.2.2]
      apply y.anti
      have : (R : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx
      exact this
    rw [this, d.w978364]

theorem w454272 (w : ℤ → ℝ) (h0 : ∀ j, 0 ≤ w j) (h1 : ∀ j, w j ≤ 1) (c : ℤ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (w (c + t) - w (c + t + 5)) ≤ 5 := by
  have hsplit : ∀ t : ℕ, w (c + t) - w (c + t + 5) =
      ∑ j ∈ Finset.range 5, (w (c + j + t) - w (c + (j + 1 : ℕ) + t)) := by
    intro t
    rw [Finset.sum_range_sub' (fun j : ℕ => w (c + j + t)) 5]
    simp only [Nat.cast_zero, add_zero, Nat.cast_ofNat]
    congr 2 <;> ring
  rw [Finset.sum_congr rfl fun t _ => hsplit t, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range 5,
      ∑ t ∈ Finset.range T, (w (c + j + t) - w (c + (j + 1 : ℕ) + t)) ≤ 1 := by
    intro j _
    have hcol : ∀ t : ℕ, w (c + (j + 1 : ℕ) + t) = w (c + j + (t + 1 : ℕ)) := by
      intro t
      congr 1
      push_cast
      ring
    simp only [hcol]
    rw [Finset.sum_range_sub' (fun t : ℕ => w (c + j + t)) T]
    simp only [Nat.cast_zero, add_zero]
    linarith [h1 (c + j), h0 (c + j + T)]
  calc _ ≤ ∑ j ∈ Finset.range 5, (1 : ℝ) := Finset.sum_le_sum hinner
    _ = 5 := by simp

theorem w441875 {sg : ℕ} (hsg : 1 ≤ sg) :
    ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 ≤
      4 * sg * Real.log (24 * sg) := by
  have hr : 1 < 3 * sg + 1 := by omega
  have w462571 : 2 ^ (Nat.clog 2 (3 * sg + 1)) ≤ 2 * (3 * sg + 1) := by
    have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hr
    have hc : 1 ≤ Nat.clog 2 (3 * sg + 1) := Nat.clog_pos (by norm_num) (by omega)
    have : 2 ^ (Nat.clog 2 (3 * sg + 1)) = 2 * 2 ^ (Nat.clog 2 (3 * sg + 1)).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hc]
    omega
  have w463900 : (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 ≤ Real.log (24 * sg) := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    apply Real.log_le_log (by positivity)
    have h2 : (2 : ℝ) ^ ((1 : ℝ) + (Nat.clog 2 (3 * sg + 1) : ℝ)) =
        2 * ((2 ^ (Nat.clog 2 (3 * sg + 1)) : ℕ) : ℝ) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]
      push_cast
      ring
    rw [h2]
    have : ((2 ^ (Nat.clog 2 (3 * sg + 1)) : ℕ) : ℝ) ≤ 2 * (3 * sg + 1) := by exact_mod_cast w462571
    have hs : (1 : ℝ) ≤ sg := by exact_mod_cast hsg
    nlinarith
  have w807921 : ((3 * sg + 1 : ℕ) : ℝ) ≤ 4 * sg := by
    have hs : (1 : ℝ) ≤ sg := by exact_mod_cast hsg
    push_cast
    linarith
  have w308160 : 0 ≤ (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 := by positivity
  calc ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2
      = ((3 * sg + 1 : ℕ) : ℝ) * ((1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2) := by ring
    _ ≤ (4 * sg) * Real.log (24 * sg) := by
        apply mul_le_mul w807921 w463900 w308160 (by positivity)
    _ = 4 * sg * Real.log (24 * sg) := by ring

end w883580
