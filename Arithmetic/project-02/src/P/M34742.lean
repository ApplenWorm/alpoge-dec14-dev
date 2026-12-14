module
public import P.M95733

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix w439130.V.w564828
open Fintype (card)

namespace w948294

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

theorem w538412 (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (c : κ → ℚ) (b : κ) :
    (c ᵥ* w544777 x V I) b = (c ᵥ* V) (I b) / x (I b) := by
  simp [w544777, vecMul, dotProduct, Finset.sum_div, mul_div_assoc]

theorem w423596 (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (h : (w544777 x V I).det ≠ 0) (c : κ → ℚ)
    (l : ι) : (c ᵥ* V) l / x l = ∑ b, (c ᵥ* w544777 x V I) b * (((w544777 x V I)⁻¹ * V) b l / x l) := by
  have e : (c ᵥ* w544777 x V I) ᵥ* ((w544777 x V I)⁻¹ * V) = c ᵥ* V := by
    rw [vecMul_vecMul, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  rw [← e]
  simp [vecMul, dotProduct, Finset.sum_div, mul_div_assoc]

theorem w173689 (L : Matrix κ κ ℚ) (h : L.det ≠ 0) (c θ : κ → ℚ) :
    c ⬝ᵥ θ = ∑ b, (c ᵥ* L) b * (θ ᵥ* (Lᵀ)⁻¹) b := by
  have e : θ ᵥ* (Lᵀ)⁻¹ = L⁻¹ *ᵥ θ := by rw [← transpose_nonsing_inv, vecMul_transpose]
  rw [e]
  change c ⬝ᵥ θ = (c ᵥ* L) ⬝ᵥ (L⁻¹ *ᵥ θ)
  rw [← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

theorem w003564 (L e : Matrix κ κ ℚ) (a b : κ) : (Lᵀ * e) a b = ((fun k => e k b) ᵥ* L) a := by
  simp [mul_apply, vecMul, dotProduct, mul_comm]

theorem w989560 (e : Matrix κ κ ℚ) (V : Matrix κ ι ℚ) (b : κ) : (eᵀ * V) b = (fun k => e k b) ᵥ* V := by
  ext l
  simp [mul_apply, vecMul, dotProduct]

theorem w807066 (q : Nat.Primes) (y z : κ → ℚ) (hy : ∀ b, padicNorm q (y b) ≤ 1)
    (hz : ∀ b, padicNorm q (z b) ≤ 1) : padicNorm q (∑ b, y b * z b) ≤ 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  refine padicNorm.sum_le' (fun b _ => ?_) zero_le_one
  rw [padicNorm.mul]
  exact (mul_le_mul (hy b) (hz b) (padicNorm.nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem w422131 (y z : κ → ℚ) {R S : ℝ} (hR : 0 ≤ R) (hy : ∀ b, |(y b : ℝ)| ≤ R) (hz : ∀ b, |(z b : ℝ)| ≤ S) :
    |((∑ b, y b * z b : ℚ) : ℝ)| ≤ card κ * (R * S) := by
  push_cast
  calc |∑ b, (y b : ℝ) * z b| ≤ ∑ b, |(y b : ℝ) * z b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : κ, R * S := Finset.sum_le_sum fun b _ => by
        rw [abs_mul]; exact mul_le_mul (hy b) (hz b) (abs_nonneg _) hR
    _ = card κ * (R * S) := by simp [Finset.card_univ]

theorem w012375 (q : Nat.Primes) (z : ℚ) : w440787 (some q) z = (padicNorm q z : ℝ) := rfl

theorem w897147 (q : Nat.Primes) (z : ℚ) : w440787 (some q) z ≤ 1 ↔ padicNorm q z ≤ 1 := by
  rw [w012375, ← Rat.cast_one, Rat.cast_le]

theorem w018805 (z : ℚ) : w440787 none z = |(z : ℝ)| := rfl

theorem w482475 {V : Matrix κ ι ℚ} [Fintype ι] [DecidableEq ι] (hV : LinearIndependent ℚ V.row)
    {M : Matrix ι ι ℚ} (hM : M.det ≠ 0) : LinearIndependent ℚ (V * M).row := by
  have hinj : Function.Injective fun v : ι → ℚ => v ᵥ* M :=
    vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM))
  have e : (V * M).row = vecMulLinear M ∘ V.row := by
    funext a l
    change (V * M) a l = (V a ᵥ* M) l
    simp [mul_apply, vecMul, dotProduct]
  rw [e]
  exact hV.map' (vecMulLinear M) (LinearMap.ker_eq_bot.mpr hinj)

theorem w550740 : (card κ : ℝ) ≤ 2 ^ card κ := by exact_mod_cast Nat.lt_two_pow_self.le

end w948294

open w948294 in
theorem w045436 : w948294 := by
  intro w683356 short w649283 w814347 ι κ _ _ _ x V ε hx hV hε
  classical
  obtain ⟨⟨M, w170259, hM⟩, -⟩ := w649283 ι x hx
  have w618899 : ∀ w (z : ℚ), v131027.v485645 w z = w440787 w z := w683356.1
  choose I hI w142204 using fun q : Nat.Primes => w814347 ℚ ι κ (v131027.v485645 (some q)) (fun _ => (1 : ℚ))
    (V * M (some q)) (fun _ => one_ne_zero) (w482475 hV (hM (some q)).1)
  obtain ⟨I₀, hI₀, w234073⟩ := w814347 ℚ ι κ (v131027.v485645 none) x V hx hV
  set L : Nat.Primes → Matrix κ κ ℚ := fun q => w544777 (fun _ => (1 : ℚ)) (V * M (some q)) (I q) with hL
  set L₀ := w544777 x V I₀ with w706792
  have hball : ∀ (q : Nat.Primes) (c : κ → ℚ), w403795 (some q) 1 x (c ᵥ* V) ↔ ∀ b, padicNorm q ((c ᵥ* L q) b) ≤ 1 := by
    intro q c
    rw [(hM (some q)).2 (c ᵥ* V)]
    simp only [w897147, vecMul_vecMul]
    constructor
    · intro h b
      rw [hL, w538412, div_one]
      exact h _
    · intro h l
      rw [← div_one ((c ᵥ* (V * M (some q))) l), w423596 _ _ _ (hI q)]
      refine w807066 q _ _ h fun b => ?_
      have := w142204 q b l
      rwa [w618899, w897147] at this
  have hfin : (Set.range fun q => (L q)ᵀ).Finite :=
    ((w170259.prod (Set.finite_univ (α := κ → ι))).image
      fun p => (w544777 (fun _ => (1 : ℚ)) (V * p.1) p.2)ᵀ).subset (by
        rintro _ ⟨q, rfl⟩
        exact ⟨(M (some q), I q), ⟨⟨some q, rfl⟩, trivial⟩, rfl⟩)
  have hε' : 0 < ε / 2 ^ card κ := by positivity
  rcases short κ (fun q => (L q)ᵀ) L₀ᵀ (ε / 2 ^ card κ) hfin (fun q => by simpa using hI q) (by simpa using hI₀) hε'
    with ⟨θ, w965683, w888096, w262054⟩ | ⟨e, he0, heq, w270717⟩
  · left
    refine ⟨θ, w965683, fun w c hc => ?_⟩
    rcases w with _ | q
    · rw [w173689 L₀ hI₀, w018805]
      have hc' : ∀ b, |((c ᵥ* L₀) b : ℝ)| ≤ 1 := fun b => by
        rw [w706792, w538412]
        exact hc (I₀ b)
      refine (w422131 _ _ zero_le_one hc' w262054).trans ?_
      calc (card κ : ℝ) * (1 * (ε / 2 ^ card κ)) ≤ 2 ^ card κ * (ε / 2 ^ card κ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right w550740 hε'.le
        _ = ε := by field_simp
    · show w440787 (some q) (c ⬝ᵥ θ) ≤ 1
      rw [w173689 (L q) (hI q), w897147]
      exact w807066 q _ _ ((hball q c).1 hc) (w888096 q)
  · right
    refine ⟨eᵀ, by simpa using he0, fun w b => ?_⟩
    rw [w989560]
    rcases w with _ | q
    · intro l
      rw [w018805, w423596 x V I₀ hI₀]
      have hc' : ∀ k, |(((fun k' => e k' b) ᵥ* L₀) k : ℝ)| ≤ 3 ^ card κ / (ε / 2 ^ card κ) := fun k => by
        rw [← w003564]; exact w270717 k b
      have hT : ∀ k, |(((L₀⁻¹ * V) k l / x l : ℚ) : ℝ)| ≤ 1 := fun k => by
        have := w234073 k l
        rwa [w618899, w018805] at this
      refine (w422131 _ _ (by positivity) hc' hT).trans ?_
      have h12 : (12 : ℝ) ^ card κ = 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc (card κ : ℝ) * (3 ^ card κ / (ε / 2 ^ card κ) * 1)
          = card κ * (3 ^ card κ * 2 ^ card κ) / ε := by field_simp
        _ ≤ 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) / ε := by
            gcongr; exact w550740
        _ = 12 ^ card κ / ε := by rw [h12]
    · show w403795 (some q) 1 x _
      rw [hball]
      intro k
      rw [← w003564]
      exact heq q k b

end w439130.V.w121505
