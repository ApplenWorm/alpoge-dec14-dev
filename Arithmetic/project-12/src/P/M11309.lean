module

public import P.M49694
public import P.M59150

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace w042289
open v747052.Sub w322504
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : w322504.{0} K} (𝔟 : w657597 M) (Λ : w143928 K)

theorem w218858 (e : ℕ) : w553964 ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, w553964 (𝔟.b (v725453 Λ.q r e)) := w872393 Λ.q_pos 𝔟.b e

theorem w842795 (e : ℕ) :
    w553964 ((𝔟.pull Λ).b (e + 1)) - w553964 ((𝔟.pull Λ).b e) = w553964 (𝔟.b (e / Λ.q + 1)) - w553964 (𝔟.b (e / Λ.q)) := by
  rw [w218858, w218858, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (fun r _ hr => ?_) (by simp)]
  · obtain ⟨h, h'⟩ := (w875621 Λ.q_pos _ e).1 rfl
    rw [h, h']
  · rw [(w875621 Λ.q_pos r e).2 hr, sub_self]

theorem w338522 : (𝔟.pull Λ).v857391 = 𝔟.v857391 := by
  simp only [w657597.v857391, w842795]
  exact Function.Surjective.iSup_comp (f := fun e => e / Λ.q)
    (fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩) fun m => w553964 (𝔟.b (m + 1)) - w553964 (𝔟.b m)

theorem w750237 (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).v857391 - w553964 ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.v857391 - w553964 (𝔟.b m)) := by
  rw [w338522, w218858, Finset.sum_congr rfl fun r _ => by rw [w595774 r.2]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

theorem w203186 : (𝔟.pull Λ).w015542 ↔ 𝔟.w015542 := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / Λ.q, Set.forall_mem_range.2 fun m => ?_⟩
    rw [le_div_iff₀' hq, ← w750237]
    exact hc ⟨_, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨Λ.q * c, Set.forall_mem_range.2 fun e => ?_⟩
    refine ((𝔟.pull Λ).w934474 (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    exact (w750237 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hc ⟨e, rfl⟩) hq.le)

theorem w101167 : (𝔟.pull Λ).v201174 = Λ.q * 𝔟.v201174 := by
  by_cases h : 𝔟.w015542
  · have h' := ((w203186 𝔟 Λ).2 h).v840176.comp (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)
    exact tendsto_nhds_unique (h'.congr (w750237 𝔟 Λ)) (h.v840176.const_mul _)
  · rw [w657597.v201174, w657597.v201174, Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (w203186 𝔟 Λ).1 h), mul_zero]

theorem w810267 (p : K × K) (e : ℕ) (r : Fin Λ.q) : (w781849 p e).submatrix id (v498322 e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (v725453 Λ.q r e - 1))) • w781849 (Λ.φ p.1, Λ.φ p.2) (v725453 Λ.q r e) := by
  ext _ j
  have h := (w942709 r.2).1 (show v725453 Λ.q r e - 1 < v725453 Λ.q r e by have := j.2; omega)
  obtain ⟨d, hd⟩ : ∃ d, v725453 Λ.q r e - 1 = j + d := ⟨v725453 Λ.q r e - 1 - j, by have := j.2; omega⟩
  have he : e - 1 - (Λ.q * j + r) = e - 1 - r - Λ.q * (j + d) + Λ.q * d := by
    rw [hd, mul_add] at h
    rw [mul_add]
    omega
  simp only [Matrix.submatrix_apply, w781849, v498322, Matrix.smul_apply, Λ.w514851, smul_eq_mul, hd, he,
    Nat.add_sub_cancel_left, ← pow_mul]
  ring

theorem w776245 {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).v892529 p = 𝔟.v892529 (Λ.φ p.1, Λ.φ p.2) := by
  refine w260732 (iSup_le fun e => ?_) ?_
  · refine (congrArg (v747052.Sub.map _) (w020657 𝔟.b e)).trans_le
      (w847935 (w446253 Λ.q_pos e) fun r => ?_)
    rw [w810267]
    exact (w605169 _ _ _).trans (le_iSup (fun e => (𝔟.b e).map (w781849 (Λ.φ p.1, Λ.φ p.2) e)) _)
  · rw [w657597.w453610 _ hp, w657597.w453610 _ (w909904 Λ hp), w338522]

theorem w795667 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : w881701 g i ^ Λ.q = expand K Λ.q (w881701 (g.map Λ.φ) i) :=
  w768673 Λ (g i 0) (g i 1)

theorem w817253 (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * w741098 g (Λ.q * m)).submatrix (v498322 n r') (v498322 _ r) =
      (w881701 g 0 ^ (r : ℕ) * w881701 g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (v725453 Λ.q r' n) (v725453 Λ.q r (Λ.q * m)) * w741098 (g.map Λ.φ) (v725453 Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  rw [w312428, w312428]
  refine w605939 (f := fun j => w881701 g 0 ^ (v498322 _ r j : ℕ) * w881701 g 1 ^ (Λ.q * m - 1 - v498322 _ r j))
    (w710165 g r) (fun j => ?_) n r'
  have hm := w595774 r.2 m
  obtain ⟨d, hd⟩ : ∃ d, m = j + d + 1 := ⟨m - 1 - j, by have := j.2; omega⟩
  have h₁ : v725453 Λ.q r (Λ.q * m) - 1 - j = d := by omega
  have h₂ : Λ.q * m - 1 - (Λ.q * j + r) = Λ.q - 1 - r + Λ.q * d := by
    have := congrArg (Λ.q * ·) hd
    simp only [mul_add, mul_one] at this
    omega
  simp only [v498322, h₁, h₂, map_mul, _root_.map_pow, ← w795667, ← pow_mul, pow_add]
  ring

theorem w144339 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).w324956 g n = w889322.pull Λ.q (𝔟.w324956 (g.map Λ.φ)) n := by
  have hinv : g⁻¹.map Λ.φ * g.map Λ.φ = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul g hg.isUnit, Matrix.map_one _ (map_zero _) (_root_.map_one _)]
  have hg' : (g.map Λ.φ).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hinv).ne_zero
  refine w260732 (iSup_le fun e => ?_) ?_
  · refine (w245287 (w667821 _ hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    refine ((congrArg (v747052.Sub.map _) (w093721 hg _)).trans (v747052.Sub.v708928 _ _ _)).trans_le ?_
    refine w279342 Λ.q_pos fun r' r => ?_
    rw [w817253, ← Matrix.inv_eq_left_inv hinv]
    refine (w605169 _ _ _).trans ?_
    rw [← v747052.Sub.v708928, ← w093721 hg']
    exact le_iSup (fun e => ((𝔟.b e).v663963 (w741098 (g.map Λ.φ) e)).map (trunc K _ e)) _
  · simp only [w872393 Λ.q_pos, w476950 _ hg, w476950 _ hg', w338522, ← Finset.sum_mul, ← Nat.cast_sum,
      w186403 Λ.q_pos, le_refl]

theorem w461347 (s : OnePoint K) : w004295 (Λ.up 1 s) = (w004295 s).map Λ.φ := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;> simp [w004295, w143928.up]

end w042289
end w904492
end w357961
