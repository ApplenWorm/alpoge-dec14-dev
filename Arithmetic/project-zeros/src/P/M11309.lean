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

theorem w218858 (e : ℕ) : w553964 ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, w553964 (𝔟.b (v725453 Λ.q r e)) :=
  w872393 Λ.q_pos 𝔟.b e

theorem w842795 (e : ℕ) :
    w553964 ((𝔟.pull Λ).b (e + 1)) - w553964 ((𝔟.pull Λ).b e) = w553964 (𝔟.b (e / Λ.q + 1)) - w553964 (𝔟.b (e / Λ.q)) := by
  rw [w218858, w218858, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (Finset.mem_univ _)]
  · obtain ⟨h₁, h₂⟩ := (w875621 Λ.q_pos ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ e).1 rfl
    rw [h₁, h₂]
  · intro r _ hr
    rw [(w875621 Λ.q_pos r e).2 hr, sub_self]

theorem w338522 : (𝔟.pull Λ).v857391 = 𝔟.v857391 := by
  have hs : Function.Surjective (· / Λ.q) := fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩
  unfold w657597.v857391
  simp only [w842795]
  exact hs.iSup_comp fun m => w553964 (𝔟.b (m + 1)) - w553964 (𝔟.b m)

theorem w750237 (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).v857391 - w553964 ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.v857391 - w553964 (𝔟.b m)) := by
  rw [w338522, w218858, Finset.sum_congr rfl fun r _ => by rw [w595774 r.2 m]]
  simp
  ring

theorem w203186 : (𝔟.pull Λ).w015542 ↔ 𝔟.w015542 := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / Λ.q, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [le_div_iff₀ hq, mul_comm, ← w750237]
    exact hC ⟨_, rfl⟩
  · rintro ⟨C, hC⟩
    refine ⟨Λ.q * C, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact ((𝔟.pull Λ).w934474 (Nat.le_mul_of_pos_left e Λ.q_pos)).trans <|
      (w750237 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hC ⟨e, rfl⟩) hq.le)

theorem w101167 : (𝔟.pull Λ).v201174 = Λ.q * 𝔟.v201174 := by
  by_cases h : 𝔟.w015542
  · exact tendsto_nhds_unique ((((w203186 𝔟 Λ).2 h).v840176.comp
      (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)).congr (w750237 𝔟 Λ))
      (h.v840176.const_mul _)
  · unfold w657597.v201174
    rw [Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (w203186 𝔟 Λ).1 h), mul_zero]

theorem w810267 (p : K × K) (e : ℕ) (r : Fin Λ.q) : (w781849 p e).submatrix id (v498322 e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (v725453 Λ.q r e - 1))) • w781849 (Λ.φ p.1, Λ.φ p.2) (v725453 Λ.q r e) := by
  ext u j
  have hj : (j : ℕ) < v725453 Λ.q r e := j.2
  have hlast : Λ.q * (v725453 Λ.q r e - 1) + r < e := (w942709 r.2).1 (by omega)
  have hmul : Λ.q * (j : ℕ) ≤ Λ.q * (v725453 Λ.q r e - 1) := Nat.mul_le_mul_left _ (by omega)
  have e₂ : e - 1 - (Λ.q * (j : ℕ) + r) = (e - 1 - r - Λ.q * (v725453 Λ.q r e - 1)) + Λ.q * (v725453 Λ.q r e - 1 - j) := by
    rw [Nat.mul_sub_left_distrib _ _ (j : ℕ)]
    omega
  simp only [Matrix.submatrix_apply, w781849, v498322, Matrix.smul_apply, smul_eq_mul, Λ.w514851]
  rw [e₂, pow_add, pow_add, pow_mul, pow_mul]
  ring

theorem w776245 {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).v892529 p = 𝔟.v892529 (Λ.φ p.1, Λ.φ p.2) := by
  refine w260732 ?_ (le_of_eq (by rw [w657597.w453610 _ hp, w657597.w453610 _ (w909904 Λ hp), w338522]))
  refine iSup_le fun e => ?_
  rw [show (𝔟.pull Λ).b e = _ from w020657 𝔟.b e]
  refine w847935 (w446253 Λ.q_pos e) fun r => ?_
  rw [w810267]
  exact (v747052.Sub.w605169 _ _ _).trans (le_iSup_of_le _ le_rfl)

theorem w795667 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : w881701 g i ^ Λ.q = expand K Λ.q (w881701 (g.map Λ.φ) i) := by
  simpa [w881701] using w768673 Λ _ _

theorem w817253 (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * w741098 g (Λ.q * m)).submatrix (v498322 n r') (v498322 _ r) =
      (w881701 g 0 ^ (r : ℕ) * w881701 g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (v725453 Λ.q r' n) (v725453 Λ.q r (Λ.q * m)) * w741098 (g.map Λ.φ) (v725453 Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  have hL : v725453 Λ.q r (Λ.q * m) = m := w595774 r.2 m
  have w795580 : (w881701 g 0 ^ (r : ℕ) * w881701 g 1 ^ (Λ.q - 1 - r)).natDegree < Λ.q := by
    refine (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ (w949625 ..))
      (natDegree_pow_le_of_le _ (w949625 ..))).trans_lt ?_
    have := r.2
    omega
  have hf : ∀ j : Fin (v725453 Λ.q r (Λ.q * m)),
      w881701 g 0 ^ (Λ.q * (j : ℕ) + r) * w881701 g 1 ^ (Λ.q * m - 1 - (Λ.q * j + r)) =
        (w881701 g 0 ^ (r : ℕ) * w881701 g 1 ^ (Λ.q - 1 - r)) * expand K Λ.q
          (w881701 (g.map Λ.φ) 0 ^ (j : ℕ) * w881701 (g.map Λ.φ) 1 ^ (v725453 Λ.q r (Λ.q * m) - 1 - j)) := by
    intro j
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (j.2.trans_eq hL)
    have hm := congrArg (Λ.q * ·) hk
    have := r.2
    simp only [Nat.mul_add, Nat.mul_one] at hm
    have e₁ : Λ.q * m - 1 - (Λ.q * j + r) = (Λ.q - 1 - r) + Λ.q * k := by omega
    have e₂ : v725453 Λ.q r (Λ.q * m) - 1 - j = k := by omega
    simp only [_root_.map_mul, _root_.map_pow, ← w795667]
    rw [e₁, e₂, pow_add, pow_add, ← pow_mul, ← pow_mul]
    ring
  rw [w312428, w312428]
  exact w605939 w795580 hf n r'

theorem w144339 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).w324956 g n = w889322.pull Λ.q (𝔟.w324956 (g.map Λ.φ)) n := by
  have w801912 : (g.map Λ.φ).det ≠ 0 := (RingEquiv.map_det Λ.φ g).symm.trans_ne ((_root_.map_ne_zero _).2 hg)
  have hinv : (g.map Λ.φ)⁻¹ = g⁻¹.map Λ.φ := Matrix.inv_eq_left_inv <| by
    simp [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg)]
  refine w260732 ?_ (le_of_eq ?_)
  · rw [w020657]
    refine iSup_le fun e => ?_
    refine le_trans (w245287 (w667821 (𝔟.pull Λ) hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)) ?_
    change (((𝔟.pull Λ).b (Λ.q * e)).v663963 (w741098 g (Λ.q * e))).map (trunc K n (Λ.q * e)) ≤ _
    rw [w093721 hg, v747052.Sub.v708928, show (𝔟.pull Λ).b (Λ.q * e) = _ from w020657 𝔟.b _]
    refine w847935 (w446253 Λ.q_pos _) fun r => ?_
    refine w412472 (v498322 n) fun r' => ?_
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, w817253]
    refine (v747052.Sub.w605169 _ _ _).trans (le_iSup_of_le (v725453 Λ.q r (Λ.q * e)) (le_of_eq ?_))
    rw [w093721 w801912, v747052.Sub.v708928, hinv]
  · rw [w872393 Λ.q_pos, w476950 _ hg, w338522]
    simp only [w476950 𝔟 w801912, ← Finset.sum_mul, ← Nat.cast_sum, w186403 Λ.q_pos]

theorem w461347 (s : OnePoint K) : w004295 (Λ.up 1 s) = (w004295 s).map Λ.φ := by
  induction s using OnePoint.rec <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [w004295, w143928.up]

end w042289
end w904492
end w357961
