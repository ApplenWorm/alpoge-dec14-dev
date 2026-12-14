import P.M16505
import P.M79689
import P.M02868

section

noncomputable section

namespace w403962.w278415

open w357961.w560388.w846893 MvPolynomial w403962.w846893
open w357961.w080701 (w702044)

section Factors

variable {K : Type} [Field K] {d r : ℕ}

private def w540746 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) :
    MvPolynomial (w439130.v896959.v574918 r × Fin d) K :=
  if j ≤ (i : ℕ) then w298893 K d r h i else w026800 K d r κ δ i

private theorem w303584 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    w249105 K d r h κ δ j = ∏ i, w540746 (r := r) h κ δ j i := by
  simp only [w249105, w540746, Finset.prod_ite, not_le]

private theorem w573227 (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ}
    (hj : j < d) :
    w249105 K d r h κ δ j = w298893 K d r h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, w540746 (r := r) h κ δ j i ∧
      w249105 K d r h κ δ (j + 1) = w026800 K d r κ δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, w540746 (r := r) h κ δ j i := by
  simp only [w303584]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  refine ⟨by simp [w540746], ?_⟩
  congr 1
  · simp [w540746]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have w713276 : (i : ℕ) ≠ j := fun e ↦ (Finset.mem_erase.1 hi).1 (Fin.ext e)
  simp only [w540746]
  split_ifs <;> first | rfl | omega

private theorem w639473 (s : Finset (Fin d)) (y : w439130.v896959.v574918 r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (w439130.v896959.v574918 r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ (totalDegree_X _).le).trans ?_
  simpa using s.card_le_univ

private theorem w140188 (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) : (w298893 K d r h i).totalDegree ≤ δ := by
  have H : (w298893 K d r h i).IsHomogeneous (1 * δ) := by
    rw [w298893, aeval_def]
    refine hh.eval₂ _ _ (fun c ↦ isHomogeneous_C _ c) fun k ↦ ?_
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

private theorem w510384 (κ δ : ℕ) (i : Fin d) :
    (w026800 K d r κ δ i).totalDegree ≤
      δ + w687989 d κ i + w687989 d κ i * d := by
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
    (add_le_add ?_ ?_)) ?_) <;> refine (totalDegree_pow _ _).trans ?_
  · simp
  · simp
  · exact Nat.mul_le_mul_left _ (w639473 _ _)

end Factors

private theorem w488156 {ι : Type} {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K]
    (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) : w199037 p dep K f ∈ w271546 p dep K 1 N := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha ↦
    w282860 (w811878 h0 (isHomogeneous_monomial _ rfl)) ?_
  exact_mod_cast (le_totalDegree ha).trans hf

private theorem w692551 {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : w439130.v896959.w354531 d κ i ≤
    w439130.v896959.w354531 d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

private theorem w267133 {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ)
    {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * w439130.v896959.w354531 d κ j) + w439130.v896959.w354531 d κ (j + 1) * d + 3 * w439130.v896959.w354531 d κ (j +
        1) + κ ≤
      w439130.v896959.w500368 d r s l m κ / 2 := by
  have hG : w439130.v896959.w354531 d κ (j + 1) = 8 * d * w439130.v896959.w354531 d κ j := by unfold w439130.v896959.w354531; ring
  have hκ : κ + 1 ≤ w439130.v896959.w354531 d κ j := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have w112245 : 8 * d * (κ + 1) ≤ w439130.v896959.w354531 d κ (j + 1) := hG ▸ Nat.mul_le_mul_left _ hκ
  have w382075 := Nat.mul_le_mul_left (50 * d) (w692551 hd κ (show j + 1 ≤ d + 1 by omega))
  have w976842 : 50 * d * w439130.v896959.w354531 d κ (d + 1) ≤ w439130.v896959.w500368 d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num), w439130.v896959.w500368]
    calc 50 * d * w439130.v896959.w354531 d κ (d + 1) * 2 = 100 * d * 1 * w439130.v896959.w354531 d κ (d + 1) := by ring
      _ ≤ 100 * d * r ^ 4 * (w439130.v896959.w355979 m * (l + s + 1) + w439130.v896959.w354531 d κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))) (Nat.le_add_left                      _ _)
  have ha : (d + 1) * w439130.v896959.w354531 d κ j ≤ w439130.v896959.w354531 d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : w439130.v896959.w354531 d κ (j + 1) ≤ d * w439130.v896959.w354531 d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  nlinarith

theorem w390756 (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : w439130.v896959.w500368 d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (w702044 p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (j : ℕ) (hj : j < d) :
    w199037 p (w463384 d r m) _ (w249105 (w702044 p) d r h κ δ (j + 1)) ∈
      (Submodule.span (w702044 p)
          {(∏ i, w199037 p (w463384 d r m) _ (X (w439130.v896959.v574918.c, i))) ^ w439130.v896959.w354531 d κ (j +
              1)} ⊔
              w873457 p (w702044 p) d r m k ⊔
        Submodule.span (w702044 p)
          {w199037 p (w463384 d r m) _ (w249105 (w702044 p) d r h κ δ j)}) *
      w271546 p (w463384 d r m) _ 1 ((w439130.v896959.w500368 d r s l m κ / 2 : ℕ) : ℝ) := by
  have hB := w267133 hd hr s l m κ hj
  obtain ⟨w504469, w738640⟩ := w573227 (r := r) h κ δ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    w082644 (w702044 p) d r h δ (w439130.v896959.w354531 d κ (j + 1)) ⟨j, hj⟩ h0 hh
  set i₀ : Fin d := ⟨j, hj⟩
  set G := w439130.v896959.w354531 d κ (j + 1)
  set R := ∏ i ∈ Finset.univ.erase i₀, w540746 (K := w702044 p) (r := r) h κ δ j i
  set C := (∏ i ∈ Finset.univ.erase i₀, (X (w439130.v896959.v574918.c, i) : MvPolynomial (w439130.v896959.v574918 r ×
      Fin d) (w702044 p))) ^ G
  have w344235 :
      (X (w439130.v896959.v574918.c, i₀) : MvPolynomial (w439130.v896959.v574918 r × Fin d) (w702044 p)) ^ G * C = (∏ i, X
          (w439130.v896959.v574918.c, i)) ^ G := by
    rw [← mul_pow, Finset.mul_prod_erase Finset.univ
        (fun i ↦ X (w439130.v896959.v574918.c, i)) (Finset.mem_univ i₀)]
  have key : w249105 (w702044 p) d r h κ δ (j + 1) =
      w249105 (w702044 p) d r h κ δ j * (C * Q₁) + (∏ i, X (w439130.v896959.v574918.c, i)) ^ G * (R * Q₂) +
        w906087 (w702044 p) d r 4 i₀ * (R * C * Q₃) + w906087 (w702044 p) d r 5 i₀ * (R * C * Q₄) := by
    have hm : w026800 (w702044 p) d r κ δ i₀ = X (w439130.v896959.v574918.c, i₀) ^ δ * X
        (w439130.v896959.v574918.m, i₀) ^ G * C := rfl
    rw [w738640, w504469, hm, hE, ← w344235]
    ring
  have w578897 : 1 ≤ k := by have := (w673071 s l m κ d r hd hr).1; omega
  have hrel (t : Fin 7) : w199037 p (w463384 d r m) _ (w906087 (w702044 p) d r t i₀) ∈
      w873457 p (w702044 p) d r m k := by
    have := w345415 p d r m k i₀
      (Submodule.mem_map_of_mem (w016003 p r m k t w578897))
    rwa [AlgHom.toLinearMap_apply, w224726] at this
  have w174877 (i : Fin d) :
      (w540746 (K := w702044 p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * w439130.v896959.w354531 d κ j :=
          by
    unfold w540746
    split_ifs with hji
    · exact (w140188 h hh i).trans (by omega)
    · refine (w510384 κ δ i).trans ?_
      have := w692551 hd κ (show (i : ℕ) + 1 ≤ j by omega)
      have := Nat.mul_le_mul_right d this
      unfold w687989
      nlinarith
  have hR : R.totalDegree ≤ d * (κ + (d + 1) * w439130.v896959.w354531 d κ j) := by
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ w174877 i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hC : C.totalDegree ≤ G * d := (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (w639473 _ _))
  have hD (y : MvPolynomial (w439130.v896959.v574918 r × Fin d) (w702044 p)) (hy : y.totalDegree ≤ w439130.v896959.w500368 d
      r s l m κ / 2) :
      w199037 p (w463384 d r m) _ y ∈
        w271546 p (w463384 d r m) _ 1 ((w439130.v896959.w500368 d r s l m κ / 2 : ℕ) : ℝ) :=
    w488156 (fun _ ↦ Nat.succ_pos m) y hy
  have w911481 := totalDegree_mul R C
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;>
    refine Submodule.mul_mem_mul ?_ (hD _ ((totalDegree_mul _ _).trans (by omega)))
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · rw [map_pow, map_prod]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))

end w403962.w278415
