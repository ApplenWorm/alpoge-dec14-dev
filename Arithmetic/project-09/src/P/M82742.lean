import P.M63488
import P.M54125

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959

section alg
variable {K : Type} [Field K] {d r : ℕ}

def w001061 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) : MvPolynomial (v574918 r × Fin d) K :=
  if j ≤ (i : ℕ) then w368838 K d r h i else w026800 K d r κ δ i

theorem w210617 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    w249105 K d r h κ δ j = ∏ i, w001061 (r := r) h κ δ j i := by
  unfold w249105 w001061
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem w667646 (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ} (hj : j < d) :
    w249105 K d r h κ δ j = w368838 K d r h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, w001061 (r := r) h κ δ j i ∧
    w249105 K d r h κ δ (j + 1) = w026800 K d r κ δ ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, w001061 (r := r) h κ δ j i := by
  constructor
  · rw [w210617, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    simp [w001061]
  · rw [w210617, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [w001061]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have w713276 : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [w001061]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

theorem w288077 (s : Finset (Fin d)) (y : v574918 r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (v574918 r × Fin d) K)).totalDegree ≤ s.card := by
  refine (totalDegree_finset_prod _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem w374127 (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ) (i : Fin d) :
    (w368838 K d r h i).totalDegree ≤ δ := by
  have H : (w368838 K d r h i).IsHomogeneous (1 * δ) := by
    unfold w368838
    rw [aeval_def]
    refine hh.eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

theorem w906258 (κ δ : ℕ) (i : Fin d) :
    (w026800 K d r κ δ i).totalDegree ≤ δ + w666467 d κ i + w666467 d κ i * d := by
  unfold w026800
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((w288077 _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)

end alg

theorem w234772 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    w199037 p dep K f ∈ w271546 p dep K 1 (N : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine w606670.2 fun b hb => ?_
  rw [w423200.1 (w952297 (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem w382193 {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ) {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * w354531 d κ j) + w354531 d κ (j + 1) * d + 3 * w354531 d κ (j + 1) + κ ≤ w500368 d r s l m κ / 2 := by
  have hG : w354531 d κ (j + 1) = 8 * d * w354531 d κ j := by unfold w354531; ring
  have w112245 := w948605 hd κ j
  have hmono := w131521 hd κ (show j + 1 ≤ d + 1 by omega)
  have h1r : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have w976842 : 50 * d * w354531 d κ (d + 1) ≤ w500368 d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have e1 := Nat.mul_le_mul_right (w354531 d κ (d + 1)) (Nat.mul_le_mul_left (100 * d) h1r)
    have e2 : 100 * d * r ^ 4 * w354531 d κ (d + 1) ≤ w500368 d r s l m κ := by
      unfold w500368
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    calc 50 * d * w354531 d κ (d + 1) * 2 = 100 * d * 1 * w354531 d κ (d + 1) := by ring
      _ ≤ _ := e1.trans e2
  have ha : (d + 1) * w354531 d κ j ≤ w354531 d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : w354531 d κ (j + 1) ≤ d * w354531 d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  have w382075 := Nat.mul_le_mul_left (50 * d) hmono
  nlinarith

theorem w653542 : w200596 := by
  intro w831082 w901222 w262360 s l m κ d r k hd hr hl hk p _ hkp h δ w767044 hh hδ j hj
  have hB := w382193 hd hr s l m κ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    w262360 (w357961.w080701.w702044 p) d r h δ (w354531 d κ (j + 1)) ⟨j, hj⟩ w767044 hh
  obtain ⟨w504469, w738640⟩ := w667646 (K := w357961.w080701.w702044 p) (r := r) h κ δ hj
  set i0 : Fin d := ⟨j, hj⟩ with w802658
  set G := w354531 d κ (j + 1) with w281082
  set R := ∏ i ∈ Finset.univ.erase i0, w001061 (K := w357961.w080701.w702044 p) (r := r) h κ δ j i with hR
  set C' := (∏ i' ∈ Finset.univ.erase i0,
    (X (v574918.c, i') : MvPolynomial (v574918 r × Fin d) (w357961.w080701.w702044 p))) ^ G with hC'
  have hmi : w026800 (w357961.w080701.w702044 p) d r κ δ i0 = X (v574918.c, i0) ^ δ * X (v574918.m, i0) ^ G * C' := rfl
  have w344235 : (X (v574918.c, i0) : MvPolynomial (v574918 r × Fin d) (w357961.w080701.w702044 p)) ^ G * C' =
      (∏ i, X (v574918.c, i)) ^ G := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (v574918.c, i) : MvPolynomial (v574918 r × Fin d) (w357961.w080701.w702044 p))) (Finset.mem_univ i0))
  have key : w249105 (w357961.w080701.w702044 p) d r h κ δ (j + 1) =
      w249105 (w357961.w080701.w702044 p) d r h κ δ j * (C' * Q₁) + (∏ i, X (v574918.c, i)) ^ G * (R * Q₂) +
      w889142 (w357961.w080701.w702044 p) d r 4 i0 * (R * C' * Q₃) + w889142 (w357961.w080701.w702044 p) d r 5 i0 * (R * C' * Q₄) := by
    rw [w738640, w504469, hmi, hE, ← w344235]; ring
  have w578897 : 1 ≤ k := by
    have := (w839044 s l m κ hd hr).2.1
    omega
  have hrel : ∀ t : Fin 7, w199037 p (w225893 d r m) _ (w889142 (w357961.w080701.w702044 p) d r t i0) ∈
      w402618 p (w357961.w080701.w702044 p) d r m k := by
    intro t
    have a1 := w831082 p r m k t w578897
    obtain ⟨w747348, w583709, -⟩ := w901222 p d r m k i0
    have a2 := w747348 (Submodule.mem_map_of_mem a1)
    rw [AlgHom.toLinearMap_apply, w583709] at a2
    exact a2
  have w174877 : ∀ i : Fin d, (w001061 (K := w357961.w080701.w702044 p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * w354531 d κ j := by
    intro i
    unfold w001061
    split_ifs with hji
    · exact (w374127 h hh i).trans (by omega)
    · refine (w906258 κ δ i).trans ?_
      have : w666467 d κ i ≤ w354531 d κ j := w131521 hd κ (by omega)
      have := Nat.mul_le_mul_right d this
      unfold w666467 at *
      nlinarith
  have w528665 : R.totalDegree ≤ d * (κ + (d + 1) * w354531 d κ j) := by
    refine (totalDegree_finset_prod _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => w174877 i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have w742565 : C'.totalDegree ≤ G * d := by
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((w288077 _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)
  have h0 : ∀ l : v574918 r × Fin d, 1 ≤ w225893 d r m l := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (v574918 r × Fin d) (w357961.w080701.w702044 p),
      y.totalDegree ≤ w500368 d r s l m κ / 2 →
      w199037 p (w225893 d r m) _ y ∈ w271546 p (w225893 d r m) _ 1 ((w500368 d r s l m κ / 2 : ℕ) : ℝ) :=
    fun y hy => w234772 h0 y hy
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · exact (totalDegree_mul _ _).trans (by omega)
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · have e1 := totalDegree_mul (R * C') Q₃
    have e2 := totalDegree_mul R C'
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))
  · have e1 := totalDegree_mul (R * C') Q₄
    have e2 := totalDegree_mul R C'
    omega

end w439130.A
