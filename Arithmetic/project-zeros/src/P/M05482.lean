module
public import P.M98531

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}
open v747052 v747052.Sub

section w230929
variable {u : Matrix (Fin 2) (Fin 2) K}

private def v394629 (u : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin q) K := fun i j =>
  (w881701 u 0 ^ (j : ℕ) * w881701 u 1 ^ (e - 1 - j)).coeff i

private theorem w730004 (hu : u 0 1 = 0) (i j n : ℕ) : (w881701 u 0 ^ j * w881701 u 1 ^ n).coeff i =
    if j ≤ i then u 0 0 ^ j * (w881701 u 1 ^ n).coeff (i - j) else 0 := by
  rw [show w881701 u 0 ^ j = C (u 0 0 ^ j) * X ^ j by simp [w881701, hu, mul_pow], mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem w312428 (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * w741098 u e = v394629 u q e * trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc, boole_mul, mul_boole]
  rw [Finset.sum_eq_single ⟨i, i.2.trans_le h⟩ (by grind) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (by grind) (by simp)]
    simp [w741098, v394629]
  · rw [Finset.sum_eq_zero (by grind)]
    simp only [w741098, w730004 hu, ite_eq_right_iff]
    omega

private theorem w662757 (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (v394629 u q e).det ≠ 0 := by
  obtain ⟨w783849, w206190⟩ : u 0 0 ≠ 0 ∧ u 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, hu] using hd
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    simp [v394629, w730004 hu, coeff_zero_eq_eval_zero]
    simp [w881701, w783849, w206190]
  · intro i j hij
    simp only [v394629, w730004 hu, ite_eq_right_iff]
    exact fun h' => absurd h' (not_le.2 hij)

private theorem w957710 (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (w264436 fun i : Fin q => X i).map (v394629 u q e) ≤ w264436 fun i : Fin q => X i := by
  refine v747052.Sub.v186788.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  rw [w380618] at hx ⊢
  intro i
  simp only [w830422, ← Finset.sum_fn]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : (k : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hk (hx k))
  · simp [v394629, w730004 hu, hk]
    exact Submodule.zero_mem _

private theorem w249313 (𝔟 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.w545655 (u * g) q X ≤ 𝔟.w545655 g q X := by
  classical
  have w046248 : (u * g).det ≠ 0 := by simp [hd, hg]
  set D : M.Sub (Fin q) := w264436 fun i : Fin q => X i
  set A : ℕ → M.Sub (Fin q) := fun e => ((𝔟.b e).v663963 (w741098 (u * g) e)).map (trunc K q e)
  have hA : Monotone A := 𝔟.w668166 w046248 q
  set F : ℕ → M.Sub (Fin q) := fun e => D ⊓ A e
  have hF : Monotone F := fun a b h => inf_le_inf_left D (hA h)
  have w700477 : ∀ e, w322504.w553964 (F e) ≤ 𝔟.w545655 g q X := fun e => by
    refine (w322504.w367611.monotone (hF (Nat.le_add_right e q))).trans ?_
    rw [← w322504.w669972 (v747052.Sub.v751309 (Matrix.nonsing_inv_mul _ (w662757 hu hd q (e + q)).isUnit))]
    refine w322504.w367611.monotone ((v747052.Sub.v101918 _ _ _).trans ?_)
    refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans (w957710 hu q _ hX))
    simp only [A, v747052.Sub.v708928, w582074, ← v747052.Sub.v915491]
    rw [← w312428 hu (Nat.le_add_left q e), ← v747052.Sub.v708928]
    exact (v747052.Sub.v146988 _ (v747052.Sub.v142627 _ _)).trans (le_iSup_of_le (e + q) le_rfl)
  obtain ⟨b, hb, hlim⟩ := w322504.w892116 F hF ⟨_, Set.forall_mem_range.2 w700477⟩
  rw [w657597.w545655, inf_comm]
  erw [w694147.w140345 hA.directed_le D]
  exact (w322504.w367611.monotone (iSup_le hb)).trans (le_of_tendsto' hlim w700477)

private theorem w207381 (𝔟 : w657597 M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.w545655 g' q X ≤ 𝔟.w545655 g q X := by
  have hgu : IsUnit g.det := hg.isUnit
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    simp only [Matrix.mul_apply, h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv g hgu]; simp
  simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul g hgu] using w249313 𝔟 hg hu (by simp [hg, hg']) q hX

theorem w657597.w770731 (𝔟 : w657597 M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.w545655 g' q X = 𝔟.w545655 g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1] at hg'
  refine le_antisymm (w207381 𝔟 hg hg' h q hX) (w207381 𝔟 hg' hg (a := a⁻¹) ?_ q hX)
  simp [h, smul_smul, ha]
end w230929

theorem w910517 {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (w264436 A) = w264436 (M := N) fun j => φ.app Unit (A j) := by
  simp only [w264436, ← Finset.inf_univ_eq_iInf, v747052.Hom.w801567]
  congr 1; funext j; exact φ.w884161 _ _

theorem w657597.w685026 (𝔟 : w657597 M) {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).w545655 g q (fun i => φ.app Unit (X i)) = 𝔟.w545655 g q X := by
  simp only [w657597.w545655, w657597.w531692 𝔟 φ hφ, ← w910517 φ fun i : Fin q => X i, ← v747052.Hom.w102243]
  exact w524309 φ hφ _ _

private theorem w829730 {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m := by
  nlinarith [j.2, r.2]

private theorem w289756 {p m : ℕ} (a : w889322 M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, w829730 j r⟩) ∈ (a m).1 := by
  simp only [w889322.pull, w322504.w487361, v747052.Sub.v205885]
  refine forall_congr' fun r => ?_
  have hn : (p * m + p - 1 - r) / p = m := by
    exact Nat.div_eq_of_lt_le (by grind) (by grind)
  have hact : v089970 M.W (v918387 K p r (p * m)) x =
      (fun j : Fin m => x ⟨p * j + r, w829730 j r⟩) ∘ Fin.cast hn := by
    funext j
    rw [w830422, Finset.sum_eq_single ⟨p * (Fin.cast hn j) + r, w829730 _ r⟩]
    · simp [v918387]
    · intro i _ hi
      simp only [v918387, ite_smul, one_smul, zero_smul, ite_eq_right_iff]
      grind
    · simp
  rw [hact]
  clear hact
  generalize (p * m + p - 1 - r) / p = n at hn ⊢
  subst hn
  rfl

theorem w657597.w496799 (𝔟 : w657597 M) (Λ : w143928 K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).w545655 (w004295 s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.w545655 (w004295 (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  set q := Λ.q
  set J := 𝔟.w324956 (w004295 (Λ.up 1 s))
  let e : Fin m × Fin q ≃ Fin (q * m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm m q))
  have he : ∀ y : Fin m × Fin q, ((e y : Fin (q * m)) : ℕ) = q * y.1 + y.2 := fun y => by
    simp [e, finProdFinEquiv_apply_val, add_comm]
  have hS : v747052.Sub.v663963 (w996693 K e.symm) (w889322.pull q J (q * m) ⊓ w264436 fun i : Fin (q * m) => X i) =
      v747052.Sub.v361912 fun r : Fin q => J m ⊓ w264436 fun j : Fin m => X (q * j + r) := by
    ext y
    simp only [v747052.Sub.w336600, v747052.Sub.v105341, Submodule.mem_inf, v747052.Sub.v089462, w289756, w380618,
      Function.comp_apply]
    have hy : ∀ (j : Fin m) (r : Fin q) (h), y (e.symm ⟨q * j + r, h⟩) = y (j, r) := fun j r h => by
      congr 1; rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [he])
    simp only [hy]
    rw [forall_and, ← e.forall_congr_right]
    simp [he, forall_comm (α := Fin m)]
  simp only [w657597.w545655, w657597.w144339]
  rw [← w322504.w423731 e.symm, hS, w322504.w476142]

end w904492
end w357961
