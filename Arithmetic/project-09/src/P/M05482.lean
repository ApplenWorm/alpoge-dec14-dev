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
  rw [w881701, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_ite, mul_zero]

private theorem w312428 (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * w741098 u e = v394629 u q e * trunc K q e := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨i, i.2.trans_le h⟩
    (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'.symm), zero_mul]) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'), mul_zero]) (by simp)]
    simp [trunc, w741098, v394629]
  · rw [Finset.sum_eq_zero fun k _ => by
      rw [trunc, ite_eq_right fun e' : (k : ℕ) = j => hj (e' ▸ k.2), mul_zero]]
    rw [w741098, w730004 hu, ite_eq_right (by have := i.2; simp only; omega), mul_zero]

private theorem w662757 (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (v394629 u q e).det ≠ 0 := by
  rw [Matrix.det_fin_two, hu, zero_mul, sub_zero] at hd
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => by
    rw [v394629, w730004 hu, ite_eq_right (not_le.2 (show (i : ℕ) < j from hij))]]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [v394629, w730004 hu, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]
  simpa [w881701] using ⟨fun h => absurd h (left_ne_zero_of_mul hd), fun h => absurd h (right_ne_zero_of_mul hd)⟩

private theorem w957710 (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (w264436 fun i : Fin q => X i).map (v394629 u q e) ≤ w264436 fun i : Fin q => X i := by
  rintro _ ⟨x, hx, rfl⟩
  refine (w380618 _ _).2 fun i => ?_
  have sum : (fun _ : Unit => v089970 M.W (v394629 u q e) x i) = ∑ j, v394629 u q e i j • fun _ : Unit => x j := by
    funext _
    simp [w830422]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : (j : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hj ((w380618 _ _).1 hx j))
  · rw [v394629, w730004 hu, ite_eq_right hj, zero_smul]
    exact Submodule.zero_mem _

private theorem w249313 (𝔟 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.w545655 (u * g) q X ≤ 𝔟.w545655 g q X := by
  have hg' : (u * g).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd hg
  have mono := 𝔟.w668166 hg' q
  rw [w657597.w545655, inf_comm, w657597.w324956, w694147.w140345 mono.directed_le]
  refine (w694147.w377091 (monotone_const.inf mono).directed_le).2 ?_
  rintro _ ⟨e, rfl⟩
  refine (w919496.w472769 (inf_le_inf_left _ (mono (le_max_left e q)))).trans ?_
  have ker : v747052.Sub.v663963 (M := M.tov747052) (v394629 u q (max e q)) ⊥ = ⊥ :=
    v751309 (Matrix.nonsing_inv_mul _ (w662757 hu hd q _).isUnit)
  rw [w322504.w230914, ← w322504.w669972 ker, w657597.w545655, inf_comm (𝔟.w324956 g q)]
  refine w919496.w472769 ((v101918 _ _ _).trans (inf_le_inf (w957710 hu q _ hX) ?_))
  refine le_iSup_of_le (max e q) ?_
  rw [Sub.v708928, ← w312428 hu (le_max_right e q), ← Sub.v708928, w582074, ← Sub.v915491]
  exact Sub.v146988 _ (v142627 _ _)

private theorem w207381 (𝔟 : w657597 M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.w545655 g' q X ≤ 𝔟.w545655 g q X := by
  have e : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  have hd : (g' * g⁻¹).det ≠ 0 := fun h0 => hg' (by rw [e, Matrix.det_mul, h0, zero_mul])
  rw [e]
  exact w249313 𝔟 hg hu hd q hX

theorem w657597.w770731 (𝔟 : w657597 M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.w545655 g' q X = 𝔟.w545655 g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by rw [h, zero_smul, Pi.zero_apply])
  exact le_antisymm (w207381 𝔟 hg hg' h q hX)
    (w207381 𝔟 hg' hg (a := a⁻¹) (by rw [h, inv_smul_smul₀ ha]) q hX)
end w230929

theorem w910517 {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (w264436 A) = w264436 (M := N) fun j => φ.app Unit (A j) := by
  simp only [w264436, ← Finset.inf_univ_eq_iInf, φ.w801567]
  exact congrArg _ (funext fun j => φ.w884161 _ _)

theorem w657597.w685026 (𝔟 : w657597 M) {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).w545655 g q (fun i => φ.app Unit (X i)) = 𝔟.w545655 g q X := by
  rw [w657597.w545655, w657597.w545655, 𝔟.w531692 φ hφ, ← w910517 φ fun i : Fin q => X i, ← φ.w102243, w524309 φ hφ]

private theorem w829730 {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m :=
  (Nat.add_lt_add_left r.2 _).trans_le (Nat.mul_le_mul_left p j.2)

private theorem w289756 {p m : ℕ} (a : w889322 M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, w829730 j r⟩) ∈ (a m).1 := by
  rw [w889322.pull, w322504.w487361]
  refine forall_congr' fun r => ?_
  have count : (p * m + p - 1 - r) / p = m := by
    have := r.2
    rw [show p * m + p - 1 - r = p - 1 - r + p * m by omega, Nat.add_mul_div_left _ _ r.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have cast : ∀ k (hk : k = m) (t : Matrix (Fin k) (Fin (p * m)) K),
      (∀ j i, t j i = if (i : ℕ) = p * j + r then 1 else 0) →
      (v089970 M.W t x ∈ (a k).1 ↔ (fun j : Fin m => x ⟨p * j + r, w829730 j r⟩) ∈ (a m).1) := by
    rintro k rfl t ht
    rw [w216599 (fun j => ⟨p * j + r, w829730 j r⟩) t (fun j => by simp [ht])
      fun j i hi => by rw [ht, ite_eq_right fun e => hi (Fin.ext e)]]
  exact cast _ count _ fun _ _ => rfl

theorem w657597.w496799 (𝔟 : w657597 M) (Λ : w143928 K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).w545655 (w004295 s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.w545655 (w004295 (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  let e : Fin m × Fin Λ.q ≃ Fin (Λ.q * m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  have he : ∀ j r, e (j, r) = ⟨Λ.q * j + r, w829730 j r⟩ := fun j r => Fin.ext (by simp [e, add_comm])
  simp only [w657597.w545655]
  rw [← w322504.w476142, ← w322504.w423731 e, 𝔟.w144339]
  congr 1
  refine w998530 fun x => ?_
  rw [w336600, Sub.v089462]
  simp only [Sub.v695908, w289756, w380618, Function.comp_apply, he, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => h ⟨_, w829730 j r⟩, fun h i => ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  rw [he]
  exact h r j

end w904492
end w357961
