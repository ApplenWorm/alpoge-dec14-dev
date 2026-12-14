module
public import P.M41642
public import P.M64423
public import P.M56262

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace w357961.w080701.w755553
open w904492
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]

private theorem w902962 (c : K) (p : K[X]) : c • w455305 p = w455305 (c • p) :=
  (map_smul (IsScalarTower.toAlgHom K K[X] (RatFunc K)) c p).symm
private theorem w132791 {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ r : Fin e, f.coeff r • w455305 (X ^ (r : ℕ)) = w455305 f := by
  rw [sum_fin (fun i a => a • w455305 (X ^ i)) (by simp) hf, Polynomial.sum]
  simp only [w902962, smul_X_eq_monomial, ← map_sum]
  exact congrArg w455305 (sum_monomial_eq f)
variable (K) in
def v602423 (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (w455305 (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem w015062 (e : ℕ) (x : Fin e → W) : v602423 K e x = ∑ i : Fin e, w455305 (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp [v602423]

theorem w854370 {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    v602423 K e (v089970 W t x) = ∑ j, w455305 (f j) ⊗ₜ x j := by
  simp only [w015062, w830422, tmul_sum, tmul_smul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hd | h0
  · simp only [smul_tmul', ← sum_tmul, w132791 hd]
  · simp [h0]

theorem w497324 {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    v602423 K e' (v089970 W (w165934 q e e') x) = w455305 q • v602423 K e x := by
  rw [w854370 (fun j : Fin e => q * X ^ (j : ℕ)) (w165934 q e e') (fun _ _ => rfl) x
    fun j => Or.inl (v522024.w069733 le_rfl (v522024.w400986 j.2) h), w015062, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem w340663 (c : K) (e : ℕ) (u : Fin e → W) :
    v602423 K e (v089970 W (w741098 (w004295 (c : OnePoint K)) e) u) = ∑ j : Fin e, w455305 ((X - C c) ^ (j : ℕ)) ⊗ₜ u j :=
  w854370 _ _ (fun r j => by simp [w741098, w004295, w881701, sub_eq_add_neg]) u
    fun j => Or.inl (v522024.w570408 (by simp))

theorem w715161 (c : K) (e : ℕ) (x : Fin e → W) : w559344 c (v602423 K e x) (v089970 W (w781849 (c, 1) e) x ()) := by
  rw [w015062, w830422]
  exact w202111 _ fun i _ => by simpa [w781849] using w940465 c (X ^ (i : ℕ)) (x i)

theorem w661571 {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (w455305 q)⁻¹) • v602423 K e' y ∈ w882759 OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, v602423 K e x = v602423 K e' y := by
  have hy : ∀ i : Fin e', e ≤ (i : ℕ) → y i = 0 := fun i hi => by
    refine (Module.forall_dual_apply_eq_zero_iff K (y i)).1 fun φ => ?_
    have hc : (∑ j : Fin e', φ (y j) • (X : K[X]) ^ (j : ℕ)).coeff i = φ (y i) := by
      simp [finsetSum_coeff, coeff_X_pow, Fin.val_inj]
    rcases eq_or_ne (∑ j : Fin e', φ (y j) • (X : K[X]) ^ (j : ℕ)) 0 with h0 | h0
    · rw [← hc, h0, coeff_zero]
    have hm := w169297 φ h
    rw [LinearMap.map_smul, w015062, w169741, smul_eq_mul, mul_assoc, ← div_eq_inv_mul,
      w590698 c h0 hq] at hm
    exact hc ▸ coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨v089970 W (w904492.trunc K e e') y, ?_⟩
  rw [w854370 (fun j : Fin e' => X ^ (j : ℕ)) (w904492.trunc K e e') (fun r j => (coeff_X_pow _ _).symm) y
    fun j => (lt_or_ge (j : ℕ) e).imp v522024.w400986 (hy j), w015062]
end Module

variable {M : w322504.{0} K} {a : w889322 M}

def w711096 (a : w889322 M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = v602423 K e y

theorem w711096.v585152 (h : a.v813164) {w w'} (hw : w711096 a w) (hw' : w711096 a w') (q q' : K[X]) :
    w711096 a (w455305 q • w + w455305 q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have h1 : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have h2 : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  refine ⟨_, _, add_mem (v522024.w386701 h h1 (Submodule.mem_map_of_mem hy))
    (v522024.w386701 h h2 (Submodule.mem_map_of_mem hy')), ?_⟩
  rw [map_add, w497324 h1, w497324 h2]

theorem w711096.w228408 (h : a.v795985) {c : K} {w} (hw : w ∈ w882759 (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : w711096 a (w317477 c • w)) : w711096 a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have h0 : v089970 M.W (w781849 (c, 1) e) y = 0 := by
    funext u; cases u
    exact ((he ▸ w736080 hw).v633342 (w715161 c e y)).symm
  cases e with
  | zero =>
    refine ⟨0, y, hy, smul_right_injective _ (w180051 c) ?_⟩
    simp [he, w015062]
  | succ e =>
    have hk : y ∈ (v747052.Sub.v663963 (M := M.tov747052) (w781849 (c, 1) (e + 1)) ⊥).1 :=
      Submodule.mem_comap.2 ((Submodule.mem_bot K).2 h0)
    rw [w599708 (by simp) e] at hk
    obtain ⟨z, -, hz⟩ := hk
    dsimp only at hz
    have hl : (C 1 * X + C (-c) : K[X]) = X - C c := by simp [sub_eq_add_neg]
    refine ⟨e, z, ?_, ?_⟩
    · rw [← h 1 (-c) e (by simp)]
      exact Submodule.mem_comap.2 (hz ▸ hy)
    · refine smul_right_injective _ (w180051 c) ?_
      show w317477 c • w = w317477 c • v602423 K e z
      rw [he, ← hz, w132857, w497324 (by have := natDegree_linear_le (a := (1 : K)) (b := -c); omega), hl,
        w139101]

theorem w711096.v464556 [IsAlgClosed K] (h : a.v795985) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ w882759 (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : w711096 a (w455305 q • w)) :
    w711096 a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨d, rfl⟩ := natDegree_eq_zero.1 hn
    have hd : d ≠ 0 := by rintro rfl; exact hq C_0
    obtain ⟨e, y, hy, he⟩ := h'
    refine ⟨e, d⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [map_smul, ← he, ← mul_one (C d), ← smul_eq_C_mul, ← w902962, map_one, smul_assoc, one_smul, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (by rw [degree_eq_natDegree hq, hn]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    refine ih hq' (fun c' hc' => hw c' (by simp [hc']))
      (w711096.w228408 h (w771770 (w947661 c q') (hw c (by simp))) ?_) ?_
    · rwa [smul_smul, ← w139101, ← map_mul]
    · rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn; omega

private theorem w711096.w824564 (h : a.v795985) {c : K} {w} (hw : w ∈ w882759 (c : OnePoint K) (⊤ : Submodule K M.W))
    (q : K[X]) (k : ℕ) (h' : w711096 a (w455305 ((X - C c) ^ k * q) • w)) : w711096 a (w455305 q • w) := by
  induction k with
  | zero => simpa using h'
  | succ k ih =>
    refine ih (w711096.w228408 h (w771770 (w947661 c _) hw) ?_)
    rwa [smul_smul, ← w139101, ← map_mul, ← mul_assoc, ← pow_succ']

def clear (h : a.v813164) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ w711096 a (w455305 q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by simp [w015062]⟩
  add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q * q', mul_ne_zero hq hq', ?_⟩
    convert hw.v585152 h hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q * r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.v585152 h hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← w500665 r]
    congr 1; ring

theorem w513030 [IsAlgClosed K] {w : RatFunc K ⊗[K] M.W}
    (hw : ∀ c : K, w ∈ w882759 (c : OnePoint K) (⊤ : Submodule K M.W)) : ∃ e y, w = v602423 K e y := by
  have hc : ∀ u, u ∈ clear (w657597.const (⊤ : M.Sub Unit)).sat.mul := fun u => by
    induction u with
    | tmul r x =>
      have h1 : (1 : RatFunc K) ⊗ₜ x ∈ clear (w657597.const (⊤ : M.Sub Unit)).sat.mul :=
        ⟨1, one_ne_zero, 1, fun _ => x, by rw [w657597.w951173]; exact Submodule.mem_top, by simp [w015062]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r h1
    | add u v hu w573381 => exact add_mem hu w573381
  obtain ⟨q, hq, hI⟩ := hc w
  exact (w711096.v464556 (w657597.const (⊤ : M.Sub Unit)).sat hq (fun c _ => hw c) hI).imp fun e ⟨y, _, he⟩ => ⟨y, he⟩

def v602622 (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem w963079 {A : M.Sub Unit} {x : M.W} : x ∈ v602622 A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem w319274 {A B : M.Sub Unit} (h : A ≤ B) : v602622 A ≤ v602622 B := fun _ hx => (show A.1 ≤ B.1 from h) hx
theorem w876561 {A B : M.Sub Unit} (h : ∀ x ∈ v602622 A, x ∈ v602622 B) : A ≤ B :=
  show A.1 ≤ B.1 from fun y hy => w963079.1 (h (y ()) (w963079.2 hy))

theorem w168149 [IsAlgClosed K] (𝔟 : w657597 M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : w559344 s w x) :
    x ∈ v602622 (𝔟.v892529 (s, 1)) := by
  obtain ⟨q, hq, hI⟩ := hw
  obtain ⟨q₀, hq₀, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  have hs : q₀.eval s ≠ 0 := fun h0 => hnd (dvd_iff_isRoot.2 h0)
  obtain ⟨e, y, hy, he⟩ := w711096.w824564 𝔟.sat (w570167 hx) q₀ _ (hq₀ ▸ hI)
  have w573381 := (he ▸ w178631 q₀ hx).v633342 (w715161 s e y)
  refine w319274 (le_iSup (fun e => (𝔟.b e).map (w781849 (s, 1) e)) e)
    (w963079.2 ⟨(q₀.eval s)⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩)
  funext u; cases u
  rw [map_smul, Pi.smul_apply, ← w573381, smul_smul, inv_mul_cancel₀ hs, one_smul]

end w357961.w080701.w755553
