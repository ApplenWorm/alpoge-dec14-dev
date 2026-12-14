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
variable (K) in
def v602423 (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (w455305 (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem w015062 (e : ℕ) (x : Fin e → W) : v602423 K e x = ∑ i : Fin e, w455305 (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp only [v602423, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, mk_apply]

theorem w854370 {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    v602423 K e (v089970 W t x) = ∑ j, w455305 (f j) ⊗ₜ x j := by
  simp only [w015062, w830422, tmul_sum, ← smul_tmul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hj | hj
  · rw [← sum_tmul]
    congr 1
    conv_rhs => rw [← (f j).sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) hj, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]
  · simp [hj]

theorem w497324 {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    v602423 K e' (v089970 W (w165934 q e e') x) = w455305 q • v602423 K e x := by
  rw [w854370 (fun i : Fin e => q * X ^ (i : ℕ)) (w165934 q e e') (fun _ _ => rfl) x
    fun j => .inl (v522024.w069733 le_rfl (v522024.w400986 j.2) h), w015062, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem w340663 (c : K) (e : ℕ) (u : Fin e → W) :
    v602423 K e (v089970 W (w741098 (w004295 (c : OnePoint K)) e) u) = ∑ j : Fin e, w455305 ((X - C c) ^ (j : ℕ)) ⊗ₜ u j := by
  refine w854370 _ _ (fun r j => ?_) u fun j => .inl (v522024.w570408 (by simp [natDegree_pow]))
  simp [w741098, w881701, w004295, sub_eq_add_neg]

theorem w715161 (c : K) (e : ℕ) (x : Fin e → W) : w559344 c (v602423 K e x) (v089970 W (w781849 (c, 1) e) x ()) := by
  rw [w015062, w830422]
  exact w202111 _ fun i _ => by simpa [w781849] using w940465 c (X ^ (i : ℕ)) (x i)

theorem w661571 {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (w455305 q)⁻¹) • v602423 K e' y ∈ w882759 OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, v602423 K e x = v602423 K e' y := by
  refine ⟨v089970 W (w165934 (1 : K[X]) e' e) y, ?_⟩
  rw [w854370 (fun j : Fin e' => (X : K[X]) ^ (j : ℕ)) (w165934 1 e' e) (fun _ _ => by simp [w165934]) y, w015062]
  intro j
  refine (lt_or_ge (j : ℕ) e).imp v522024.w400986 fun hj => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have hφ := w169297 φ h
  rw [map_smul, w015062, w169741, smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv] at hφ
  set p := ∑ i : Fin e', φ (y i) • (X ^ (i : ℕ) : K[X]) with hp
  have hc : p.coeff j = φ (y j) := by simp [hp, finsetSum_coeff, coeff_X_pow, Fin.val_inj]
  rw [← hc]
  rcases eq_or_ne p 0 with h₀ | h₀
  · simp [h₀]
  · have := (w590698 c h₀ hq).1 hφ
    exact coeff_eq_zero_of_natDegree_lt (by omega)
end Module

variable {M : w322504.{0} K} {a : w889322 M}

def w711096 (a : w889322 M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = v602423 K e y

theorem w711096.v585152 (h : a.v813164) {w w'} (hw : w711096 a w) (hw' : w711096 a w') (q q' : K[X]) :
    w711096 a (w455305 q • w + w455305 q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have he : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have w681963 : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  exact ⟨_, _, add_mem (v522024.w386701 h he ⟨y, hy, rfl⟩) (v522024.w386701 h w681963 ⟨y', hy', rfl⟩),
    by rw [map_add, w497324 he, w497324 w681963]⟩

theorem w711096.w228408 (h : a.v795985) {c : K} {w} (hw : w ∈ w882759 (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : w711096 a (w317477 c • w)) : w711096 a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have inj : ∀ {u u' : RatFunc K ⊗[K] M.W}, w317477 c • u = w317477 c • u' → u = u' := fun h =>
    smul_right_injective _ (w180051 c) h
  cases e with
  | zero => exact ⟨0, y, hy, inj (by simp [he, w015062])⟩
  | succ e =>
    have h₀ : v089970 M.W (w781849 (c, 1) (e + 1)) y () = 0 := (he ▸ w715161 c _ y).v633342 (w736080 hw)
    have hk : y ∈ (v747052.Sub.v663963 (M := M.tov747052) (w781849 (c, 1) (e + 1)) ⊥).1 := funext fun _ => h₀
    rw [w599708 (by simp)] at hk
    obtain ⟨y', -, rfl⟩ := hk
    refine ⟨e, y', by rw [← h 1 (-c) e (by simp)]; exact hy, inj ?_⟩
    rw [he, w132857, w497324 (Nat.add_le_add_left natDegree_linear_le e), ← w139101]
    simp [sub_eq_add_neg]

theorem w711096.v464556 [IsAlgClosed K] (h : a.v795985) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ w882759 (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : w711096 a (w455305 q • w)) :
    w711096 a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hn
    have := h'.v585152 h.mul h' (C r⁻¹) 0
    rwa [map_zero, zero_smul, add_zero, smul_smul, ← map_mul, ← C_mul, inv_mul_cancel₀ (C_ne_zero.1 hq), C_1, map_one,
      one_smul] at this
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (degree_ne_of_natDegree_ne (n := 0) (by omega))
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    rw [map_mul, w139101, mul_smul] at h'
    refine ih hq' (fun c' hc' => hw c' (by simp [hc'])) (h'.w228408 h (w771770 (w947661 c q') (hw c hc))) ?_
    rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn
    omega

def clear (h : a.v813164) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ w711096 a (w455305 q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by rw [smul_zero, map_zero]⟩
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
  have hs : w889322.v795985 (M := M) fun _ => ⊤ := fun _ _ _ _ => v747052.Sub.v726718 _
  have : w ∈ clear hs.mul := by
    clear hw
    induction w with
    | add _ _ h h' => exact add_mem h h'
    | tmul r x =>
      have : (1 : RatFunc K) ⊗ₜ[K] x ∈ clear hs.mul := ⟨1, one_ne_zero, 1, fun _ => x, trivial, by simp [w015062]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r this
  obtain ⟨q, hq, h⟩ := this
  obtain ⟨e, y, -, h⟩ := h.v464556 hs hq fun c _ => hw c
  exact ⟨e, y, h⟩

def v602622 (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem w963079 {A : M.Sub Unit} {x : M.W} : x ∈ v602622 A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem w319274 {A B : M.Sub Unit} (h : A ≤ B) : v602622 A ≤ v602622 B := Submodule.comap_mono h
theorem w876561 {A B : M.Sub Unit} (h : ∀ x ∈ v602622 A, x ∈ v602622 B) : A ≤ B := fun x hx => h (x ()) hx

theorem w168149 [IsAlgClosed K] (𝔟 : w657597 M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : w559344 s w x) :
    x ∈ v602622 (𝔟.v892529 (s, 1)) := by
  obtain ⟨q, hq, h⟩ := hw
  obtain ⟨q', e', hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  rw [e', map_mul, mul_smul] at h
  have w573381 := w178631 q' hx
  obtain ⟨e, y, hy, he⟩ := h.v464556 𝔟.sat (pow_ne_zero _ (X_sub_C_ne_zero s)) fun c hc => by
    obtain rfl : c = s := by
      rw [eval_pow] at hc
      simpa [sub_eq_zero] using pow_eq_zero_iff'.1 hc |>.1
    exact w570167 w573381
  have hy' : v089970 M.W (w781849 (s, 1) e) y () ∈ v602622 (𝔟.v892529 (s, 1)) :=
    w319274 (le_iSup (fun e => (𝔟.b e).map (w781849 (s, 1) e)) e) ⟨y, hy, rfl⟩
  rw [he] at w573381
  rw [← w573381.v633342 (w715161 s e y)] at hy'
  exact (Submodule.smul_mem_iff _ fun h₀ => hq' (dvd_iff_isRoot.2 h₀)).1 hy'

end w357961.w080701.w755553
