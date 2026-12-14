import P.M92669

set_option autoImplicit false
noncomputable section
namespace w174642.w213904
open Matrix Complex w174642.B
open w810138 (v460876 w499241 w408147)
open w581521 (w148367 ad w825663 w715738 v202846 w293545 w323984 v724242)

section
variable {n : ℕ} (L : w148367 n) (J₀ : Fin n → ℝ)

lemma w963817 (γ δ : GL (Fin n) ℤ) : w581521.v089970 (γ * δ) = w581521.v089970 γ ∘ w581521.v089970 δ :=
  funext fun x => (congrArg (· *ᵥ x) (w283727 γ δ)).trans (mulVec_mulVec _ _ _).symm
lemma v834731 : w581521.v089970 (1 : GL (Fin n) ℤ) = id := funext fun x => (congrArg (· *ᵥ x) w533388).trans (one_mulVec x)

def v034729 : Subgroup (GL (Fin n) ℤ) where
  carrier := {γ | w323984 L J₀ γ}
  one_mem' := ⟨fun x => by simp, by rw [v834731, Set.image_id]⟩
  mul_mem' := fun {γ δ} a b => ⟨fun x => by
    rw [Units.val_mul, mul_assoc, b.1, ← mul_assoc, a.1, mulVec_mulVec, mul_assoc],
    by rw [w963817, Set.image_comp, b.2, a.2]⟩
  inv_mem' := fun {γ} a => ⟨fun x => by
    have := a.1 (γ⁻¹.1 *ᵥ x)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, this, Units.mul_inv_cancel_right], by
    conv_lhs => rw [← a.2, ← Set.image_comp, ← w963817, inv_mul_cancel, v834731, Set.image_id]⟩

theorem v578396 : v724242 L J₀ (v034729 L J₀) :=
  ⟨fun _ h => h, {1}, Set.finite_singleton _, fun γ h => ⟨1, rfl, by rwa [inv_one, one_mul]⟩⟩
end

def v219263 : w148367 3 where
  c := ![!![0, -2, 0; 0, 0, 1; 0, 0, 0], !![2, 0, 0; 0, 0, 0; 0, 0, -2], !![0, 0, 0; -1, 0, 0; 0, 2, 0]]
  alt := by decide
  jac := by decide

def J₀ : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]

lemma w819044 {R : Type} [CommRing R] (x : Fin 3 → R) :
    ad v219263 R x = !![2 * x 1, -2 * x 0, 0; -x 2, 0, x 0; 0, 2 * x 2, -2 * x 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ad, v219263, Fin.sum_univ_three, mul_comm]

lemma w246604 : w825663 v219263 ℝ = !![0, 0, 4; 0, 8, 0; 4, 0, 0] := by
  have : w825663 v219263 ℤ = !![0, 0, 4; 0, 8, 0; 4, 0, 0] := by decide
  rw [show w825663 v219263 ℝ = (w825663 v219263 ℤ).map (Int.cast : ℤ → ℝ) from rfl, this]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma w281418 : ad v219263 ℝ J₀ = !![0, 1, 0; -1 / 2, 0, -1 / 2; 0, 1, 0] := by
  rw [w819044]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₀] <;> norm_num

theorem v509008 : J₀ ∈ w715738 v219263 := by
  refine ⟨?_, ?_⟩
  · rw [w281418, pow_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [show -(w825663 v219263 ℝ * (1 + (2 : ℝ) • ad v219263 ℝ J₀ ^ 2)) = diagonal ![4, 8, 4] by
      rw [w281418, w246604, pow_two, one_fin_three]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> norm_num]
    exact posDef_diagonal_iff.2 fun i => by fin_cases i <;> simp

theorem w865828 : w293545 v219263 J₀ = 1 := by
  have a := rank_le_width (ad v219263 ℝ J₀)
  have e : (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) * ad v219263 ℝ J₀ *
      (!![0, -2; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) = 1 := by
    rw [w281418]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]
  have b := (rank_mul_le_left _ (!![0, -2; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ)).trans
    (rank_mul_le_right (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) (ad v219263 ℝ J₀))
  rw [e, rank_one, Fintype.card_fin] at b
  rw [w293545]
  omega

def w156232 : Fin 3 → v460876 1 ℤ := ![fromBlocks 0 1 0 0, fromBlocks 1 0 0 (-1), fromBlocks 0 0 1 0]

def v738330 : v748001 v219263 J₀ 1 0 where
  ρ i := (Int.castRingHom ℚ).mapMatrix (w156232 i)
  z := Fin.elim0
  t := Fin.elim0
  τ₀ := diagonal fun _ => I
  ind := Fintype.linearIndependent_iff.2 fun x h i => by
    have a := congrFun (congrFun h (.inl 0)) (.inr 0)
    have b := congrFun (congrFun h (.inl 0)) (.inl 0)
    have c := congrFun (congrFun h (.inr 0)) (.inl 0)
    simp [Fin.sum_univ_three, w156232] at a b c
    fin_cases i
    exacts [a, b, c]
  lie i j := by
    have : ∀ i j, w156232 i * w156232 j - w156232 j * w156232 i = ∑ k, v219263.c i k j • w156232 k := by decide
    rw [← map_mul, ← map_mul, ← map_sub, this, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm
  w886904 i := by
    ext (p | p) (q | q) <;> fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [w156232, J, mul_apply]
  w680848 k := k.elim0
  w481399 k := k.elim0
  mem := ⟨isSymm_diagonal _, by
    rw [diagonal_map zero_im]
    exact posDef_diagonal_iff.2 fun _ => by simp⟩
  w040329 := by
    ext (p | p) q <;> fin_cases p <;> fin_cases q <;>
      simp [w156232, J₀, mul_apply, Fin.sum_univ_three, Matrix.sum_apply] <;> norm_num

def U {R : Type} [CommRing R] (t : R) : Matrix (Fin 3) (Fin 3) R := !![1, -2 * t, -t ^ 2; 0, 1, t; 0, 0, 1]

section
variable {R : Type} [CommRing R]
lemma w863377 (s t : R) : U s * U t = U (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_three] <;> ring
lemma v253444 : U (0 : R) = 1 := by rw [one_fin_three]; simp [U]
lemma w924869 (t : R) (x : Fin 3 → R) : U t * ad v219263 R x = ad v219263 R (U t *ᵥ x) * U t := by
  rw [w819044, w819044]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, mul_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
end

lemma w966337 (t : ℝ) {x : Fin 3 → ℝ} (h : x ∈ w715738 v219263) : U t *ᵥ x ∈ w715738 v219263 := by
  have a : U t * U (-t) = 1 := by rw [w863377, add_neg_cancel, v253444]
  have u : IsUnit (U t) := isUnit_iff_exists.2 ⟨_, a, by rw [w863377, neg_add_cancel, v253444]⟩
  have s : ∀ k : ℕ, U t * ad v219263 ℝ x ^ k = ad v219263 ℝ (U t *ᵥ x) ^ k * U t := fun k =>
    SemiconjBy.pow_right (w924869 t x) k
  have k : star (U t) * w825663 v219263 ℝ * U t = w825663 v219263 ℝ := by
    rw [w246604]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_three] <;> ring
  refine ⟨u.mul_right_cancel (by rw [← s, h.1, mul_neg, neg_mul, w924869]),
    (Matrix.IsUnit.posDef_star_left_conjugate_iff u).1 ?_⟩
  rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (U t), add_mul, Matrix.smul_mul, ← s, one_mul, mul_add,
    Matrix.mul_smul, ← mul_assoc, k]
  have := h.2
  rwa [mul_add, mul_one, Matrix.mul_smul] at this

lemma w479378 (t : ℝ) {x : Fin 3 → ℝ} (h : x ∈ v202846 v219263 J₀) : U t *ᵥ x ∈ v202846 v219263 J₀ := by
  have c : Continuous fun t : ℝ => U t *ᵥ x := Continuous.matrix_mulVec (continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [U] <;> fun_prop) continuous_const
  rw [v202846, connectedComponentIn_eq h]
  exact (isPreconnected_range c).subset_connectedComponentIn ⟨0, by beta_reduce; rw [v253444, one_mulVec]⟩
    (by rintro _ ⟨s, rfl⟩; exact w966337 s (connectedComponentIn_subset _ _ h)) ⟨t, rfl⟩

def V (k : ℤ) : GL (Fin 3) ℤ :=
  ⟨U k, U (-k), by rw [w863377, add_neg_cancel, v253444], by rw [w863377, neg_add_cancel, v253444]⟩

lemma w192009 (k : ℤ) : w323984 v219263 J₀ (V k) := by
  have e : ∀ x, w581521.v089970 (V k) x = U (k : ℝ) *ᵥ x := fun x => congrArg (· *ᵥ x) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, U])
  refine ⟨w924869 k, Set.Subset.antisymm ?_ fun x h => ⟨_, w479378 (-k) h, ?_⟩⟩
  · rintro _ ⟨x, h, rfl⟩
    rw [e]
    exact w479378 _ h
  · rw [e, mulVec_mulVec, w863377, add_neg_cancel, v253444, one_mulVec]

theorem ex : ∃ (L : w148367 3) (J₀ : Fin 3 → ℝ) (Γ : Subgroup (GL (Fin 3) ℤ)), J₀ ∈ w715738 L ∧
    (∃ g m, Nonempty (v748001 L J₀ g m)) ∧ v724242 L J₀ Γ ∧ w293545 L J₀ = 1 ∧ (Γ : Set (GL (Fin 3) ℤ)).Infinite :=
  ⟨v219263, J₀, v034729 _ _, v509008, ⟨1, 0, ⟨v738330⟩⟩, v578396 _ _, w865828, Set.infinite_of_injective_forall_mem (f := V)
    (fun _ _ h => congrArg (fun γ : GL (Fin 3) ℤ => γ.1 1 2) h) w192009⟩

end w174642.w213904
