import P.M33543
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)

section
variable {V : Type} [AddCommGroup V]

theorem w478687 (z : ℤ) (h : ∀ t : ℕ, (2 : ℤ) ^ t ∣ z) : z = 0 := by
  refine Int.eq_zero_of_abs_lt_dvd (h z.natAbs) ?_
  have := Nat.lt_two_pow_self (n := z.natAbs)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

theorem w870015 (M : Module.End ℤ V) (φ : V →+ ℤ) (x : V)
    (h : ∀ j : ℕ, φ ((((1 + 4 * M) ^ 2) ^ j : Module.End ℤ V) x) = 0) (j : ℕ) : φ (((1 + 4 * M) ^ j : Module.End ℤ V) x) = 0 := by
  open Polynomial in
  have hS : ∀ p : ℤ[X], φ (aeval ((1 + 4 * M) ^ 2 : Module.End ℤ V) p x) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a =>
      rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, h n, smul_zero]
  open Polynomial in
  have hB : ∀ p : ℤ[X], φ (aeval M (p.comp (X + 2 * X ^ 2)) x) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a =>
      have w376869 := hS ((X - 1) ^ n)
      have e : aeval ((1 + 4 * M) ^ 2) ((X - 1 : ℤ[X]) ^ n) = aeval M (C (8 ^ n) * (X + 2 * X ^ 2 : ℤ[X]) ^ n) := by
        have e1 : (1 + 4 * M) ^ 2 = aeval M ((1 + 4 * X : ℤ[X]) ^ 2) := by simp [map_ofNat]
        rw [e1, ← aeval_comp]
        congr 1
        rw [pow_comp, C_pow, ← mul_pow]
        congr 1
        simp only [sub_comp, X_comp, one_comp, map_ofNat]
        ring
      rw [e, map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, smul_eq_mul] at w376869
      have w004267 := (mul_eq_zero.1 w376869).resolve_left (by positivity)
      rw [monomial_comp, map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, w004267, smul_zero]
  open Polynomial in
  have hf : ∀ t : ℕ, ∃ f : ℤ[X], (C (2 ^ t) : ℤ[X]) ∣ X - f.comp (X + 2 * X ^ 2) := by
    intro t
    induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
      obtain ⟨f, r, hr⟩ := ih
      refine ⟨X - 2 * f ^ 2, -(r * (X + f.comp (X + 2 * X ^ 2))), ?_⟩
      simp only [sub_comp, X_comp, mul_comp, pow_comp, ofNat_comp, pow_succ (2 : ℤ), C_mul, map_ofNat, Nat.cast_ofNat]
      linear_combination (-2 * (X + f.comp (X + 2 * X ^ 2))) * hr
  refine w478687 _ fun t => ?_
  open Polynomial in
  obtain ⟨f, hf⟩ := hf t
  open Polynomial in
  have hd : (C (2 ^ t) : ℤ[X]) ∣ (1 + 4 * X) ^ j - ((1 + 4 * f) ^ j).comp (X + 2 * X ^ 2) := by
    rw [pow_comp]
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ j)
    obtain ⟨r, hr⟩ := hf
    refine ⟨4 * r, ?_⟩
    simp only [add_comp, one_comp, mul_comp, ofNat_comp, Nat.cast_ofNat]
    linear_combination 4 * hr
  obtain ⟨r, hr⟩ := hd
  open Polynomial in
  have e1 : (1 + 4 * M) ^ j = aeval M ((1 + 4 * X : ℤ[X]) ^ j) := by simp [map_ofNat]
  rw [e1, sub_eq_iff_eq_add.1 hr, map_add, LinearMap.add_apply, map_add, hB, add_zero, map_mul, Polynomial.aeval_C,
    Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, smul_eq_mul]
  exact Dvd.intro _ rfl

theorem w347855 (M : Module.End ℤ V) (s : ℕ) :
    ∃ M' : Module.End ℤ V, (1 + 4 * M) ^ 2 ^ s = 1 + 4 * (2 ^ s * M') := by
  open Polynomial in
  have : ∃ q : ℤ[X], (1 + 4 * X) ^ 2 ^ s = 1 + 4 * (2 ^ s * q) := by
    induction s with
    | zero => exact ⟨X, by simp⟩
    | succ s ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨q + 2 * 2 ^ s * q ^ 2, by rw [pow_succ, pow_mul, hq]; ring⟩
  obtain ⟨q, hq⟩ := this
  refine ⟨Polynomial.aeval M q, ?_⟩
  have := congrArg (Polynomial.aeval M) hq
  simpa [map_ofNat] using this

theorem w723557 (M : Module.End ℤ V) (φ : V →+ ℤ) (x : V) (s : ℕ)
    (h : ∀ j : ℕ, φ ((((1 + 4 * M) ^ 2 ^ s) ^ j : Module.End ℤ V) x) = 0) (j : ℕ) : φ (((1 + 4 * M) ^ j : Module.End ℤ V) x) = 0 := by
  induction s with
  | zero => simpa using h j
  | succ s ih =>
    apply ih
    obtain ⟨M', hM⟩ := w347855 M s
    rw [hM]
    apply w870015
    intro j
    rw [← hM, ← pow_mul _ (2 ^ s) 2, ← pow_succ]
    exact h j

theorem w219643 (M : Module.End ℤ V) (φ : V →+ ℤ) (x : V) (s j : ℕ) :
    (2 : ℤ) ^ s ∣ φ ((((1 + 4 * M) ^ 2 ^ s) ^ j : Module.End ℤ V) x) - φ x := by
  obtain ⟨M', hM⟩ := w347855 M s
  rw [hM]
  induction j with
  | zero => simp
  | succ j ih =>
    have e : (1 + 4 * (2 ^ s * M') : Module.End ℤ V) = 1 + algebraMap ℤ _ (2 ^ s * 4) * M' := by
      rw [mul_comm ((2 : ℤ) ^ s)]; simp [map_ofNat, mul_assoc]
    rw [pow_succ', Module.End.mul_apply]
    generalize ((1 + 4 * (2 ^ s * M')) ^ j : Module.End ℤ V) x = z at ih ⊢
    rw [e, LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply, Module.algebraMap_end_apply, map_add,
      map_zsmul, smul_eq_mul, add_sub_right_comm, mul_assoc]
    exact dvd_add ih (Dvd.intro _ rfl)
end

theorem w403806 : w728931 := by
  classical
  intro G V _ _ y Φ hy
  induction Φ using Finset.induction_on with
  | empty => exact fun _ => ⟨1, by simp⟩
  | insert φ Φ _ ih =>
    intro h
    obtain ⟨w₁, h₁⟩ := ih fun ψ hψ => h ψ (Finset.mem_insert_of_mem hψ)
    obtain ⟨w₂, h₂⟩ := h φ (Finset.mem_insert_self _ _)
    obtain ⟨M, hM⟩ := hy (w₂ * w₁⁻¹)
    have hT : ∀ n : ℕ, y ((w₂ * w₁⁻¹) ^ n * w₁) = ((1 + 4 * M.toIntLinearMap : Module.End ℤ V) ^ n) (y w₁) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ', mul_assoc, hM, ihn, pow_succ', Module.End.mul_apply]
        simp
    set s := ∑ ψ ∈ Φ, (ψ (y w₁)).natAbs
    by_contra hc
    apply h₂
    have := w723557 M.toIntLinearMap φ (y w₁) s (fun j => ?_) 1
    · rw [← hT] at this
      simpa using this
    by_contra hj
    refine hc ⟨(w₂ * w₁⁻¹) ^ (2 ^ s * j) * w₁, fun ψ hψ => ?_⟩
    rw [hT, pow_mul]
    rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact hj
    intro h0
    have hd := w219643 M.toIntLinearMap ψ (y w₁) s j
    rw [h0, zero_sub, dvd_neg] at hd
    refine h₁ ψ hψ (Int.eq_zero_of_abs_lt_dvd hd ?_)
    have l1 : (ψ (y w₁)).natAbs ≤ s :=
      Finset.single_le_sum (f := fun ψ : V →+ ℤ => (ψ (y w₁)).natAbs) (fun _ _ => Nat.zero_le _) hψ
    have w079641 := Nat.lt_two_pow_self (n := s)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast lt_of_le_of_lt l1 w079641

end w810138.w527224
