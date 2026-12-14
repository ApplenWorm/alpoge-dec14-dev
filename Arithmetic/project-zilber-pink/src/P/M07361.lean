import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.M
open LieAlgebra LieModule IsKilling
variable {K 𝔤 : Type} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [IsKilling K 𝔤]
  {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra] [IsTriangularizable K H 𝔤] {α : Weight K H 𝔤} {x : 𝔤} {J : H}

omit [CharZero K] [IsKilling K 𝔤] in
theorem w785780 {f : 𝔤 →ₗ[K] 𝔤} (h : ∀ β : Weight K H 𝔤, ∀ y ∈ rootSpace H β, f y = 0) : f = 0 := by
  have := congrArg LieSubmodule.toSubmodule (iSup_genWeightSpace_eq_top' K H 𝔤)
  rw [LieSubmodule.iSup_toSubmodule] at this
  exact LinearMap.ker_eq_top.1 (top_unique (this.ge.trans (iSup_le fun β y m => h β y m)))
omit [IsKilling K 𝔤] in
theorem shift (m : x ∈ rootSpace H α) (c : ∀ β : Weight K H 𝔤, β J ^ 3 = -β J) (a : α J ≠ 0) : toEnd K 𝔤 𝔤 x ^ 3 = 0 :=
  w785780 (H := H) fun β y k => by_contra fun n => by
    have e : (3 • α J + β J) ^ 3 = -(3 • α J + β J) :=
      c ⟨_, fun z => n ((LieSubmodule.mem_bot _).1 (z.le (toEnd_pow_apply_mem m k 3)))⟩
    have a2 : α J ^ 2 = -1 := mul_left_cancel₀ a (by linear_combination c α)
    have b := c β
    rw [nsmul_eq_mul, Nat.cast_ofNat] at e
    generalize α J = s, β J = t at *
    have k : t * ((t - s) * (t + s)) = 0 := by linear_combination b - t * a2
    rcases mul_eq_zero.1 k with k | k
    · exact a (by rw [k] at e; linear_combination (-1 / 24) * e + 27 / 24 * s * a2)
    rcases mul_eq_zero.1 k with k | k
    · exact a (by rw [sub_eq_zero.1 k] at e; linear_combination (-1 / 60) * e + 64 / 60 * s * a2)
    · exact a (by rw [eq_neg_of_add_eq_zero_left k] at e; linear_combination (-1 / 6) * e + 8 / 6 * s * a2)
theorem v419109 (m : x ∈ rootSpace H α) (c : ∀ β : Weight K H 𝔤, β J ^ 3 = -β J) (a : α J = 0)
    {γ : Weight K H 𝔤} (g : γ J ≠ 0) (d : γ (coroot α) ≠ 0) : toEnd K 𝔤 𝔤 x ^ 3 = 0 := by
  have e : ∀ β : Weight K H 𝔤, β (J - γ J • coroot γ) = β J - β (coroot γ) * γ J := fun β =>
    show β.toLinear K H 𝔤 _ = _ by rw [map_sub, map_smul, smul_eq_mul, mul_comm]; rfl
  refine shift (J := J - γ J • coroot γ) m (fun β => e β ▸ c (reflectRoot γ β)) fun z => d ?_
  rw [e, a, zero_sub, neg_eq_zero, mul_eq_zero] at z
  have := traceForm_coroot γ (coroot α)
  rw [traceForm_comm, traceForm_coroot, z.resolve_right g, smul_zero, smul_zero] at this
  simpa [root_apply_cartanEquivDual_symm_ne_zero (α := γ) fun z => g (congrFun z J)] using this
theorem w778835 (w : ∀ h ∈ H, ∃ c : K, ⁅h, x⁆ = c • x) (n : x ∉ H) {J : 𝔤} (j : J ∈ H) (c : ∀ y : 𝔤, ⁅J, ⁅J, ⁅J, y⁆⁆⁆ = -⁅J, y⁆)
    {y : 𝔤} (d : ⁅x, ⁅J, y⁆⁆ ≠ 0) (z : 𝔤) : ⁅x, ⁅x, ⁅x, z⁆⁆⁆ = 0 := by
  lift J to H using j
  choose χ e using fun h : H => w h h.2
  have m : x ∈ rootSpace H χ := weightSpace_le_genWeightSpace _ _ ((mem_weightSpace χ x).2 e)
  obtain ⟨α, rfl⟩ : ∃ α : Weight K H 𝔤, α = χ := ⟨⟨χ, fun z => n ((LieSubmodule.mem_bot _).1 (z.le m) ▸ zero_mem _)⟩, rfl⟩
  have n' : α.IsNonZero := fun z => n ((rootSpace_zero_eq K 𝔤 H).le (z.eq ▸ m))
  have l : ∀ {β : H → K}, ∀ y ∈ rootSpace H β, ⁅J.1, y⁆ = β J • y := fun y k => lie_eq_smul_of_mem_rootSpace k J
  have c' : ∀ β : Weight K H 𝔤, β J ^ 3 = -β J := fun β => by
    obtain ⟨y, k, n⟩ := β.exists_ne_zero
    have := c y
    simp only [l y k, lie_smul, smul_smul, ← neg_smul] at this
    linear_combination smul_left_injective K n this
  refine LinearMap.congr_fun (show toEnd K 𝔤 𝔤 x ^ 3 = 0 from by_contra fun t => d (LinearMap.congr_fun
    (w785780 (H := H) (f := toEnd K 𝔤 𝔤 x * toEnd K 𝔤 𝔤 J) fun β y k => by_contra fun s => ?_) y)) z
  replace s : β J • ⁅x, y⁆ ≠ 0 := by rw [← lie_smul, ← l y k]; exact s
  have a : α J = 0 := by_contra fun a => t (shift m c' a)
  have b : β (coroot α) = 0 := by_contra fun b => t (v419109 m c' a (left_ne_zero_of_smul s) b)
  refine t (v419109 m c' a (γ := ⟨_, fun z => right_ne_zero_of_smul s ((LieSubmodule.mem_bot _).1
    (z.le (lie_mem_genWeightSpace_of_mem_genWeightSpace m k)))⟩) (show α J + β J ≠ 0 from ?_) (show α _ + β _ ≠ 0 from ?_))
  · rw [a, zero_add]; exact left_ne_zero_of_smul s
  · rw [b, add_zero, root_apply_coroot n']; exact two_ne_zero

end w581521.w380013.M
