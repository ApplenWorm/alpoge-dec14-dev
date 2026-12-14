import P.M63090
set_option autoImplicit false

open scoped InnerProductSpace
namespace w341306.w776185.w931733
variable {ι V S : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup S]
  [InnerProductSpace ℂ S] {co : S →ₗ[ℂ] (ι → ℕ) → V} {c c' : ι → Module.End ℂ S} {π : ℕ → Module.End ℂ S}

omit [Fintype ι] in
theorem w537118 {α : ι → ℕ} {i : ι} (h : α i ≠ 0) : α - Pi.single i 1 + Pi.single i 1 = α := funext fun j => by
  by_cases e : j = i
  · subst e
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [Pi.single_eq_of_ne e]

theorem all (s : ∀ u v, HasSum (fun α => ⟪co u α, co v α⟫_ℂ) ⟪u, v⟫_ℂ)
    (w807418 : ∀ i u α, co (c i u) α = ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • co u (α + Pi.single i 1))
    (up : ∀ i u α, co (c' i u) α = ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • co u (α - Pi.single i 1))
    (w130284 : ∀ k u α, co (π k u) α = if ∑ i, α i < k then co u α else 0) :
    (∀ i u v, ⟪c i u, v⟫_ℂ = ⟪u, c' i v⟫_ℂ) ∧ (∀ i j, Commute (c i) (c j)) ∧ (∀ i j, Commute (c' i) (c' j)) ∧
    (∀ i j, c i * c' j - c' j * c i = if i = j then 1 else 0) ∧ (∀ k u v, ⟪π k u, v⟫_ℂ = ⟪u, π k v⟫_ℂ) ∧
    (∀ j k, j ≤ k → π j * π k = π j ∧ π k * π j = π j) ∧ π 0 = 0 ∧ (∀ i k, c i * π (k + 1) = π k * c i) ∧
    ∀ i k, c' i * π k = π (k + 1) * c' i := by
  have inj : Function.Injective co := (injective_iff_map_eq_zero co).2 fun w z => by
    have := s w w
    simp only [z, Pi.zero_apply, inner_zero_left] at this
    exact inner_self_eq_zero.1 (this.unique hasSum_zero)
  have ext : ∀ {X Y : Module.End ℂ S}, (∀ u α, co (X u) α = co (Y u) α) → X = Y := fun h =>
    LinearMap.ext fun u => inj (funext (h u))
  have ad : ∀ i u v, ⟪c i u, v⟫_ℂ = ⟪u, c' i v⟫_ℂ := fun i u v => by
    refine (s (c i u) v).unique ?_
    convert ((add_left_injective (Pi.single i 1 : ι → ℕ)).hasSum_iff fun α n => ?_).2 (s u (c' i v)) using 2 with α
    · simp only [Function.comp_apply, w807418, up, inner_smul_left, inner_smul_right, Complex.conj_ofReal, add_tsub_cancel_right,
        Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
    · have z : α i = 0 := by_contra fun z => n ⟨_, w537118 z⟩
      simp [up, z]
  have cm : ∀ i j, Commute (c i) (c j) := fun i j => by
    by_cases e : i = j
    · rw [e]
    · refine ext fun u α => ?_
      simp only [Module.End.mul_apply, w807418, smul_smul, Pi.add_apply, Pi.single_eq_of_ne e, Pi.single_eq_of_ne' e, add_zero]
      rw [mul_comm, add_right_comm]
  have w419095 : ∀ k u v, ⟪π k u, v⟫_ℂ = ⟪u, π k v⟫_ℂ := fun k u v => by
    refine (s (π k u) v).unique ?_
    convert s u (π k v) using 2 with α
    rw [w130284, w130284]
    split_ifs <;> simp
  have sh : ∀ i k, c i * π (k + 1) = π k * c i := fun i k => ext fun u α => by
    simp only [Module.End.mul_apply, w807418, w130284, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true,
      add_lt_add_iff_right, smul_ite, smul_zero]
  refine ⟨ad, cm, fun i j => LinearMap.ext fun v => ext_inner_left ℂ fun u => ?_, fun i j => ext fun u α => ?_, w419095,
    fun j k l => ⟨ext fun u α => ?_, ext fun u α => ?_⟩, ext fun u α => by simp [w130284],
    sh, fun i k => LinearMap.ext fun v => ext_inner_left ℂ fun u => ?_⟩
  · simp only [Module.End.mul_apply, ← ad]
    exact congrArg (⟪·, v⟫_ℂ) (LinearMap.congr_fun (cm j i).eq u)
  · simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, Pi.sub_apply, w807418, up, smul_smul, Pi.add_apply]
    split_ifs with e
    · subst e
      rw [add_tsub_cancel_right, Pi.single_eq_same, Nat.cast_add, Nat.cast_one, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by positivity), Module.End.one_apply]
      by_cases z : α i = 0
      · simp [z]
      · rw [w537118 z, Nat.cast_pred (Nat.pos_of_ne_zero z), sub_add_cancel, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
          ← sub_smul]
        simp
    · have w : α + Pi.single i 1 - Pi.single j 1 = α - Pi.single j 1 + Pi.single i 1 := funext fun l => by
        by_cases a : l = i
        · simp [a, Pi.single_eq_of_ne e]
        · simp [Pi.single_eq_of_ne a]
      rw [w, Pi.single_eq_of_ne e, Pi.single_eq_of_ne' e, add_zero, tsub_zero, mul_comm, sub_self]
      simp
  · simp only [Module.End.mul_apply, w130284]
    split_ifs <;> first | rfl | omega
  · simp only [Module.End.mul_apply, w130284]
    split_ifs <;> first | rfl | omega
  · simp only [Module.End.mul_apply, ← ad, ← w419095]
    exact congrArg (⟪·, v⟫_ℂ) (LinearMap.congr_fun (sh i k) u).symm

end w341306.w776185.w931733

theorem w341306.w776185.w908710 : w341306.w776185.w302138 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ s o =>
  let ⟨a, b, c, d, e, f, g, h, i⟩ := w341306.w776185.w931733.all s.inner o.down o.up o.cut
  ⟨a, b, c, d, e, f, g, h, i⟩
