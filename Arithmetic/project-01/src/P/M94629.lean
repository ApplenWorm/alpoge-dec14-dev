import P.M56965
import P.M96529
import P.M06372

namespace w595962

open w242173.K Matrix

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : v748001 g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem v748001.w528823.w489998 [Fintype ι] (h : X.w528823 ψ) {t : V (Fin g)}
    (ht : w101243 X.map.ker ((16 : ℝ) • t)) : ∃ c : ι → ℂ, ∀ y, v159054 1 t (w385834 X.Ω) y = c ⬝ᵥ fun i => ψ i y := by
  have k₀ : 16 * k ≠ 0 := mul_ne_zero (by decide) X.ne_zero
  obtain ⟨l, hl⟩ := w376303 (x := ((16 * k : ℕ) : ℝ) • t) fun l => by
    obtain ⟨n, hn⟩ := ht _ (X.exponent l)
    rw [← Nat.cast_smul_eq_nsmul ℝ, w561525.w370283, w561525.w542873] at hn
    exact ⟨-n, by rw [w561525.w542873, w561525.w129431]; push_cast; linarith⟩
  obtain ⟨b, l', e⟩ := (w109969.2 ⟨l, (eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 k₀)).2 hl⟩).w828406 k₀
  obtain rfl : t = v749107 b + w502884 l' := by simpa [v422919, sub_eq_iff_eq_add'] using e
  have hb : w101243 X.map.ker ((16 : ℝ) • v749107 b) := fun y hy => by
    obtain ⟨n, hn⟩ := ht y hy
    obtain ⟨m, rfl⟩ := X.integral y hy
    rw [w561525.w370283, w561525.w728276, w561525.w319795] at hn
    generalize l'.1 ⬝ᵥ m.2 - l'.2 ⬝ᵥ m.1 = z at hn
    exact ⟨n - 16 * z, by rw [w561525.w370283]; push_cast; linarith⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h.w223354 b)
  have e' := w883849 1 (v749107 b) (w502884 l') (w385834 X.Ω)
  rw [X.w499241.w518426, w561525.w006831, ← inv_smul_eq_iff₀ (w561525.w714227 _), smul_smul] at e'
  rw [v748001.v414582, ite_eq_left hb] at hc
  exact ⟨(_ : ℂ) • c, fun y => by rw [← e', ← hc, smul_dotProduct, Pi.smul_apply, Finset.sum_apply]; rfl⟩

theorem v748001.w528823.w039242 [Fintype ι] (h : X.w528823 ψ) : ∃ f Λ, X.w887255 ψ f Λ := by
  obtain ⟨P, hP⟩ := X.w499241.w867373
  choose φ hφ val using fun i => (h.isTheta i).1
  have e (a : V (Fin g)) : (16 : ℝ) • a = 16 • a := by rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  let f (z : Fin g → ℂ) (i : ι) := φ i (16 • z)
  let E (a : V (Fin g)) := ex ((1 : ℝ) * (w040329 (16 • a).1 ⬝ᵥ w443008 X.Ω (16 • a)))
  have value (a) : (fun i => ψ i (16 • a)) = E a • f (P a) := funext fun i =>
    (val i _).trans (congrArg (E a * φ i ·) (by rw [← hP, map_nsmul]))
  have value' (a) : f (P a) = (E a)⁻¹ • fun i => ψ i (16 • a) := by rw [value, inv_smul_smul₀ (w561525.w714227 _)]
  have diff : Differentiable ℂ f := differentiable_pi.2 fun i => (hφ i).comp (differentiable_id.const_smul 16)
  choose L hL using fun b : w529675 (Fin g) 2 => h.w489998 (w523697 (Λ := X.map.ker) X.integral b)
  have two (z) : w619250 2 X.Ω ((8 : ℂ) • z) = (of L).mulVecLin.toContinuousLinearMap (f z) := by
    obtain ⟨a, rfl⟩ := P.surjective z
    have h₁ := X.w499241.w176660 2 ((8 : ℝ) • a)
    have h₂ : ex ((2 : ℕ) ^ 2 * (w040329 ((8 : ℝ) • a).1 ⬝ᵥ w443008 X.Ω ((8 : ℝ) • a))) = E a := by
      simp only [E, ← e, Prod.smul_fst, w024670, w371225, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h₂, w371225, ← inv_smul_eq_iff₀ (w561525.w714227 _), Complex.ofReal_ofNat] at h₁
    rw [value', ContinuousLinearMap.map_smul, hP, ← h₁]
    refine congrArg _ (funext fun b => ?_)
    rw [w242173.K.v821038, hL, smul_smul, ← e]
    norm_num [mulVec, dotProduct]
  have mem (a) : P a ∈ X.map.ker.map (P : _ →+ _) ↔ X.map a = 0 := AddSubgroup.mem_map_iff_mem P.injective
  refine ⟨f, X.map.ker.map (P : _ →+ _), ⟨diff, fun z o => ?_, fun z t c o => ?_, fun z w => ?_,
    P '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩, hP ▸ mem,
    fun a => ⟨_, inv_ne_zero (w561525.w714227 _), hP ▸ value' a⟩⟩
  · exact (w177399 X.w499241).ne_zero _ ((two z).trans (by rw [o, map_zero]))
  · have h₁ := (((w177399 X.w499241).differentiable _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul (8 : ℂ))).unique
        (((of L).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp z (diff z).hasFDerivAt).congr_of_eventuallyEq
          (.of_forall two))
    have h₂ := DFunLike.congr_fun h₁ t
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, o, map_smul, ← two] at h₂
    simpa using (w177399 X.w499241).w808836 _ _ _ h₂
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [← map_sub, mem]
    refine ⟨fun ⟨c, hc⟩ => w951910 (Λ := X.map.ker) (c := E a * c * (E a')⁻¹) X.w499241 X.integral
      fun t ht => ?_, fun o => ⟨(E a)⁻¹ * (ex ((1 : ℝ) * sym (16 • (a - a')) (16 • a')))⁻¹ * E a', ?_⟩⟩
    · obtain ⟨u, hu⟩ := h.w489998 ht
      rw [hu, hu, e, e, value, hc, value', smul_smul, smul_smul, dotProduct_smul, smul_eq_mul]
    · rw [mul_smul, ← value, mul_smul, value']
      refine congrArg _ ((eq_inv_smul_iff₀ (w561525.w714227 _)).2 (funext fun i => ?_))
      rw [← congrFun ((h.isTheta i).2 _ o) (16 • a'), v159054, ← smul_add, add_sub_cancel]
      rfl
  · obtain ⟨a, rfl⟩ := P.surjective z
    have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    refine ⟨P (a - k • w502884 (fun i => ⌊a.1 i / k⌋, fun i => ⌊a.2 i / k⌋)), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx (x : ℝ) : ‖x - k * ⌊x / k⌋‖ ≤ k := by
        rw [mul_comm, Real.norm_of_nonneg (Int.sub_floor_div_mul_nonneg x k₀)]
        exact (Int.sub_floor_div_mul_lt x k₀).le
      exact mem_closedBall_zero_iff.2 (max_le ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by simpa [w502884] using hx _)
        ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by simpa [w502884] using hx _))
    · rw [← map_sub, sub_sub_cancel, mem, X.exponent]

end w595962
