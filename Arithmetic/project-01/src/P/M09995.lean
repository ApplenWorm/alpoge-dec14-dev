import P.M04844

set_option autoImplicit false
noncomputable section
namespace w230523
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem w343131 {N : ℤ} {x y : Matrix ι ι ℤ} : w217070 N x y ↔ ∃ m : Matrix ι ι ℤ, x = y + N • m := by
  refine ⟨fun h => ?_, fun ⟨m, h⟩ i j => ⟨m i j, by simp [h]⟩⟩
  choose m hm using h
  exact ⟨of m, Matrix.ext fun i j => (sub_eq_iff_eq_add'.1 (hm i j))⟩

theorem w904567 {N : ℤ} {u v x y z : Matrix ι ι ℤ} (h : w217070 N (v * x) (y * v)) (h' : w217070 N (u * y) (z * u)) :
    w217070 N (u * v * x) (z * (u * v)) := by
  obtain ⟨m, h⟩ := w343131.1 h
  obtain ⟨m', h'⟩ := w343131.1 h'
  refine w343131.2 ⟨u * m + m' * v, ?_⟩
  rw [mul_assoc, h, mul_add, ← mul_assoc, h', add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  abel

theorem w874503 {S : Set (Matrix ι ι ℤ)} {y : Matrix ι ι ℚ} (h : ∀ a ∈ S, ∃ z : ℤ, (y * w277309 a).trace = z) :
    ∀ a ∈ AddSubgroup.closure S, ∃ z : ℤ, (y * w277309 a).trace = z := by
  intro a ha
  induction ha using AddSubgroup.closure_induction with
  | mem a ha => exact h a ha
  | zero => exact ⟨0, by simp [w277309]⟩
  | add a b _ _ p q =>
    obtain ⟨z, p⟩ := p
    obtain ⟨w, q⟩ := q
    exact ⟨z + w, by rw [w199386, mul_add, trace_add, p, q, Int.cast_add]⟩
  | neg a _ p =>
    obtain ⟨z, p⟩ := p
    exact ⟨-z, by rw [w269617, mul_neg, trace_neg, p, Int.cast_neg]⟩

omit [Fintype ι] in
theorem w240466 (i j : ι) : w277309 (single i j 1) = single i j 1 := by
  ext a b
  simp [w277309, single]

theorem w894199 {U : Submodule ℚ (Matrix ι ι ℚ)} {q R : ℕ} (h : w962158 (U : Set (Matrix ι ι ℚ)) q) (w669257 : 0 < R)
    (H : ∀ x, w277309 x ∈ U → (∀ y, w277309 y ∈ U → (q : ℤ) ∣ (x * y).trace) → ∀ i j, (q : ℤ) ∣ R * x i j) :
    w962158 (U : Set (Matrix ι ι ℚ)) R := by
  refine ⟨w669257, fun A => ?_⟩
  obtain ⟨B, hB, h2⟩ := h.2 A
  have q0 : (q : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
  choose m hm using H B hB fun y hy => ⟨(A * y).trace, by
    have := h2 _ hy
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, ← w418333, ← w418333, w887630, w887630, smul_eq_mul,
      sub_eq_zero] at this
    exact_mod_cast this.symm⟩
  have e : w277309 (of m) = ((R : ℚ) / q) • w277309 B := by
    ext i j
    have : (R : ℚ) * B i j = q * m i j := by exact_mod_cast hm i j
    simp only [w277309, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this
  refine ⟨of m, e ▸ U.smul_mem _ hB, fun Y hY => ?_⟩
  rw [e, show (R : ℚ) • w277309 A = ((R : ℚ) / q) • (q : ℚ) • w277309 A by rw [smul_smul, div_mul_cancel₀ _ q0], ← smul_sub,
    Matrix.smul_mul, trace_smul, h2 Y hY, smul_zero]

theorem w069828 {C : Submodule ℚ (Matrix ι ι ℚ)} {pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} {δ : ℕ} {Y : ℝ}
    (δ0 : 0 < δ) (m1 : ∀ x, pr x ∈ C) (w066881 : ∀ x ∈ C, pr x = x)
    (w258653 : ∀ i j a b, δ * |(pr (single i j 1) a b : ℝ)| ≤ Y)
    (H : ∀ i j a b, ∃ z : ℤ, δ * pr (single i j 1) a b = z) : v721114 (C : Set (Matrix ι ι ℚ)) Y := by
  intro x hx
  choose z hz using H
  rw [← w066881 x hx, matrix_eq_sum_single x]
  simp only [map_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (x i j) = (x i j / δ) • (δ : ℚ) • single i j (1 : ℚ) by
    rw [smul_smul, div_mul_cancel₀ _ (by positivity), smul_single, smul_eq_mul, mul_one], map_smul, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨C.smul_mem _ (m1 _), of (z i j), Matrix.ext (hz i j),
    fun a b => le_of_eq_of_le ?_ (w258653 i j a b)⟩)
  rw [of_apply, show (z i j a b : ℝ) = δ * (pr (single i j 1) a b : ℝ) by exact_mod_cast (hz i j a b).symm,
    abs_mul, Nat.abs_cast]

theorem w574061 (c0 : v458626) (w617143 : w970999) (w020316 : w749787) (w900349 : w428923) (e2 : v297605) (w694113 : w209888) (w033666 : w608183) : w248003 := by
  intro ι _ _
  obtain ⟨a1, w617143⟩ := w617143 ι
  obtain ⟨a2, w020316⟩ := w020316 ι
  obtain ⟨c, w900349⟩ := w900349 ι
  obtain ⟨a3, w694113⟩ := w694113 ι
  obtain ⟨w560602, w033666⟩ := w033666 ι
  refine ⟨(a3 + w560602 + 2) * a2 + (c.factorial + (a3 + (a3 + w560602 + 2) * a1)) * c, ?_⟩
  intro E J θ k _ η X 𝔫 q T D hE w214124 w513829 pf mt w807418 G
  obtain ⟨C, env⟩ := e2 ι E J T.w455305
  obtain ⟨pr, e, e0, m1, w066881, w894543, w258653, w743280, w399601⟩ := w033666 E J X C T.w455305 hE w214124 w513829 env
  have q0 := w807418.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    w264209 (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ w404323 J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := w694113 E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE w214124 w513829 env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N w314287 => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, w144888, u1, w780697⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.w455305.w317477 w144888).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N w314287).1 _ p w144888, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (w573381 | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 w573381
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => w904567 (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := w780697 y hy
        exact ⟨z, hz, w904567 h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear w694113 w033666 G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • w277309 l))ᵀ * w277309 E * w277309 a).trace = z := fun l r w039537 hl => w874503 fun a ha => by
    have w575353 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos w039537 q0).ne'
    have w280342 : (r : ℤ) ∣ q := by exact_mod_cast w039537
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (w277309 a) = w277309 b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := w399601 _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((w280342.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := w743280 m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, w693582, w693582, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact w280342.mul_right _
    refine ⟨z, ?_⟩
    rw [w894543, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (w277309 l)ᵀ = w277309 lᵀ from rfl,
      ← w418333, ← w418333, w887630, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (w277309 x * pr (w277309 y)).trace = r * z := fun x r w039537 hx y => by
    have w575353 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos w039537 q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r w039537 fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [w894543, w066881 _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (w277309 (-(x * E))ᵀ)ᵀ = w277309 (-(x * E))ᵀᵀ from rfl, ← w418333, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have w512593 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have w043532 : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 w043532 hδ ⊢
  have w782478 := w069828 (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + w560602)) δ0 m1 w066881 (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((w258653 i j a b).trans (pow_le_pow_left₀ (by linarith) w043532 _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [w240466, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have w864074 : ∀ n, (p ^ (a3 + w560602) + 2) ^ n ≤ p ^ ((a3 + w560602 + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + w560602) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, w849597, hN⟩ := (w617143 _ _ (by positivity) w782478).2 env.nd
  have w314287 := w849597.1
  refine ⟨(w020316 _ (by positivity)).1 _ _ ((w864074 a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, w894199 (U := 𝔫.toSubmodule) w807418 (by positivity)
      (w900349 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r w039537 x hx h i j => ?_), ?_⟩
  · rw [env.w481399]
    exact ((w020316 _ (by positivity)).2.2 _ ⊥ w782478 fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := w849597.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r w039537 h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, w240466, trace_single_mul, sub_eq_zero] at this
    rw [w066881 _ hB, trace_mul_comm, ← this] at hz
    simp only [w277309, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (w372148 p2 _) (mul_le_mul hδ (hN.trans (w864074 a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end w230523
