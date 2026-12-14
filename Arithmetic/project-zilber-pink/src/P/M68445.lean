import P.M64158
import P.M02523

set_option autoImplicit false
noncomputable section
namespace v805736.w351696
open Matrix w810138
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

lemma w004446 (f : v460876 g ℚ) : ∃ d : ℚ, d ≠ 0 ∧ ∃ z : v460876 g ℤ, v886128 z = d • f := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : w613553 g × w613553 g => f p.1 p.2
  choose z hz using hb
  refine ⟨(b : ℤ), Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b), of fun i j => z (i, j), ?_⟩
  ext i j
  simpa [v886128] using hz (i, j)
lemma w346168 (A B : v460876 g ℤ) : v886128 (A * B) = v886128 A * v886128 B := Matrix.map_mul (f := Int.castRingHom ℚ)
lemma w729258 (A : v460876 g ℤ) : (v886128 A).trace = (A.trace : ℤ) := by simp [v886128, trace]
lemma v709014 (w166225 : w556393) (𝔥 𝔨 : Lie g) : ∃ M : ℕ, 0 < M ∧ ∀ ε ε' : v460876 g ℤ, w217070 M ε 1 → w217070 M ε' 1 →
    (∀ A ∈ 𝔥, v886128 ε * A * v886128 ε' ∈ 𝔨) → 𝔥 ≤ 𝔨 := by
  by_cases c : 𝔥 ≤ 𝔨
  · exact ⟨1, one_pos, fun _ _ _ _ _ => c⟩
  obtain ⟨A, hA, n746359⟩ := SetLike.not_le_iff_exists.1 c
  obtain ⟨T, hT⟩ := ((w166225 g).1 𝔨.toSubmodule).2
  obtain ⟨B, hB, t0⟩ : ∃ B ∈ T, (B * A).trace ≠ 0 := by
    by_contra! h; exact n746359 ((hT A).2 h)
  obtain ⟨a, a0, A', eA⟩ := w004446 A
  obtain ⟨b, w277002, B', eB⟩ := w004446 B
  refine ⟨(B' * A').trace.natAbs + 1, Nat.succ_pos _, fun ε ε' h1 h2 h => (t0 ?_).elim⟩
  have z := (hT _).1 (h _ (eA ▸ 𝔥.smul_mem a hA)) B hB
  have z' : (B' * (ε * A' * ε')).trace = 0 := Int.cast_injective (α := ℚ) (by
    rw [← w729258, w346168, w346168, w346168, eB, smul_mul_assoc, trace_smul, z, smul_zero, Int.cast_zero])
  obtain ⟨C, hC⟩ := w557246.w343131.1 h1
  obtain ⟨C', hC'⟩ := w557246.w343131.1 h2
  generalize hM : (((B' * A').trace.natAbs + 1 : ℕ) : ℤ) = M at hC hC'
  simp only [hC, hC', add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, trace_add, trace_smul,
    smul_eq_mul] at z'
  have t : (B' * A').trace = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := M)
    ⟨-((B' * (C * A')).trace + (B' * (A' * C')).trace + M * (B' * (C * A' * C')).trace), by linear_combination z'⟩
    (by rw [← hM, Int.natAbs_natCast]; omega)
  have := w729258 (B' * A')
  rw [t, w346168, eA, eB, smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul, Int.cast_zero] at this
  simpa [a0, w277002] using this
lemma w990563 (γ : w467740 g) : v886128 γ⁻¹.1 * v886128 γ.1 = 1 := by
  rw [← w346168, ← Submonoid.coe_mul, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
lemma w212980 {M : ℕ} (γ : w467740 g) {δ : w467740 g} (h : w217070 M δ.1 1) : w217070 M (γ * δ * γ⁻¹).1 1 := by
  obtain ⟨C, hC⟩ := w557246.w343131.1 h
  refine w557246.w343131.2 ⟨γ.1 * C * γ⁻¹.1, ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hC, mul_add, add_mul, mul_one, ← Submonoid.coe_mul, mul_inv_cancel,
    mul_smul_comm, smul_mul_assoc]; rfl
lemma w506522 {M : ℕ} {δ : w467740 g} (h : w217070 M δ.1 1) : w217070 M δ⁻¹.1 1 := by
  obtain ⟨C, hC⟩ := w557246.w343131.1 h
  refine w557246.w343131.2 ⟨-(δ⁻¹.1 * C), ?_⟩
  have : δ⁻¹.1 * δ.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
  rw [hC, mul_add, mul_one, mul_smul_comm] at this
  rw [smul_neg, ← sub_eq_add_neg]; exact eq_sub_of_add_eq this

theorem v809484 (red : w883958) (fin : w298796) (w079641 : v972529) (w166225 : w556393) (w924829 : w311857) (w811016 : w753698) (w599009 : w997614) : v805736.w351696 := by
  intro g 𝔥 τ₀ adm
  obtain ⟨w831843, -, -, dom, -⟩ := (w811016 g τ₀).2.1 𝔥 adm
  obtain ⟨N, hN⟩ := (w924829 g 𝔥 τ₀ w831843).2.2.1
  obtain ⟨c, c0, red⟩ := red g
  have F := fin g c N c0
  choose M M0 hM using fun p : Lie g × Lie g => v709014 w166225 p.1 p.2
  refine ⟨∏ p ∈ F.toFinset ×ˢ F.toFinset, M p, Finset.prod_pos fun p _ => M0 p, fun δ hδ τ hτ hτ' A hA => ?_⟩
  obtain ⟨a1, a2, -, w560602⟩ := w079641 g
  obtain ⟨γ, hγ⟩ := red _ hτ'.1
  have k : ∀ (α : w467740 g), ∀ σ ∈ v232593 𝔥, v354052 c (v089970 α.1 σ) → ∃ 𝔨 ∈ F.toFinset, ∀ X,
      X ∈ 𝔥 ↔ v886128 α.1 * X * v886128 α⁻¹.1 ∈ 𝔨 := fun α σ hσ r => by
    obtain ⟨e, -, f⟩ := w599009 g _ (a2 α).1
    obtain ⟨𝔨, w391106⟩ := e 𝔥
    obtain ⟨-, f1, f2⟩ := f _ _ w391106
    refine ⟨𝔨, F.mem_toFinset.2 ⟨f1 α rfl N hN, _, r, a1 _ _ ▸ (f2 σ hσ.1).1 ((w811016 g σ).2.1 𝔥 ((dom σ).1 hσ)).1⟩, ?_⟩
    rw [← Matrix.inv_eq_left_inv (w990563 α)]; exact w391106
  obtain ⟨𝔨, w456038, w475049⟩ := k γ _ hτ' hγ
  obtain ⟨w395336, w303567, w824431⟩ := k (γ * δ) τ hτ (by
    rwa [a1, Submonoid.coe_mul, w346168, ((w560602 _ (a2 δ).1).2 τ hτ.1).2.2 _ (a2 γ).1, ← a1, ← a1])
  have w439957 : w217070 (M (w395336, 𝔨)) δ.1 1 := fun i j => dvd_trans (Int.natCast_dvd_natCast.2
    (Finset.dvd_prod_of_mem M (Finset.mem_product.2 ⟨w303567, w456038⟩))) (hδ i j)
  have w693447 : ∀ α β : w467740 g, v886128 (α * β).1 = v886128 α.1 * v886128 β.1 := fun α β => w346168 _ _
  have le := hM (w395336, 𝔨) _ _ (w212980 γ (w506522 w439957)) (w212980 γ w439957) fun X hX => by
    have i := w990563 (γ * δ)⁻¹
    rw [inv_inv] at i
    have := (w475049 _).1 ((w824431 (v886128 (γ * δ)⁻¹.1 * X * v886128 (γ * δ).1)).2 (by
      rwa [← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one]))
    simpa only [_root_.mul_inv_rev, w693447, mul_assoc] using this
  refine ⟨v886128 δ.1 * A * v886128 δ⁻¹.1, (w475049 _).2 (by
    simpa only [_root_.mul_inv_rev, w693447, mul_assoc] using le ((w824431 A).1 hA)), ?_⟩
  have : w041377 δ = (v886128 δ.1).map (Rat.castHom ℝ) := by ext i j; simp [w041377, v886128]
  rw [this]
  refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (Eq.trans ?_ (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [mul_assoc, w990563, mul_one]

end v805736.w351696
