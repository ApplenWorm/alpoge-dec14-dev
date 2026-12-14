import P.M73508
import P.M54803

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace w047994

theorem w229953 (A B : v460876 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem w458269 (h5 : w311857) {𝔩 : Lie g} {x : w300491 g} (n : w496948 𝔩 x) {C : v460876 g ℚ} (hC : C ∈ 𝔩)
    (h : ∀ Y ∈ 𝔩, (C * Y).trace = 0) : C = 0 := by
  have := (h5 g 𝔩 x n).2.1 (toR C) (Submodule.subset_span ⟨C, hC, rfl⟩) fun Z w512847 => by
    induction w512847 using Submodule.span_induction with
    | mem Z w512847 =>
      obtain ⟨Y, hY, rfl⟩ := w512847
      have e : (toR (C * Y)).trace = ((C * Y).trace : ℚ) := by simp [toR, Matrix.trace]
      have := h Y hY
      change (toR C * toR Y).trace = 0
      rw [← w229953, e, this, Rat.cast_zero]
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add, trace_add, a, b, add_zero]
    | smul _ _ _ a => rw [mul_smul_comm, trace_smul, a, smul_zero]
  ext i j
  exact Rat.cast_eq_zero.1 (congrFun (congrFun this i) j)

def w722740 (𝔩 : Lie g) : Set ((v460876 g ℚ →ₗ[ℚ] v460876 g ℚ) × Submodule ℚ (v460876 g ℚ)) :=
  {p | p = (w798515 g, ⊥) ∨ ∃ Y : v460876 g ℤ, w238469 Y ∧ (v886128 Y ∈ 𝔩 ∧ p = (w059037 (v886128 Y), 𝔩.toSubmodule) ∨
    (∀ A ∈ 𝔩, v886128 Y * A = A * v886128 Y) ∧ p = (w059037 (v886128 Y), ⊥))}
def o153732 (𝔩 : Lie g) : Submodule ℚ (v460876 g ℚ) := ⨅ p ∈ w722740 𝔩, p.2.comap p.1
theorem w141864 {𝔩 : Lie g} {A : v460876 g ℚ} : A ∈ o153732 𝔩 ↔ ∀ p ∈ w722740 𝔩, p.1 A ∈ p.2 := by
  simp [o153732, Submodule.mem_iInf]
theorem w913620 {U : Submodule ℚ (v460876 g ℚ)} {D : ℕ} (hD : 0 < D) {A : v460876 g ℚ} (h : (D : ℚ) • A ∈ U) : A ∈ U :=
  (U.smul_mem_iff (Nat.cast_ne_zero.2 hD.ne')).1 h

theorem w299778 (h5 : w311857) {𝔩 : Lie g} {x : w300491 g} (n : w496948 𝔩 x) {A B : v460876 g ℚ} (hA : A ∈ o153732 𝔩) (hB : B ∈ o153732 𝔩) :
    A * B - B * A ∈ 𝔩 := by
  have norm : ∀ C ∈ o153732 𝔩, ∀ Y ∈ 𝔩, C * Y - Y * C ∈ 𝔩 := fun C hC Y hY => by
    obtain ⟨D, hD, Y', e⟩ := v817523 Y
    have m : v886128 Y' ∈ 𝔩 := e ▸ 𝔩.smul_mem _ hY
    have := w141864.1 hC _ (Or.inr ⟨Y', w894666.1 (n.2.1 _ m), Or.inl ⟨m, rfl⟩⟩)
    refine w913620 (U := 𝔩.toSubmodule) hD ?_
    rwa [w476304, e, mul_smul_comm, smul_mul_assoc, ← smul_sub] at this
  obtain ⟨N, hN, den⟩ := (h5 g 𝔩 x n).2.2.1
  obtain ⟨D, hD, B', e⟩ := v817523 B
  obtain ⟨C, hC, w112052⟩ := den B'
  have w734432 : (N : ℚ) • v886128 B' ∈ o153732 𝔩 := (o153732 𝔩).smul_mem _ (e ▸ (o153732 𝔩).smul_mem _ hB)
  have w188036 : v886128 ((N : ℤ) • B' - C) = (N : ℚ) • v886128 B' - v886128 C := by rw [w660840, w475960, Int.cast_natCast]
  have w785456 : w238469 ((N : ℤ) • B' - C) := by
    rw [← w894666, w188036]
    have a : w798515 g ((N : ℚ) • v886128 B') = 0 := w141864.1 w734432 _ (Or.inl rfl)
    have b : w798515 g (v886128 C) = 0 := n.2.1 _ hC
    have : w798515 g ((N : ℚ) • v886128 B' - v886128 C) = 0 := by rw [map_sub, a, b, sub_zero]
    exact this
  have w593578 : ∀ Y ∈ 𝔩, v886128 ((N : ℤ) • B' - C) * Y = Y * v886128 ((N : ℤ) • B' - C) := fun Y hY => by
    rw [w188036, ← sub_eq_zero]
    refine w458269 h5 n ?_ fun Y' hY' => ?_
    · have := 𝔩.sub_mem (norm _ w734432 Y hY) (𝔩.lie_mem hC hY)
      convert this using 1
      rw [LieRing.of_associative_ring_bracket]; noncomm_ring
    · have := w112052 _ (𝔩.lie_mem hY hY')
      rw [LieRing.of_associative_ring_bracket] at this
      generalize (N : ℚ) • v886128 B' - v886128 C = P at *
      rw [mul_sub, trace_sub] at this
      rw [sub_mul, trace_sub, mul_assoc P, mul_assoc Y, trace_mul_comm Y, mul_assoc P]
      exact this
  have z : w059037 (v886128 ((N : ℤ) • B' - C)) A = 0 := w141864.1 hA _ (Or.inr ⟨_, w785456, Or.inr ⟨w593578, rfl⟩⟩)
  rw [w476304, w188036, e] at z
  refine w913620 (U := 𝔩.toSubmodule) hD (w913620 hN ?_)
  have : (N : ℚ) • (D : ℚ) • (A * B - B * A) = A * v886128 C - v886128 C * A := by
    rw [← sub_eq_zero, ← z]
    simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; abel
  rw [this]; exact norm A hA _ hC

theorem v463102 {R ι : Type} [Ring R] [Fintype ι] (u v A Y : R) (δ δ' β β' : ι → R) (D : ℤ) (n : ι → ℤ)
    (w606797 : u * v = 1) (hδ : ∀ i, δ' i * δ i = 1) (w654060 : v * u = 1) (hβ : ∀ i, β i * β' i = 1)
    (e : ∀ i, u * δ i = β i * u)
    (h : D • (A * (v * Y * u) - v * Y * u * A) = ∑ i, n i • (δ i * (v * Y * u) * δ' i - v * Y * u)) :
    D • (u * A * v * Y - Y * (u * A * v)) = ∑ i, n i • (β i * Y * β' i - Y) := by
  have w230076 : ∀ z, u * (v * z) = z := fun z => by rw [← mul_assoc, w606797, one_mul]
  have e1 : ∀ i, β i = u * δ i * v := fun i => by rw [e, mul_assoc, w606797, mul_one]
  have e2 : ∀ i, β' i = u * δ' i * v := fun i => by
    have : u * δ' i * v * β i = 1 := by
      rw [e1, mul_assoc (u * δ' i), ← mul_assoc v, ← mul_assoc v, w654060, one_mul, mul_assoc u, ← mul_assoc (δ' i),
        hδ, one_mul, w606797]
    rw [← mul_one (u * δ' i * v), ← hβ i, ← mul_assoc, this, one_mul]
  have := congrArg (fun z => u * z * v) h
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, w606797, w230076,
    mul_one] at this
  simp only [e2, mul_assoc]
  simp only [e1, mul_assoc]
  exact this

theorem w383179 (h5 : w311857) (w754179 : w814132) (c0 : v458626) (c2 : w171972) (w510272 : w223325) (w915672 : w534748) : w998768 := by
  intro g M 𝒯 ρ x' x u 𝔩 w431854 B l mk ht gen hx' w995028 ht' mono
  obtain ⟨⟨u', mk', hu'⟩, w609940⟩ := c0 g ρ x' x u mk
  have w496734 : ∀ δ ∈ w006465 g M, v089970 δ.1 x' ∈ B → ∀ N, 0 < N → ∃ β : w467740 g, w217070 N (u N * δ.1) (β.1 * u N) ∧
      w773707 (v886128 β.1) 𝔩 𝔩 ∧ ∀ z : v460876 g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → v886128 β.1 * z = z * v886128 β.1 := by
    intro δ hδ hB N hN
    have w182631 : 0 < 4 * N := by omega
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := w995028 _ w182631 _ hB
    obtain ⟨β, rfl, cβ⟩ := w609940 δ q u₁ m₁
    have k : ∀ K, 0 < K → K ∣ 4 * N → w217070 K (u K * δ.1) (β.1 * u K) := fun K a b =>
      w944662 (w904567 (w828437 (w948725 mk m₁ w182631 b c₁)) (w696348 _ _)) (cβ K a)
    obtain ⟨a, b⟩ := c2 g 𝔩 x β ht (gen.2 β hq)
    refine ⟨β, k N hN (Dvd.intro_left 4 rfl), a, b ?_⟩
    have e1 := w343131.1 (k 4 (by norm_num) (Dvd.intro N rfl))
    have e2 := w343131.1 (hu' 4 (by norm_num)).2.1
    rw [map_mul, map_mul] at e1
    rw [map_mul, map_one] at e2
    have w694113 : w293067 4 β.1 = w293067 4 (u 4) * w293067 4 δ.1 * w293067 4 (u' 4) := by rw [e1, mul_assoc, e2, mul_one]
    refine (w965441 l hδ).imp (fun h => ?_) fun h => ?_ <;> rw [w343131] at h ⊢ <;> rw [w694113, h] <;> simp [e2]
  have w456038 : v743419 u w431854.toSubmodule (o153732 𝔩) := by
    intro N hN A hA
    have w975141 : w238469 A := w894666.1 (ht'.1.2.1 _ hA)
    obtain ⟨n, c, δ, hδ, ad⟩ := mono _ hA
    obtain ⟨F, hF, r, hr⟩ := w004446 c
    have w574280 : ∀ Y : v460876 g ℤ, w238469 Y →
        (F : ℤ) • (A * Y - Y * A) = ∑ i, r i • ((δ i).1 * Y * (δ i)⁻¹.1 - Y) := fun Y hY => by
      apply w423111
      simp only [w139867, w475960, w660840, w231131, ad _ (w894666.2 hY), Finset.smul_sum, smul_smul, ← hr,
        Int.cast_natCast]
    have main : ∀ Y : v460876 g ℤ, w238469 Y → ∀ K, 0 < K → ∃ β : Fin n → w467740 g, (∀ i, w773707 (v886128 (β i).1) 𝔩 𝔩 ∧
        ∀ z : v460876 g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → v886128 (β i).1 * z = z * v886128 (β i).1) ∧ ∃ Z : v460876 g ℤ,
        ((F * 2 : ℕ) : ℚ) • w059037 (v886128 Y) (v886128 (u K * A * u' K)) - (K : ℚ) • v886128 Z =
          ∑ i, ((r i * 2 : ℤ) : ℚ) • (v886128 (β i).1 * v886128 Y * (v886128 (β i).1)⁻¹ - v886128 Y) := by
      intro Y hY K hK
      choose β hβ using fun i => w496734 (δ i) (hδ i).1 ((hδ i).2 x' hx') K hK
      have e := congrArg (w293067 K) (w574280 _ (w794373 (u' K * Y * u K)))
      have w : w293067 K (u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ) =
          (2 : ℤ) • (w293067 K (u' K) * w293067 K Y * w293067 K (u K)) := by
        have j : w293067 K (J (Fin g) ℤ) = J (Fin g) (ZMod K) := v690283 _
        have t : w293067 K (u' K * Y * u K)ᵀ = (w293067 K (u' K * Y * u K))ᵀ := rfl
        rw [map_add, map_mul (w293067 K) _ (J (Fin g) ℤ), map_mul (w293067 K) (J (Fin g) ℤ), j, t,
          w458894 (w145598 mk' hK (hu' K hK).1 hY), two_zsmul, map_mul, map_mul]
      generalize u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ = W at e w
      simp only [map_zsmul, map_sum, map_sub, map_mul, w, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul] at e
      have e' := v463102 (w293067 K (u K)) (w293067 K (u' K)) (w293067 K A) (w293067 K Y) (fun i => w293067 K (δ i).1)
        (fun i => w293067 K (δ i)⁻¹.1) (fun i => w293067 K (β i).1) (fun i => w293067 K (β i)⁻¹.1) _ _
        (by simpa using w343131.1 (hu' K hK).2.1) (fun i => by rw [← map_mul, w069599, map_one])
        (by simpa using w343131.1 (hu' K hK).1) (fun i => by rw [← map_mul, w842521, map_one])
        (fun i => by simpa using w343131.1 (hβ i).1) e
      have cg : w217070 K (((F : ℤ) * 2) • (u K * A * u' K * Y - Y * (u K * A * u' K)))
          (∑ i, (r i * 2) • ((β i).1 * Y * (β i)⁻¹.1 - Y)) := by
        rw [w343131]
        simp only [map_zsmul, map_sum, map_sub, map_mul]
        exact e'
      obtain ⟨Z, w512847⟩ := w017108 cg
      refine ⟨β, fun i => (hβ i).2, Z, ?_⟩
      generalize u K * A * u' K = A' at w512847 ⊢
      simp only [w139867, w475960, w660840, w231131] at w512847
      simp only [w973586, w476304]
      rw [← w512847]; push_cast; rfl
    obtain ⟨D, hD, h⟩ := w305471 w510272 (w722740 𝔩) (fun K => u K * A * u' K) (by
      rintro _ (rfl | ⟨Y, hY, ⟨m, rfl⟩ | ⟨m, rfl⟩⟩)
      · exact ⟨1, one_pos, fun K hK => w881726 (w145598 mk hK (hu' K hK).2.1 w975141)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        exact ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.sub_mem _ (((hβ i).1 _).1 m) m)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        refine ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_⟩
        rw [(hβ i).2 _ m, w973586, mul_assoc, ← w231131, w842521, w545080, mul_one, sub_self]
        exact Submodule.zero_mem _)
    obtain ⟨C, hC, w591178⟩ := h N hN
    have p := Nat.mul_pos hD hN
    have d : N ∣ D * N := Dvd.intro_left D rfl
    refine ⟨C, w141864.2 hC, ?_⟩
    have a := w904567 (w904567 (w828437 (mk.w555095 N _ p d)) (w696348 N A)) (w628060 d (hu' _ p).1)
    rw [mul_one, ← mul_assoc] at a
    exact w944662 (w828437 a) (w904567 w591178 (w828437 (mk.w555095 N _ p d)))
  intro N hN A hA
  obtain ⟨C, hC, w591178⟩ := (w915672 g u mk.w555095 (w020860 c0 mk) _ _ w456038).2.2 N hN A (((w754179 g w431854 x').2 ht').2.1 _ hA)
  refine ⟨C, (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ hC, w591178⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact w299778 h5 ht.1 ha hb

end w047994
end w810138
