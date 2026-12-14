import P.M33543
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
variable {g : ℕ}

theorem w228890 {l m n R : Type} [Fintype m] [NormedRing R] {P Q : ℝ} {A : Matrix l m R} {B : Matrix m n R}
    (hA : w488775 P A) (hB : w488775 Q B) : w488775 (Fintype.card m * (P * Q)) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (P * Q) fun k _ => ?_).trans_eq ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k)))
  · rw [nsmul_eq_mul, Finset.card_univ]

theorem w799569 {m n R : Type} [Norm R] {P Q : ℝ} {A : Matrix m n R} (hA : w488775 P A) (h : P ≤ Q) : w488775 Q A :=
  fun i j => (hA i j).trans h

theorem w888080 {B : ℝ} {γ : w467740 g} (h : w488775 B γ.1) (h' : w488775 B (γ⁻¹).1) : w488775 (B ^ 2) (w416691 γ) := fun i j => by
  rw [sq]
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i.1 j.1)))

theorem w829423 {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (U : ℕ → Submodule ℝ V)
    (h : ∀ k, U k ≤ U (k + 1)) : ∃ k ≤ Module.finrank ℝ V, U (k + 1) ≤ U k := by
  by_contra hn
  have : ∀ k ≤ Module.finrank ℝ V + 1, k ≤ Module.finrank ℝ (U k) := fun k hk => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (h k) fun h' => hn ⟨k, by omega, h'⟩)))
  have h1 := this _ le_rfl
  have h2 := Submodule.finrank_le (U (Module.finrank ℝ V + 1))
  omega

theorem w395834 : w303428 := by
  intro w401430 g
  obtain ⟨hmul, w313712, -⟩ := w401430 g
  set N := Fintype.card (w613553 g × w613553 g) with hN
  refine ⟨Module.finrank ℝ (w662671 g ℝ) + 2 * (N + 2), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : w488775 1 (1 : w662671 g ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* w467740 g, (∀ a ∈ A, w488775 B (τ a).1 ∧ w488775 B (τ a)⁻¹.1) → ∀ k γ, v968609 A k γ →
        w488775 (B ^ ((N + 2) * k)) (w416691 (τ γ)) ∧ w488775 (B ^ ((N + 2) * k)) (w416691 (τ γ)⁻¹) := by
      rintro τ hτ k _ ⟨L, hL, w569935, rfl⟩
      suffices h : w488775 (B ^ ((N + 2) * L.length)) (w416691 (τ L.prod)) ∧ w488775 (B ^ ((N + 2) * L.length)) (w416691 (τ L.prod)⁻¹) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨w799569 h.1 this, w799569 h.2 this⟩
      clear hL
      induction L with
      | nil => simpa [w313712] using h1
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => w569935 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (w569935 δ List.mem_cons_self)
        have w911673 : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨w799569 (w228890 (w888080 h4 h5) h2) w911673,
          w799569 (w228890 h3 (w888080 h5 (by rwa [inv_inv]))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩) k γ hγ
    obtain ⟨-, h4⟩ := word σ' (fun a ha => (hA a ha).2.2) k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (w662671 g ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨w799569 (w228890 (w228890 h2 hy) h4) ?_, w799569 h2 h5, w799569 h3 h5⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (w662671 g ℝ) * (k + 1))])
  set o : G → w662671 g ℤ := fun γ => w416691 (σ γ) * y * w416691 (σ' γ)⁻¹ with ho
  have tmul : ∀ a b : w662671 g ℤ, w678029 (a * b) = w678029 a * w678029 b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (w662671 g ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // v968609 A k γ} => w678029 (o γ))
  have w965897 : ∀ k m γ, k ≤ m → v968609 A k γ → v968609 A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := w829423 U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, w965897 _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have w424931 : ∀ a γ, w678029 (o (a * γ)) = w678029 (w416691 (σ a)) * w678029 (o γ) * w678029 (w416691 (σ' a)⁻¹) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have w264725 : ∀ γ ∈ Submonoid.closure A, w678029 (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [w424931]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (w678029 (w416691 (σ' a)⁻¹))).comp
        (LinearMap.mulLeft ℝ (w678029 (w416691 (σ a)))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, w424931 _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, w217862, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // v968609 A k γ} => w678029 (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => w965897 _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (w217862.symm.le (w264725 γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩

end w810138.w527224
