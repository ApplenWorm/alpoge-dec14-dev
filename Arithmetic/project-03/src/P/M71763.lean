module
public import P.M21670

@[expose] public section

noncomputable section

namespace w439130.w611278.w767757

open Matrix Complex

variable {g : ℕ}

lemma w699346 {z : ℂ} {N : ℕ} (k : ℤ)
    (h : (N : ℂ) * z = k * (2 * Real.pi * I)) : exp z ^ N = 1 := by
  rw [← Complex.exp_nat_mul, h, Complex.exp_int_mul_two_pi_mul_I]

lemma w357599 {R : Type*} [Ring R] {m n o : Type*} [Fintype n]
    (X : Matrix m n ℤ) (Y : Matrix n o ℤ) :
    (X * Y).map (Int.cast : ℤ → R) = X.map Int.cast * Y.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

lemma w503275 {m : Type*} (X : Matrix m (Fin g) ℤ) (a : Fin g → ℤ) (M : ℕ) :
    X.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (a j : ℝ) / M) = fun i => ((X *ᵥ a) i : ℝ) / M := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma w676251 (a b : Fin g → ℤ) (M : ℕ) :
    ((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (b j : ℝ) / M) = ((a ⬝ᵥ b : ℤ) : ℝ) / (M : ℝ) ^ 2 := by
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma w580728 (a k : Fin g → ℤ) (M : ℕ) :
    ((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (k j : ℝ)) = ((a ⬝ᵥ k : ℤ) : ℝ) / M := by
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma w545378 (M : ℕ) (a k : Fin g → ℤ) :
    exp (2 * Real.pi * I * (((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (k j : ℝ) : ℝ) : ℂ)) ^
      (8 * M ^ 2) = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine w699346 (8 * M * (a ⬝ᵥ k)) ?_
  rw [w580728]
  push_cast
  field_simp

def w438111 (M : ℕ) (hM : 0 < M) (p : Fin g → ℤ) : Fin g → Fin M :=
  fun j => ⟨(p j % M).toNat, by
    have h1 := Int.emod_nonneg (p j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (p j) (by exact_mod_cast hM : (0 : ℤ) < M)
    generalize p j % (M : ℤ) = r at h1 h2
    omega⟩

lemma w411321 {M : ℕ} (hM : 0 < M) (p : Fin g → ℤ) (j : Fin g) :
    ((w438111 M hM p j : ℕ) : ℤ) = p j % M :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))

lemma w420195 {M : ℕ} {x y : Fin M} (h : (M : ℤ) ∣ ((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)) :
    x = y := by
  have h' : ((y : ℕ) : ℤ) % M = ((x : ℕ) : ℤ) % M := Int.modEq_iff_dvd.mpr h
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast y.2),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.2)] at h'
  exact Fin.ext (by exact_mod_cast h'.symm)

lemma w554896 (hsym : w623742) {M : ℕ} (hM : 0 < M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) :
    w912210 τ (fun j => (p j : ℝ) / M) (fun j => (q j : ℝ) / M) =
      exp (2 * Real.pi * I * (((fun j => ((p j % M : ℤ) : ℝ) / M) ⬝ᵥ
          fun j => ((q j / M : ℤ) : ℝ) : ℝ) : ℂ)) *
        w667951 M τ (w438111 M hM p, w438111 M hM q) := by
  obtain ⟨h1, -, h3⟩ := hsym g
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have split : ∀ x : Fin g → ℤ, (fun j => (x j : ℝ) / M) =
      (fun j => ((x j % M : ℤ) : ℝ) / M) + fun j => ((x j / M : ℤ) : ℝ) := by
    intro x
    funext j
    have := congrArg (Int.cast : ℤ → ℝ) (Int.emod_def (x j) M)
    push_cast at this
    simp only [Pi.add_apply]
    field_simp
    linarith
  have e1 := (h1 τ (fun j => ((p j % M : ℤ) : ℝ) / M) (fun j => (q j : ℝ) / M)
    (fun j => p j / M)).1
  have e2 := (h1 τ (fun j => ((p j % M : ℤ) : ℝ) / M) (fun j => ((q j % M : ℤ) : ℝ) / M)
    (fun j => q j / M)).2
  rw [split p, e1, split q, e2, h3]
  have w694113 : ∀ x : Fin g → ℤ, (fun j => ((w438111 M hM x j : ℕ) : ℝ) / M) =
      fun j => ((x j % M : ℤ) : ℝ) / M := by
    intro x
    funext j
    rw [← Int.cast_natCast, w411321]
  rw [w694113, w694113]

lemma w346031 (X : Matrix (Fin g) (Fin g) ℤ) {x : Fin g → ℤ} {m : ℤ}
    (h : ∀ j, m ∣ x j) (i : Fin g) : m ∣ (X *ᵥ x) i := by
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => (h k).mul_left _

lemma w633589 (X V : Matrix (Fin g) (Fin g) ℤ) (w693917 : V * X = 1)
    {x y : Fin g → ℤ} {m : ℤ} (h : ∀ j, m ∣ (X *ᵥ x) j - (X *ᵥ y) j) (j : Fin g) :
    m ∣ x j - y j := by
  have e : x - y = V *ᵥ (X *ᵥ x - X *ᵥ y) := by
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, w693917, one_mulVec, one_mulVec]
  have := congrFun e j
  simp only [Pi.sub_apply] at this
  rw [this]
  exact w346031 V (fun i => by simpa only [Pi.sub_apply] using h i) j

lemma w499064 (X : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℤ) (c : ℤ)
    (j : Fin g) : c * (X *ᵥ v) j = (X *ᵥ fun k => c * v k) j := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma w432694 (X : Matrix (Fin g) (Fin g) ℤ) {v : Fin g → ℤ} {m : ℤ} (hm : m ≠ 0)
    (h : ∀ k, m ∣ v k) (j : Fin g) : (X *ᵥ v) j / m = (X *ᵥ fun k => v k / m) j := by
  have e : (X *ᵥ v) j = m * (X *ᵥ fun k => v k / m) j := by
    rw [w499064]
    exact congrFun (congrArg (X *ᵥ ·) (funext fun k => (Int.mul_ediv_cancel' (h k)).symm)) j
  rw [e, Int.mul_ediv_cancel_left _ hm]

lemma w496107 {M : ℕ} (c : w935068 g M) (j : Fin g) :
    (((w581133 M c).1 j : ℕ) : ℤ) = 4 * ((c.1 j : ℕ) : ℤ) / M % 2 := by
  simp [w581133]

lemma w253609 {M : ℕ} (c : w935068 g M) (j : Fin g) :
    (((w581133 M c).2 j : ℕ) : ℤ) = 4 * ((c.2 j : ℕ) : ℤ) / M % 2 := by
  simp [w581133]

lemma w698834 {M : ℕ} (c c' : w935068 g M) :
    w581133 M c = w581133 M c' ↔
      (∀ j, (2 : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) / M - 4 * ((c'.1 j : ℕ) : ℤ) / M) ∧
        ∀ j, (2 : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) / M - 4 * ((c'.2 j : ℕ) : ℤ) / M := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have e := congrArg (fun e => ((e.1 j : ℕ) : ℤ)) h
      simp only [w496107] at e
      exact Int.ModEq.dvd e.symm
    · have e := congrArg (fun e => ((e.2 j : ℕ) : ℤ)) h
      simp only [w253609] at e
      exact Int.ModEq.dvd e.symm
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · have e : (4 * ((c'.1 j : ℕ) : ℤ) / M) % 2 = (4 * ((c.1 j : ℕ) : ℤ) / M) % 2 :=
        Int.modEq_iff_dvd.mpr (h1 j)
      have := (w496107 c j).trans (e.symm.trans (w496107 c' j).symm)
      exact_mod_cast this
    · have e : (4 * ((c'.2 j : ℕ) : ℤ) / M) % 2 = (4 * ((c.2 j : ℕ) : ℤ) / M) % 2 :=
        Int.modEq_iff_dvd.mpr (h2 j)
      have := (w253609 c j).trans (e.symm.trans (w253609 c' j).symm)
      exact_mod_cast this

lemma w556462 {M : ℕ} (hM : 0 < M) {p : ℤ} (h : (M : ℤ) ∣ 4 * p) :
    (M : ℤ) ∣ 4 * (p % M) ∧ 4 * (p % M) / M % 2 = 4 * p / M % 2 := by
  obtain ⟨t, ht⟩ := h
  have w646646 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : 4 * (p % M) = M * (t - 4 * (p / M)) := by
    rw [Int.emod_def]
    linear_combination ht
  refine ⟨⟨_, e⟩, ?_⟩
  rw [e, ht, Int.mul_ediv_cancel_left _ w646646, Int.mul_ediv_cancel_left _ w646646]
  omega

lemma w550065 {M : ℕ} (f : w935068 g M → w935068 g M)
    (finj : Function.Injective f) (hq : ∀ c, w451533 M c → w451533 M (f c))
    (w005232 : ∀ c c', w451533 M c → w451533 M c' → w581133 M (f c) = w581133 M (f c') →
      w581133 M c = w581133 M c')
    (T : Finset (w935068 g M)) (hT : w699993 M T) :
    w699993 M (T.image f) := by
  obtain ⟨w097701, w789912⟩ := hT
  refine ⟨fun d hd => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    exact hq c (w097701 c hc)
  rw [Finset.coe_image]
  have hinj : Set.InjOn (w581133 M) (f '' T) := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h
    rw [w789912.injOn hc hc' (w005232 c c' (w097701 c hc) (w097701 c' hc') h)]
  have hmaps : Set.MapsTo (w581133 M) (f '' T) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun e _ j => ⟨Nat.mod_lt _ two_pos, Nat.mod_lt _ two_pos⟩
  refine ⟨hmaps, hinj, ?_⟩
  have hS := w789912.image_eq
  have hfin : ({e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} : Set ((Fin g → ℕ) × (Fin g → ℕ))).Finite :=
    hS ▸ (T.finite_toSet.image _)
  have heq := Set.eq_of_subset_of_ncard_le hmaps.image_subset (by
    rw [← hS, w789912.injOn.ncard_image, hinj.ncard_image, Set.ncard_image_of_injective _ finj])
    hfin
  intro e he
  rw [← heq] at he
  exact he

lemma w465037 {M : ℕ} (σ : w935068 g M ≃ w935068 g M)
    (hσ : ∀ T : Finset (w935068 g M), w699993 M T →
      w699993 M (T.map σ.toEmbedding))
    (T : Finset (w935068 g M)) (hT : w699993 M T) :
    w699993 M (T.map σ.symm.toEmbedding) := by
  let F : {T : Finset (w935068 g M) // w699993 M T} →
      {T : Finset (w935068 g M) // w699993 M T} :=
    fun T => ⟨T.1.map σ.toEmbedding, hσ T.1 T.2⟩
  have hF : Function.Injective F := fun T T' h =>
    Subtype.ext (Finset.map_injective σ.toEmbedding (congrArg Subtype.val h))
  obtain ⟨T', hT'⟩ := Finite.injective_iff_surjective.mp hF ⟨T, hT⟩
  have e : T.map σ.symm.toEmbedding = T'.1 := by
    have w573381 : T'.1.map σ.toEmbedding = T := congrArg Subtype.val hT'
    rw [← w573381]
    ext x
    simp [Finset.mem_map_equiv]
  rw [e]
  exact T'.2

lemma w424291 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₂₁ = γ'.toBlocks₂₁ * γ.toBlocks₁₁ + γ'.toBlocks₂₂ * γ.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

lemma w115454 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₂₂ = γ'.toBlocks₂₁ * γ.toBlocks₁₂ + γ'.toBlocks₂₂ * γ.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

lemma w307321 (A B C D C' D' τ : Matrix (Fin g) (Fin g) ℂ)
    (h : (C * τ + D)⁻¹ * (C * τ + D) = 1) :
    (C' * A + D' * C) * τ + (C' * B + D' * D) =
      (C' * ((A * τ + B) * (C * τ + D)⁻¹) + D') * (C * τ + D) := by
  have e : C' * ((A * τ + B) * (C * τ + D)⁻¹) * (C * τ + D) = C' * (A * τ + B) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [Matrix.add_mul _ D', e]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

lemma w705278 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : IsUnit (w072645 γ τ).det) :
    w072645 (γ' * γ) τ =
      w072645 γ' (w078386 γ τ) * w072645 γ τ := by
  have hinv := nonsing_inv_mul _ hτ
  simp only [w072645, w078386, w067932] at hinv ⊢
  rw [w424291, w115454, Matrix.map_add, Matrix.map_add, w357599,
    w357599, w357599, w357599]
  exact w307321 _ _ _ _ _ _ _ hinv
  all_goals exact fun a b => Int.cast_add a b

lemma w449512 (τ : Matrix (Fin g) (Fin g) ℂ) :
    w072645 1 τ = 1 := by
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j
    simp [toBlocks₂₁, one_apply]
  have w209487 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j
    simp [toBlocks₂₂, one_apply]
  simp [w072645, h21, w209487]

lemma w802449 {M : ℕ} (a : Fin g → Fin M) :
    (fun j => ((a j : ℕ) : ℝ) / M) = fun j => (((a j : ℕ) : ℤ) : ℝ) / M := by
  simp only [Int.cast_natCast]

lemma w847681 {M : ℕ} (hM : 0 < M) (a b : Fin g → ℤ) :
    exp (2 * Real.pi * I * (((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (b j : ℝ) / M : ℝ) : ℂ)) ^
      (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine w699346 (8 * (a ⬝ᵥ b)) ?_
  rw [w676251]
  push_cast
  field_simp

end w439130.w611278.w767757
