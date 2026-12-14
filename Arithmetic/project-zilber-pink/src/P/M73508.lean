import P.M94213

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace w047994

theorem w004446 {ι : Type} [Fintype ι] (q : ι → ℚ) : ∃ F : ℕ, 0 < F ∧ ∃ r : ι → ℤ, ∀ i, (F : ℚ) * q i = r i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ r : ℤ, ((∏ i, (q i).den : ℕ) : ℚ) * q i = r := fun i => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨k * (q i).num, ?_⟩
    rw [hk]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  choose r hr using this
  exact ⟨r, hr⟩
theorem v817523 (A : v460876 g ℚ) : ∃ D : ℕ, 0 < D ∧ ∃ B : v460876 g ℤ, v886128 B = (D : ℚ) • A := by
  obtain ⟨F, hF, r, hr⟩ := w004446 fun p : w613553 g × w613553 g => A p.1 p.2
  exact ⟨F, hF, Matrix.of fun i j => r (i, j), by ext i j; exact (hr (i, j)).symm⟩
theorem w423111 {A B : v460876 g ℤ} (h : v886128 A = v886128 B) : A = B := by
  ext i j; exact Int.cast_injective (α := ℚ) (congrFun (congrFun h i) j)
theorem w415556 (A B : v460876 g ℤ) : v886128 (A + B) = v886128 A + v886128 B := by ext i j; simp [v886128]
theorem w660840 (A B : v460876 g ℤ) : v886128 (A - B) = v886128 A - v886128 B := by ext i j; simp [v886128]
theorem w475960 (n : ℤ) (A : v460876 g ℤ) : v886128 (n • A) = (n : ℚ) • v886128 A := by
  ext i j; simp only [v886128, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem w139867 {ι : Type} (s : Finset ι) (A : ι → v460876 g ℤ) : v886128 (∑ i ∈ s, A i) = ∑ i ∈ s, v886128 (A i) := by
  ext i j; simp [v886128, Matrix.sum_apply]
theorem w017108 {N : ℕ} {A B : v460876 g ℤ} (h : w217070 N A B) : ∃ Z : v460876 g ℤ, v886128 A - (N : ℚ) • v886128 Z = v886128 B := by
  choose z hz using h
  refine ⟨Matrix.of z, ?_⟩
  ext i j
  have := congrArg (Int.cast : ℤ → ℚ) (hz i j)
  simp only [Matrix.sub_apply] at this
  push_cast at this
  simp only [v886128, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  linarith
theorem w648475 (φ : Module.Dual ℚ (v460876 g ℚ)) : ∃ F : ℕ, 0 < F ∧ ∃ r : w613553 g × w613553 g → ℤ,
    ∀ Z : v460876 g ℤ, (F : ℚ) * φ (v886128 Z) = (∑ p, r p * Z p.1 p.2 : ℤ) := by
  obtain ⟨F, hF, r, hr⟩ := w004446 fun p : w613553 g × w613553 g => φ (Matrix.single p.1 p.2 1)
  refine ⟨F, hF, r, fun Z => ?_⟩
  have : v886128 Z = ∑ p : w613553 g × w613553 g, (Z p.1 p.2 : ℚ) • Matrix.single p.1 p.2 (1 : ℚ) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (v886128 Z)]
    simp [v886128]
  rw [this, map_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, ← hr p, smul_eq_mul]; ring

theorem w305471 (w510272 : w223325) (PP : Set ((v460876 g ℚ →ₗ[ℚ] v460876 g ℚ) × Submodule ℚ (v460876 g ℚ))) (a : ℕ → v460876 g ℤ)
    (h : ∀ p ∈ PP, ∃ E : ℕ, 0 < E ∧ ∀ N : ℕ, 0 < N → ∃ Z : v460876 g ℤ,
      (E : ℚ) • p.1 (v886128 (a N)) - (N : ℚ) • v886128 Z ∈ p.2) :
    ∃ D : ℕ, 0 < D ∧ ∀ N, 0 < N → ∃ B, (∀ p ∈ PP, p.1 (v886128 B) ∈ p.2) ∧ w217070 N (a (D * N)) B := by
  let Φ : Set (Module.Dual ℚ (v460876 g ℚ)) := {φ | ∃ p ∈ PP, ∃ l ∈ p.2.dualAnnihilator, φ = l ∘ₗ p.1}
  obtain ⟨T, hT, eT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Φ).1
    (IsNoetherian.noetherian (Submodule.span ℚ Φ))
  have row : ∀ φ : T, ∃ F : ℕ, 0 < F ∧ ∃ r : w613553 g × w613553 g → ℤ,
      (∀ Z : v460876 g ℤ, (F : ℚ) * φ.1 (v886128 Z) = (∑ p, r p * Z p.1 p.2 : ℤ)) ∧
      ∀ N : ℕ, 0 < N → (N : ℤ) ∣ ∑ p, r p * a N p.1 p.2 := by
    intro φ
    obtain ⟨p, hp, l, hl, e⟩ := hT φ.2
    obtain ⟨E, hE, w512847⟩ := h p hp
    obtain ⟨F, hF, r, hr⟩ := w648475 φ.1
    obtain ⟨F', hF', r', hr'⟩ := w648475 l
    have k : ∀ Z : v460876 g ℤ, ((E * F' * F : ℕ) : ℚ) * φ.1 (v886128 Z) =
        (∑ p, ((E * F' : ℕ) * r p) * Z p.1 p.2 : ℤ) := fun Z => by
      simp only [mul_assoc ((E * F' : ℕ) : ℤ), ← Finset.mul_sum]
      rw [Int.cast_mul, ← hr Z]; push_cast; ring
    refine ⟨E * F' * F, by positivity, fun p => (E * F' : ℕ) * r p, k, fun N hN => ?_⟩
    obtain ⟨Z, w512847⟩ := w512847 N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ w512847
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at z
    refine ⟨F * ∑ p, r' p * Z p.1 p.2, Int.cast_injective (α := ℚ) ?_⟩
    rw [← k, Int.cast_mul, Int.cast_mul, ← hr' Z, e, LinearMap.comp_apply]
    push_cast
    linear_combination ((F' : ℚ) * F) * z
  choose F hF r hr hd using row
  obtain ⟨D, hD, hy⟩ := w510272 (w613553 g × w613553 g) T (Matrix.of r)
  refine ⟨D, hD, fun N hN => ?_⟩
  obtain ⟨y, w253539, w281531⟩ := hy N (fun p => a (D * N) p.1 p.2) fun i => hd i (D * N) (Nat.mul_pos hD hN)
  refine ⟨Matrix.of fun i j => y (i, j), fun p hp => ?_, fun i j => w281531 (i, j)⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff p.2 _).1 fun l hl => ?_
  have m : l ∘ₗ p.1 ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (v460876 g ℚ))) :=
    eT ▸ Submodule.subset_span ⟨p, hp, l, hl, rfl⟩
  have : ∀ φ ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (v460876 g ℚ))),
      φ (v886128 (Matrix.of fun i j => y (i, j))) = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      have e := hr ⟨φ, hφ⟩ (Matrix.of fun i j => y (i, j))
      have e0 : (∑ p, r ⟨φ, hφ⟩ p * y p : ℤ) = 0 := congrFun w253539 ⟨φ, hφ⟩
      simp only [Matrix.of_apply, Prod.mk.eta, e0, Int.cast_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (hF _).ne')
    | zero => rfl
    | add _ _ _ _ a b => rw [LinearMap.add_apply, a, b, add_zero]
    | smul _ _ _ a => rw [LinearMap.smul_apply, a, smul_zero]
  exact this _ m

theorem v690283 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite f]
theorem w666946 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : v460876 g R) :
    f.mapMatrix (Aᵀ * J (Fin g) R + J (Fin g) R * A) =
      (f.mapMatrix A)ᵀ * J (Fin g) S + J (Fin g) S * f.mapMatrix A := by
  rw [map_add, map_mul, map_mul, v690283]; rfl
theorem w894666 {A : v460876 g ℤ} : w238469 (v886128 A) ↔ w238469 A := by
  have := w666946 (Int.castRingHom ℚ) A
  constructor
  · intro h; exact w423111 (this.trans (h.trans (by ext i j; simp [v886128])))
  · intro h; unfold w238469 at h; rw [h, map_zero] at this; exact this.symm
theorem w631626 (N : ℕ) {A : v460876 g ℤ} (h : w238469 A) : w238469 (w293067 N A) := by
  have := w666946 (Int.castRingHom (ZMod N)) A
  unfold w238469 at h; rw [h, map_zero] at this; exact this.symm
theorem w745746 {R : Type} [CommRing R] {u v A : v460876 g R} {k : ℤ} (h : u * v = 1)
    (hu : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (hA : w238469 A) : w238469 (u * A * v) := by
  have h' : vᵀ * uᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have : (u * A * v)ᵀ * J (Fin g) R + J (Fin g) R * (u * A * v) =
      vᵀ * (Aᵀ * (uᵀ * J (Fin g) R * u) + uᵀ * J (Fin g) R * u * A) * v := by
    simp only [transpose_mul, mul_add, add_mul, mul_assoc, h, mul_one]
    rw [← mul_assoc vᵀ uᵀ, h', one_mul]
  unfold w238469 at *
  rw [this, hu, mul_smul_comm, smul_mul_assoc, ← smul_add, hA, smul_zero, mul_zero, zero_mul]
theorem w145598 {ρ : ℂ ≃+* ℂ} {a b : w300491 g} {u : ℕ → v460876 g ℤ} (m : w180751 ρ a b u) {N : ℕ} (hN : 0 < N)
    {v A : v460876 g ℤ} (h : w217070 N (u N * v) 1) (hA : w238469 A) : w238469 (w293067 N (u N * A * v)) := by
  obtain ⟨k, -, c⟩ := m.mul N hN
  have e := w343131.1 c
  have e' := w343131.1 h
  have j : w293067 N (J (Fin g) ℤ) = J (Fin g) (ZMod N) := v690283 _
  rw [map_mul, map_mul, map_zsmul, j] at e
  rw [map_mul, map_one] at e'
  rw [map_mul, map_mul]
  exact w745746 e' e (w631626 N hA)
theorem w794373 {R : Type} [CommRing R] (W : v460876 g R) : w238469 (W + J (Fin g) R * Wᵀ * J (Fin g) R) := by
  unfold w238469
  simp only [transpose_add, transpose_mul, transpose_transpose, J_transpose, add_mul, mul_add, neg_mul, mul_neg,
    neg_neg, mul_assoc, J_squared, mul_one]
  rw [← mul_assoc (J (Fin g) R) (J (Fin g) R), J_squared]; simp
theorem w458894 {R : Type} [CommRing R] {W : v460876 g R} (h : w238469 W) : J (Fin g) R * Wᵀ * J (Fin g) R = W := by
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h, mul_neg, ← mul_assoc, J_squared]; simp
def w059037 (Y : v460876 g ℚ) : v460876 g ℚ →ₗ[ℚ] v460876 g ℚ := LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y
def w798515 (g : ℕ) : v460876 g ℚ →ₗ[ℚ] v460876 g ℚ :=
  LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ)
theorem w476304 (Y A : v460876 g ℚ) : w059037 Y A = A * Y - Y * A := rfl
theorem w728463 (A : v460876 g ℚ) : w798515 g A = Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A := rfl
theorem w881726 {N : ℕ} {A : v460876 g ℤ} (h : w238469 (w293067 N A)) :
    ∃ Z : v460876 g ℤ, ((1 : ℕ) : ℚ) • w798515 g (v886128 A) - (N : ℚ) • v886128 Z ∈ (⊥ : Submodule ℚ (v460876 g ℚ)) := by
  have : w217070 N (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) 0 :=
    w343131.2 ((w666946 (Int.castRingHom (ZMod N)) A).trans (h.trans (map_zero _).symm))
  obtain ⟨Z, w512847⟩ := w017108 this
  have e : v886128 (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) = w798515 g (v886128 A) := w666946 (Int.castRingHom ℚ) A
  refine ⟨Z, ?_⟩
  rw [Nat.cast_one, one_smul, ← e, w512847, Submodule.mem_bot]
  ext i j; simp [v886128]

end w047994
end w810138
