import Mathlib
import P.M43630

set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix
open E (w870640)

section w383562
variable {n n₁ : ℕ}

theorem w068459 (L : w148367 n) (R : Type) [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply]

theorem w482048 (L : w148367 n) {R : Type} [Field R] {T : w427199 n R} :
    T ∈ w481399 L R ↔ ∀ i, T * (L.c i).map (Int.cast : ℤ → R) = (L.c i).map (Int.cast : ℤ → R) * T := by
  constructor
  · intro h i
    have h' : ∀ x, T * ad L R x = ad L R x * T := h
    have := h' (Pi.single i 1)
    rwa [w068459] at this
  · intro h
    show ∀ x, T * ad L R x = ad L R x * T
    intro x
    simp only [ad, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]

theorem w888887 (L : w148367 n) {R : Type} [Field R] {T : w427199 n R} (hT : T ∈ w481399 L R) (x : w295602 n R) :
    ad L R (T *ᵥ x) = T * ad L R x := by
  have hT' : ∀ y, T * ad L R y = ad L R y * T := hT
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  simp only [Matrix.toLin'_apply]
  calc ad L R (T *ᵥ x) *ᵥ y = -(ad L R y *ᵥ (T *ᵥ x)) := w581521.L.w605519 _ _
    _ = -((ad L R y * T) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = -((T * ad L R y) *ᵥ x) := by rw [hT' y]
    _ = -(T *ᵥ (ad L R y *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
    _ = -(T *ᵥ (-(ad L R x *ᵥ y))) := by rw [w581521.L.w605519 y x]
    _ = (T * ad L R x) *ᵥ y := by rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem w568960 {L : w148367 n} {J₀ : w295602 n ℝ} (h : J₀ ∈ w715738 L) {R : Type} [Field R] [CharZero R]
    {T S : w427199 n R} (hT : T ∈ w481399 L R) (hS : S ∈ w481399 L R) : T * S = S * T := by
  have hT' : ∀ y, T * ad L R y = ad L R y * T := hT
  have hS' : ∀ y, S * ad L R y = ad L R y * S := hS
  have hT'' : ∀ y M, T * (ad L R y * M) = ad L R y * (T * M) := fun y M => by rw [← mul_assoc, hT', mul_assoc]
  have hS'' : ∀ y M, S * (ad L R y * M) = ad L R y * (S * M) := fun y M => by rw [← mul_assoc, hS', mul_assoc]
  have hD : T * S - S * T ∈ w481399 L R := by
    show ∀ y, (T * S - S * T) * ad L R y = ad L R y * (T * S - S * T)
    intro y
    simp only [sub_mul, mul_sub, mul_assoc, hS', hT', hT'', hS'']
  have h0 : ∀ x, (T * S - S * T) *ᵥ x = 0 := fun x => w581521.L.w128633 h (by
    rw [w888887 L hD, sub_mul, mul_assoc, hS' x, ← mul_assoc, ← w888887 L hT, mul_assoc, ← w888887 L hT, hS',
      sub_self])
  exact sub_eq_zero.1 (Matrix.toLin'.injective (LinearMap.ext fun x => by
    rw [Matrix.toLin'_apply, h0 x, map_zero, LinearMap.zero_apply]))

theorem w224422 {a b c : Type} [Fintype b] (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul (f := (σ : ℂ →+* ℂ))

theorem w843607 {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) : (A.map σ.symm).map σ = A := by
  ext i j; simp

theorem w894679 {a b : Type} (σ : ℂ ≃+* ℂ) (z : ℂ) (A : Matrix a b ℂ) : (z • A).map σ = σ z • A.map σ := by
  ext i j; simp

theorem w694365 (L : w148367 n) (σ : ℂ ≃+* ℂ) (x : w295602 n ℂ) :
    (ad L ℂ x).map σ = ad L ℂ (fun i => σ (x i)) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem w072788 {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℤ) : (w622489 ℂ A).map σ = w622489 ℂ A := by
  ext i j; simp [w622489]

theorem w497984 (L : w148367 n) (σ : ℂ ≃+* ℂ) {T : w427199 n ℂ} (hT : T ∈ w481399 L ℂ) : T.map σ ∈ w481399 L ℂ := by
  have hT' : ∀ y, T * ad L ℂ y = ad L ℂ y * T := hT
  show ∀ x, T.map σ * ad L ℂ x = ad L ℂ x * T.map σ
  intro x
  have e : ad L ℂ x = (ad L ℂ (fun i => σ.symm (x i))).map σ := by rw [w694365]; simp
  rw [e, ← w224422, ← w224422, hT']

structure w823197 (L : w148367 n) (L₁ : w148367 n₁) (J : Matrix (Fin n₁) (Fin n) ℂ) (J' : Matrix (Fin n) (Fin n₁) ℂ)
    (ε : w427199 n ℂ) : Prop where
  a : J' * J = ε
  b : J * ε = J
  c : ε * J' = J'
  d : J * J' ∈ w481399 L₁ ℂ
  e : ∀ ω ∈ w481399 L₁ ℂ, ∃ z : ℂ, ω * J = z • J
  f : ∀ x, ad L₁ ℂ (J *ᵥ x) = J * ad L ℂ x * J'
  g : ε ∈ w481399 L ℂ

variable {L : w148367 n} {L₁ : w148367 n₁} {J : Matrix (Fin n₁) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin n₁) ℂ} {ε : w427199 n ℂ}

theorem w823197.w731930 (h : w823197 L L₁ J J' ε) (σ : ℂ ≃+* ℂ) : w823197 L L₁ (J.map σ) (J'.map σ) (ε.map σ) where
  a := by rw [← w224422, h.a]
  b := by rw [← w224422, h.b]
  c := by rw [← w224422, h.c]
  d := by rw [← w224422]; exact w497984 L₁ σ h.d
  e ω hω := by
    obtain ⟨z, hz⟩ := h.e (ω.map σ.symm) (w497984 L₁ σ.symm hω)
    refine ⟨σ z, ?_⟩
    have h1 := congrArg (fun M => M.map σ) hz
    simp only [w224422, w843607, w894679] at h1
    exact h1
  f x := by
    have h1 := congrArg (fun M => M.map σ) (h.f (fun i => σ.symm (x i)))
    simp only [w224422, w694365] at h1
    have e1 : (fun i => σ ((J *ᵥ fun i => σ.symm (x i)) i)) = J.map σ *ᵥ x := by
      ext i; simp [Matrix.mulVec, dotProduct, map_sum]
    have e2 : (fun i => σ (σ.symm (x i))) = x := by ext i; simp
    rw [e1, e2] at h1
    exact h1
  g := w497984 L σ h.g

theorem w823197.w028875 (h : w823197 L L₁ J J' ε) : J' * (J * J') = J' := by rw [← Matrix.mul_assoc, h.a, h.c]

theorem w823197.w443014 (h : w823197 L L₁ J J' ε) : J * J' * J = J := by rw [Matrix.mul_assoc, h.a, h.b]

theorem w823197.w221971 (h : w823197 L L₁ J J' ε) : ε * ε = ε := by
  calc ε * ε = (J' * J) * ε := by rw [h.a]
    _ = J' * (J * ε) := Matrix.mul_assoc _ _ _
    _ = ε := by rw [h.b, h.a]

theorem w823197.e' (h : w823197 L L₁ J J' ε) {y₁ : w295602 n₁ ℝ} (hL₁ : y₁ ∈ w715738 L₁) {ω : w427199 n₁ ℂ} (hω : ω ∈ w481399 L₁ ℂ) {z : ℂ}
    (hz : ω * J = z • J) : J' * ω = z • J' := by
  calc J' * ω = (J' * (J * J')) * ω := by rw [h.w028875]
    _ = J' * (ω * (J * J')) := by rw [Matrix.mul_assoc, w568960 hL₁ h.d hω]
    _ = J' * ((ω * J) * J') := by rw [Matrix.mul_assoc ω]
    _ = z • (J' * (J * J')) := by rw [hz, Matrix.smul_mul, Matrix.mul_smul]
    _ = z • J' := by rw [h.w028875]
end w383562

section w069998
variable {n n₁ : ℕ}

theorem w951791 (L : w148367 n) {K : Type} [Field K] (κ : K →+* ℂ) (x : w295602 n K) :
    (ad L K x).map κ = ad L ℂ (fun i => κ (x i)) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem w159476 (L : w148367 n) {K : Type} [Field K] (κ : K →+* ℂ) {T : w427199 n K} (hT : T ∈ w481399 L K) :
    T.map κ ∈ w481399 L ℂ := by
  rw [w482048] at hT ⊢
  intro i
  have h1 := congrArg (fun M => M.map κ) (hT i)
  simp only [Matrix.map_mul (f := κ)] at h1
  have e : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
  rw [e] at h1
  exact h1

theorem w059211 (L : w148367 n) {T : w427199 n ℂ} (hT : T ∈ w481399 L ℂ) {M : w427199 n ℂ}
    (hM : ∀ ω : w427199 n ℚ, ω ∈ w481399 L ℚ → M * ω.map (Rat.cast : ℚ → ℂ) = ω.map (Rat.cast : ℚ → ℂ) * M) : M * T = T * M := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  let f : Module.Basis.ofVectorSpaceIndex ℚ ℂ → w427199 n ℚ := fun b => T.map (fun z => B.repr z b)
  have key : ∀ b (z : ℂ) (m : ℤ), B.repr (z * (m : ℂ)) b = B.repr z b * m := fun b z m => by
    have : z * (m : ℂ) = ((m : ℚ)) • z := by rw [Rat.smul_def]; push_cast; ring
    rw [this, map_smul]; simp [mul_comm]
  have w415429 : ∀ b (z : ℂ) (m : ℤ), B.repr ((m : ℂ) * z) b = m * B.repr z b := fun b z m => by
    rw [mul_comm, key, mul_comm]
  have hf : ∀ b, f b ∈ w481399 L ℚ := fun b => by
    rw [w482048] at hT ⊢
    intro i
    ext p q
    have h1 := congrArg (fun M : w427199 n ℂ => B.repr (M p q) b) (hT i)
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, key, w415429] at h1
    simpa [f, Matrix.mul_apply] using h1
  let S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ) := Finset.univ.biUnion fun p : Fin n × Fin n => (B.repr (T p.1 p.2)).support
  have hT' : T = ∑ b ∈ S, (B b : ℂ) • (f b).map (Rat.cast : ℚ → ℂ) := by
    ext p q
    have hsub : (B.repr (T p q)).support ⊆ S := fun b hb => Finset.mem_biUnion.2 ⟨(p, q), Finset.mem_univ _, hb⟩
    have h1 := B.linearCombination_repr (T p q)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub (fun i a => a • B i) (fun _ _ => zero_smul _ _)] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, f]
    conv_lhs => rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Rat.smul_def, mul_comm]
  rw [hT', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hM _ (hf b)]

theorem w148612 {D : w063846} {O : w427199 D.n ℤ} (h : E.w137743 D ⊤ O) (R : Type) [Field R] : w622489 R O ∈ w481399 D.L R := by
  have w512847 : ∀ i, O * D.L.c i = D.L.c i * O := fun i => by
    ext p j
    have e0 : (D.L.c i).map (Int.cast : ℤ → ℤ) = D.L.c i := by ext; simp
    have h1 := (h (Pi.single i 1) Submodule.mem_top).2 (Pi.single j 1) Submodule.mem_top
    rw [w068459, e0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at h1
    have h2 := congrFun h1 p
    simpa [Matrix.col_apply, Matrix.transpose_apply] using h2
  rw [w482048]
  intro i
  have e : (O * D.L.c i).map (Int.castRingHom R) = (D.L.c i * O).map (Int.castRingHom R) := by rw [w512847 i]
  rw [Matrix.map_mul, Matrix.map_mul] at e
  exact e

theorem w235688 {a b c : Type} [Fintype b] (R : Type) [CommRing R] (A : Matrix a b ℤ) (B : Matrix b c ℤ) :
    w622489 R (A * B) = w622489 R A * w622489 R B := Matrix.map_mul (f := Int.castRingHom R)

theorem w708664 (P O K' : w427199 n₁ ℂ) (ι' w425469 : Matrix (Fin n₁) (Fin n) ℂ) (k : w427199 n ℂ) (X : Matrix (Fin n) (Fin n₁) ℂ)
    (z : ℂ) (w445687 : P * O = O * P) (w994957 : P * ι' = w425469) (hz : O * w425469 = z • w425469) (hK : K' * w425469 = w425469 * k) :
    P * (O * ι' * k * X) = K' * (P * (O * ι' * X)) := by
  calc P * (O * ι' * k * X) = (P * O) * ι' * k * X := by simp only [Matrix.mul_assoc]
    _ = O * (P * ι') * k * X := by rw [w445687]; simp only [Matrix.mul_assoc]
    _ = (O * w425469) * k * X := by rw [w994957]
    _ = z • (w425469 * k * X) := by rw [hz]; simp only [Matrix.smul_mul]
    _ = z • (K' * w425469 * X) := by rw [hK]
    _ = K' * ((O * w425469) * X) := by rw [hz]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = K' * (O * (P * ι') * X) := by rw [w994957]
    _ = K' * (P * (O * ι' * X)) := by
        rw [show P * (O * ι' * X) = O * (P * ι') * X by
          rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P O, w445687]; simp only [Matrix.mul_assoc]]
end w069998

section w402837
variable {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q)

theorem w487447 (hε : ε ∈ w481399 D.L ℂ) : w823197 D.L D₁.L b.J b.J' ε :=
  ⟨b.w403562.1, b.w403562.2.1, b.w403562.2.2.1, b.w403562.2.2.2.2.1, b.w403562.2.2.2.2.2.1, b.w403562.2.2.2.2.2.2, hε⟩

theorem w030705 (σ : ℂ ≃+* ℂ) : b.J.map σ * b.J'.map σ * w622489 ℂ b.ι = b.J.map σ := by
  have h1 := congrArg (fun M => M.map σ) b.w403562.2.2.2.1
  simp only [w224422, w072788] at h1
  exact h1

theorem w742748 (hε : ε ∈ w481399 D.L ℂ) (σ : ℂ ≃+* ℂ) : b.J'.map σ * w622489 ℂ b.ι = ε.map σ := by
  have h := (w487447 b hε).w731930 σ
  calc b.J'.map σ * w622489 ℂ b.ι = (b.J'.map σ * (b.J.map σ * b.J'.map σ)) * w622489 ℂ b.ι := by rw [h.w028875]
    _ = b.J'.map σ * (b.J.map σ * b.J'.map σ * w622489 ℂ b.ι) := by simp only [Matrix.mul_assoc]
    _ = ε.map σ := by rw [w030705, h.a]

theorem w706490 : ∑ i, w622489 ℂ (b.O i) * w622489 ℂ b.ι * w622489 ℂ (b.X i) = 1 := by
  have h1 := congrArg (fun M => M.map (Int.cast : ℤ → ℂ)) b.one.1
  ext p q
  have h2 := congrFun (congrFun h1 p) q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, w622489] at h2 ⊢
  push_cast at h2
  exact h2

theorem w693335 (K : Type) [Field K] : ∑ i, w622489 K (b.O i * b.ι) * w622489 K (b.X i) = 1 := by
  have h1 := congrArg (fun M => M.map (Int.cast : ℤ → K)) b.one.1
  ext p q
  have h2 := congrFun (congrFun h1 p) q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, w622489] at h2 ⊢
  push_cast at h2 ⊢
  exact h2

theorem w580104 (ρ : ℂ ≃+* ℂ) : ∃ τ₀ ∈ b.s, w822690 F ρ τ₀ ∧ (∀ t ∈ b.s, w822690 F ρ t → t = τ₀) ∧ b.J.map ρ = b.J.map τ₀ ∧
    b.J'.map ρ = b.J'.map τ₀ ∧ ∀ τ ∈ b.s, τ ≠ τ₀ → b.J'.map ρ * b.J.map τ = 0 := by
  obtain ⟨τ₀, ⟨h0s, w455118⟩, hu⟩ := (b.rat.2.2.2.2.1 ρ).2
  refine ⟨τ₀, h0s, w455118, fun t ht ha => hu t ⟨ht, ha⟩, ?_, ?_, ?_⟩
  · ext i j; exact w455118 _ (b.rat.1 i j)
  · ext i j; exact w455118 _ (b.rat.2.1 i j)
  · intro τ hτ w713276
    have hna : ¬ w822690 F (τ.trans ρ.symm) (.refl ℂ) := fun w535100 => w713276 (hu τ ⟨hτ, fun z hz => by
      have := w535100 z hz
      simp only [RingEquiv.trans_apply, RingEquiv.refl_apply] at this
      rw [show ρ z = ρ (ρ.symm (τ z)) by rw [this], RingEquiv.apply_symm_apply]⟩)
    have h1 := congrArg (fun M => M.map ρ) ((b.rat.2.2.2.2.1 (τ.trans ρ.symm)).1 hna)
    simp only [w224422] at h1
    have e : (b.J.map (τ.trans ρ.symm)).map ρ = b.J.map τ := by ext; simp
    rw [e] at h1
    simpa using h1

theorem w772310 {σ : ℂ ≃+* ℂ} (hσ : σ ∈ b.s) : ∀ τ ∈ b.s, τ ≠ σ → b.J'.map σ * b.J.map τ = 0 := by
  obtain ⟨τ₀, _, -, hu, -, -, ho⟩ := w580104 b σ
  have e := hu σ hσ (fun _ _ => rfl)
  subst e
  exact ho
end w402837

section w921141
variable {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q)

def w921141 (kf : (ℂ ≃+* ℂ) → w427199 D.n ℂ) : w427199 D₁.n ℂ := ∑ σ ∈ b.s, b.J.map σ * kf σ * b.J'.map σ

include b in
theorem w866910 : w650035 F ε := fun i j => by
  rw [← b.w403562.1, Matrix.mul_apply]
  exact IntermediateField.sum_mem _ fun r _ => IntermediateField.mul_mem _ (b.rat.2.1 i r) (b.rat.1 r j)

variable (hε : ε ∈ w481399 D.L ℂ)
include hε

theorem w939465 (k : w427199 D.n ℂ) (hk : ∀ T ∈ w481399 D.L ℂ, k * T = T * k) : b.ext ℂ k = w921141 b fun _ => k := by
  have hs : ∑ σ ∈ b.s, (b.J * b.J').map σ = 1 := b.rat.2.2.2.2.2
  have w443008 : ∀ σ ∈ b.s, (b.J * b.J').map σ * b.ext ℂ k = b.J.map σ * k * b.J'.map σ := by
    intro σ _
    have h := (w487447 b hε).w731930 σ
    have hP : (b.J * b.J').map σ = b.J.map σ * b.J'.map σ := w224422 _ _ _
    have hK : b.J.map σ * k * b.J'.map σ * b.J.map σ = b.J.map σ * k := by
      rw [Matrix.mul_assoc (b.J.map σ * k), h.a, Matrix.mul_assoc, hk _ h.g, ← Matrix.mul_assoc, h.b]
    have w994957 := w030705 b σ
    rw [hP]
    unfold w708367.ext
    rw [Matrix.mul_sum]
    have term : ∀ i, b.J.map σ * b.J'.map σ * (w622489 ℂ (b.O i * b.ι) * k * w622489 ℂ (b.X i)) =
        b.J.map σ * k * b.J'.map σ * (b.J.map σ * b.J'.map σ * (w622489 ℂ (b.O i) * w622489 ℂ b.ι * w622489 ℂ (b.X i))) := fun i => by
      obtain ⟨z, hz⟩ := h.e _ (w148612 (b.one.2 i) ℂ)
      rw [w235688]
      exact w708664 _ _ _ _ _ k _ z (w568960 D₁.mem h.d (w148612 (b.one.2 i) ℂ)) w994957 hz hK
    rw [Finset.sum_congr rfl fun i _ => term i, ← Matrix.mul_sum, ← Matrix.mul_sum, w706490, Matrix.mul_one,
      ← Matrix.mul_assoc, hK]
  calc b.ext ℂ k = (∑ σ ∈ b.s, (b.J * b.J').map σ) * b.ext ℂ k := by rw [hs, Matrix.one_mul]
    _ = w921141 b (fun _ => k) := by rw [Matrix.sum_mul]; exact Finset.sum_congr rfl w443008

variable (kf : (ℂ ≃+* ℂ) → w427199 D.n ℂ)

theorem w214296 {τ : ℂ ≃+* ℂ} (hτ : τ ∈ b.s) : w921141 b kf * b.J.map τ = b.J.map τ * kf τ * ε.map τ := by
  unfold w921141
  rw [Matrix.sum_mul, Finset.sum_eq_single τ]
  · rw [Matrix.mul_assoc (b.J.map τ * kf τ), ((w487447 b hε).w731930 τ).a]
  · intro σ hσ w713276
    rw [Matrix.mul_assoc (b.J.map σ * kf σ), w772310 b hσ τ hτ (Ne.symm w713276), Matrix.mul_zero]
  · intro h; exact absurd hτ h

theorem w649182 (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ) (ρ : ℂ ≃+* ℂ) :
    ∃ τ₀ ∈ b.s, w822690 F ρ τ₀ ∧ b.J'.map ρ * w921141 b kf = kf τ₀ * b.J'.map ρ := by
  obtain ⟨τ₀, h0, ha, -, w513829, hJ', ho⟩ := w580104 b ρ
  have h := (w487447 b hε).w731930 τ₀
  have w585043 : ε.map ρ = ε.map τ₀ := by ext i j; exact ha _ (w866910 b i j)
  refine ⟨τ₀, h0, ha, ?_⟩
  unfold w921141
  rw [Matrix.mul_sum, Finset.sum_eq_single τ₀]
  · rw [hJ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.a, ← hk _ h0, Matrix.mul_assoc, h.c]
  · intro σ hσ w713276
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ho σ hσ w713276, Matrix.zero_mul, Matrix.zero_mul]
  · intro h; exact absurd h0 h

theorem w908547 (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ) {σ : ℂ ≃+* ℂ} (hσ : σ ∈ b.s) :
    b.J'.map σ * w921141 b kf = kf σ * b.J'.map σ := by
  obtain ⟨τ₀, h0, ha, e⟩ := w649182 b hε kf hk σ
  obtain ⟨t, -, -, hu, -⟩ := w580104 b σ
  have e1 := hu σ hσ (fun _ _ => rfl)
  have e2 := hu τ₀ h0 ha
  rw [e, e2.trans e1.symm]

theorem w123332 {T : w427199 D₁.n ℂ} (hT : T ∈ w481399 D₁.L ℂ) : T * w921141 b kf = w921141 b kf * T := by
  unfold w921141
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := (w487447 b hε).w731930 σ
  obtain ⟨z, hz⟩ := h.e T hT
  have hz' := h.e' D₁.mem hT hz
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.mul_assoc (b.J.map σ * kf σ) (b.J'.map σ) T, hz']
  simp only [Matrix.smul_mul, Matrix.mul_smul]

theorem w817219 (kf' : (ℂ ≃+* ℂ) → w427199 D.n ℂ) (hk' : ∀ σ ∈ b.s, kf' σ * ε.map σ = ε.map σ * kf' σ) :
    w921141 b kf * w921141 b kf' = w921141 b (fun σ => kf σ * kf' σ) := by
  calc w921141 b kf * w921141 b kf' = ∑ σ ∈ b.s, b.J.map σ * kf σ * b.J'.map σ * w921141 b kf' := Matrix.sum_mul _ _ _
    _ = ∑ σ ∈ b.s, b.J.map σ * kf σ * (b.J'.map σ * w921141 b kf') := by simp only [Matrix.mul_assoc]
    _ = ∑ σ ∈ b.s, b.J.map σ * kf σ * (kf' σ * b.J'.map σ) :=
        Finset.sum_congr rfl fun σ hσ => by rw [w908547 b hε kf' hk' hσ]
    _ = w921141 b (fun σ => kf σ * kf' σ) := by unfold w921141; simp only [Matrix.mul_assoc]

theorem w447436 (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ)
    (hH : ∀ σ ∈ b.s, ∀ a, kf σ * ad D.L ℂ a = ad D.L ℂ (kf σ *ᵥ a) * kf σ) (y : w295602 D₁.n ℂ) :
    w921141 b kf * ad D₁.L ℂ y = ad D₁.L ℂ (w921141 b kf *ᵥ y) * w921141 b kf := by
  have hy : y = ∑ τ ∈ b.s, b.J.map τ *ᵥ (b.J'.map τ *ᵥ y) := by
    conv_lhs => rw [← Matrix.one_mulVec y, ← b.rat.2.2.2.2.2]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [w224422, ← Matrix.mulVec_mulVec]
  have one : ∀ τ ∈ b.s, ∀ a, w921141 b kf * ad D₁.L ℂ (b.J.map τ *ᵥ a) =
      ad D₁.L ℂ (w921141 b kf *ᵥ (b.J.map τ *ᵥ a)) * w921141 b kf := by
    intro τ hτ a
    have h := (w487447 b hε).w731930 τ
    have w573381 : w921141 b kf *ᵥ (b.J.map τ *ᵥ a) = b.J.map τ *ᵥ (kf τ *ᵥ (ε.map τ *ᵥ a)) := by
      rw [Matrix.mulVec_mulVec, w214296 b hε kf hτ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [w573381]
    calc w921141 b kf * ad D₁.L ℂ (b.J.map τ *ᵥ a) = b.J.map τ * kf τ * ε.map τ * ad D.L ℂ a * b.J'.map τ := by
          rw [h.f, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w214296 b hε kf hτ]
      _ = b.J.map τ * (kf τ * ad D.L ℂ (ε.map τ *ᵥ a)) * b.J'.map τ := by
          simp only [w888887 D.L h.g, Matrix.mul_assoc]
      _ = b.J.map τ * ad D.L ℂ (kf τ *ᵥ (ε.map τ *ᵥ a)) * (kf τ * b.J'.map τ) := by
          rw [hH τ hτ]; simp only [Matrix.mul_assoc]
      _ = b.J.map τ * ad D.L ℂ (kf τ *ᵥ (ε.map τ *ᵥ a)) * (b.J'.map τ * w921141 b kf) := by
          rw [w908547 b hε kf hk hτ]
      _ = ad D₁.L ℂ (b.J.map τ *ᵥ (kf τ *ᵥ (ε.map τ *ᵥ a))) * w921141 b kf := by
          simp only [h.f, Matrix.mul_assoc]
  rw [hy, w581521.L.w963047, Matrix.mulVec_sum, w581521.L.w963047, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun τ hτ => one τ hτ _

theorem w586871 (k : w427199 D.n ℂ) (hk : ∀ T ∈ w481399 D.L ℂ, k * T = T * k) :
    w921141 b (fun _ => k) * w622489 ℂ b.ι = w622489 ℂ b.ι * k := by
  calc w921141 b (fun _ => k) * w622489 ℂ b.ι = ∑ σ ∈ b.s, b.J.map σ * k := by
        unfold w921141
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have h := (w487447 b hε).w731930 σ
        rw [Matrix.mul_assoc (b.J.map σ * k), w742748 b hε, Matrix.mul_assoc, hk _ h.g, ← Matrix.mul_assoc, h.b]
    _ = (∑ σ ∈ b.s, (b.J * b.J').map σ) * w622489 ℂ b.ι * k := by
        rw [Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [w224422, w030705]
    _ = w622489 ℂ b.ι * k := by rw [b.rat.2.2.2.2.2, Matrix.one_mul]
end w921141

section w805476
variable {n n₁ : ℕ} {L : w148367 n} {L₁ : w148367 n₁} {J : Matrix (Fin n₁) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin n₁) ℂ}
  {ε : w427199 n ℂ}

def w805476 (J : Matrix (Fin n₁) (Fin n) ℂ) (J' : Matrix (Fin n) (Fin n₁) ℂ) (ε : w427199 n ℂ) (k : w427199 n₁ ℂ) : w427199 n ℂ :=
  J' * k * J + (1 - ε)

theorem w823197.w513829 (h : w823197 L L₁ J J' ε) : J * (1 - ε) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h.b, sub_self]
theorem w823197.w255835 (h : w823197 L L₁ J J' ε) : (1 - ε) * J' = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.c, sub_self]
theorem w823197.v559972 (h : w823197 L L₁ J J' ε) : (1 - ε) * (1 - ε) = 1 - ε := by
  rw [sub_mul, one_mul, mul_sub, mul_one, h.w221971, sub_self, sub_zero]
theorem w823197.w076847 (h : w823197 L L₁ J J' ε) : ε * (1 - ε) = 0 := by rw [mul_sub, mul_one, h.w221971, sub_self]
theorem w823197.w894379 (h : w823197 L L₁ J J' ε) : ∀ x, (1 - ε) * ad L ℂ x = ad L ℂ x * (1 - ε) := fun x => by
  rw [sub_mul, mul_sub, one_mul, mul_one, (h.g : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε) x]

variable (h : w823197 L L₁ J J' ε) {k : w427199 n₁ ℂ} (w967363 : k * (J * J') = (J * J') * k)
include h

include w967363 in
theorem w469166 : J' * k = w805476 J J' ε k * J' := by
  calc J' * k = J' * (J * J') * k := by rw [h.w028875]
    _ = J' * (k * (J * J')) := by rw [w967363]; simp only [Matrix.mul_assoc]
    _ = w805476 J J' ε k * J' := by
        unfold w805476
        rw [Matrix.add_mul, h.w255835, add_zero]
        simp only [Matrix.mul_assoc]

theorem w155025 : w805476 J J' ε k * (1 - ε) = 1 - ε := by
  unfold w805476
  rw [add_mul, Matrix.mul_assoc (J' * k) J (1 - ε), h.w513829, Matrix.mul_zero, zero_add, h.v559972]

include w967363 in
theorem w290358 (k' : w427199 n₁ ℂ) : w805476 J J' ε k * w805476 J J' ε k' = w805476 J J' ε (k * k') := by
  unfold w805476
  have e1 : J' * k * J * (J' * k' * J) = J' * (k * k') * J := by
    calc J' * k * J * (J' * k' * J) = J' * (k * (J * J')) * k' * J := by simp only [Matrix.mul_assoc]
      _ = J' * (J * J') * k * k' * J := by rw [w967363]; simp only [Matrix.mul_assoc]
      _ = J' * (k * k') * J := by rw [h.w028875]; simp only [Matrix.mul_assoc]
  have w922698 : J' * k * J * (1 - ε) = 0 := by rw [Matrix.mul_assoc (J' * k) J, h.w513829, Matrix.mul_zero]
  have hz2 : (1 - ε) * (J' * k' * J) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.w255835, Matrix.zero_mul, Matrix.zero_mul]
  rw [add_mul, mul_add, mul_add, e1, w922698, hz2, h.v559972, add_zero, zero_add]

theorem w734119 : w805476 J J' ε 1 = 1 := by
  unfold w805476
  rw [Matrix.mul_one, h.a, add_sub_cancel]

include w967363 in
theorem w600497 (hH : ∀ a, k * ad L₁ ℂ a = ad L₁ ℂ (k *ᵥ a) * k) (a : w295602 n ℂ) :
    w805476 J J' ε k * ad L ℂ a = ad L ℂ (w805476 J J' ε k *ᵥ a) * w805476 J J' ε k := by
  have hg : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε := h.g
  have w894379 : (1 - ε) ∈ w481399 L ℂ := h.w894379
  set b' := J' *ᵥ (k *ᵥ (J *ᵥ a)) with hb'
  have w247319 : w805476 J J' ε k *ᵥ a = b' + (1 - ε) *ᵥ a := by
    unfold w805476
    rw [Matrix.add_mulVec, hb']
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have w531709 : J *ᵥ b' = k *ᵥ (J *ᵥ a) := by
    have e : J * (J' * (k * J)) = k * J := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← w967363, Matrix.mul_assoc, h.w443014]
    rw [hb']
    simp only [Matrix.mulVec_mulVec, e]
  have w567088 : ε *ᵥ b' = b' := by
    rw [hb']
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h.c]
  have w742306 : ε * ad L ℂ b' = ad L ℂ b' := by rw [← w888887 L h.g, w567088]
  have hAε : J * ad L ℂ a * ε = J * ad L ℂ a := by
    rw [Matrix.mul_assoc, ← hg a, ← Matrix.mul_assoc, h.b]
  have e1 : J * ad L ℂ b' * J' * k = k * J * ad L ℂ a * J' := by
    calc J * ad L ℂ b' * J' * k = ad L₁ ℂ (J *ᵥ b') * k := by rw [h.f]
      _ = ad L₁ ℂ (k *ᵥ (J *ᵥ a)) * k := by rw [w531709]
      _ = k * ad L₁ ℂ (J *ᵥ a) := (hH _).symm
      _ = k * J * ad L ℂ a * J' := by rw [h.f]; simp only [Matrix.mul_assoc]
  have key : ad L ℂ b' * (J' * k * J) = J' * k * J * ad L ℂ a := by
    calc ad L ℂ b' * (J' * k * J) = ε * ad L ℂ b' * (J' * k * J) := by rw [w742306]
      _ = J' * (J * ad L ℂ b' * J' * k) * J := by rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J' * (k * J * ad L ℂ a * J') * J := by rw [e1]
      _ = J' * k * (J * ad L ℂ a * ε) := by rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J' * k * J * ad L ℂ a := by rw [hAε]; simp only [Matrix.mul_assoc]
  have w959584 : ad L ℂ b' * (1 - ε) = 0 := by
    calc ad L ℂ b' * (1 - ε) = ε * ad L ℂ b' * (1 - ε) := by rw [w742306]
      _ = ad L ℂ b' * ε * (1 - ε) := by rw [hg b']
      _ = 0 := by rw [mul_assoc, h.w076847, mul_zero]
  have w823203 : (1 - ε) * ad L ℂ a * (J' * k * J) = 0 := by
    rw [h.w894379 a, mul_assoc, ← Matrix.mul_assoc (1 - ε) (J' * k) J, ← Matrix.mul_assoc (1 - ε) J' k, h.w255835,
      Matrix.zero_mul, Matrix.zero_mul, mul_zero]
  have w748634 : (1 - ε) * ad L ℂ a * (1 - ε) = (1 - ε) * ad L ℂ a := by rw [h.w894379 a, mul_assoc, h.v559972]
  have w266797 : ad L ℂ (w805476 J J' ε k *ᵥ a) = ad L ℂ b' + (1 - ε) * ad L ℂ a := by
    rw [w247319, w581521.L.w512220, w888887 L w894379]
  rw [w266797]
  show (J' * k * J + (1 - ε)) * ad L ℂ a = (ad L ℂ b' + (1 - ε) * ad L ℂ a) * (J' * k * J + (1 - ε))
  calc (J' * k * J + (1 - ε)) * ad L ℂ a = J' * k * J * ad L ℂ a + (1 - ε) * ad L ℂ a := add_mul _ _ _
    _ = ad L ℂ b' * (J' * k * J) + ad L ℂ b' * (1 - ε) +
        ((1 - ε) * ad L ℂ a * (J' * k * J) + (1 - ε) * ad L ℂ a * (1 - ε)) := by
        rw [key, w959584, w823203, w748634, add_zero, zero_add]
    _ = (ad L ℂ b' + (1 - ε) * ad L ℂ a) * (J' * k * J + (1 - ε)) := by rw [add_mul, mul_add, mul_add]

theorem w406374 {y₀ : w295602 n ℝ} (hL : y₀ ∈ w715738 L) {y₁ : w295602 n₁ ℝ} (hL₁ : y₁ ∈ w715738 L₁) {T : w427199 n ℂ} (hT : T ∈ w481399 L ℂ) :
    ∃ z : ℂ, T * ε = z • ε := by
  have w176530 : T * ε = ε * T := w568960 hL hT h.g
  have hT' : ∀ x, T * ad L ℂ x = ad L ℂ x * T := hT
  have hg : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε := h.g
  have hP : ∀ x, J * J' * ad L₁ ℂ x = ad L₁ ℂ x * (J * J') := h.d
  have w146387 : (1 - J * J') ∈ w481399 L₁ ℂ := fun x => by rw [sub_mul, mul_sub, one_mul, mul_one, hP x]
  have w592612 : ∀ x, (1 - J * J') * ad L₁ ℂ x = ad L₁ ℂ x * (1 - J * J') := w146387
  have w617143 : J * T * J' * (1 - J * J') = 0 := by
    rw [mul_sub, mul_one, Matrix.mul_assoc (J * T) J' (J * J'), h.w028875, sub_self]
  have w020316 : (1 - J * J') * (J * T * J') = 0 := by
    have e : J * J' * (J * T * J') = J * T * J' := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.w443014]
    rw [sub_mul, one_mul, e, sub_self]
  have hc : ∀ c, J * T * J' * (J * ad L ℂ c * J') = J * ad L ℂ c * J' * (J * T * J') := fun c => by
    calc J * T * J' * (J * ad L ℂ c * J') = J * (T * (ε * ad L ℂ c)) * J' := by
          rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J * (ad L ℂ c * (ε * T)) * J' := by
          rw [hg c, ← mul_assoc, hT' c, mul_assoc, ← w176530, w176530]
      _ = J * ad L ℂ c * J' * (J * T * J') := by rw [← h.a]; simp only [Matrix.mul_assoc]
  have hT₁ : J * T * J' ∈ w481399 L₁ ℂ := by
    show ∀ y, J * T * J' * ad L₁ ℂ y = ad L₁ ℂ y * (J * T * J')
    intro y
    have hy : ad L₁ ℂ y = J * ad L ℂ (J' *ᵥ y) * J' + (1 - J * J') * ad L₁ ℂ y := by
      rw [← h.f, ← w888887 L₁ w146387, ← w581521.L.w512220, Matrix.mulVec_mulVec, sub_mulVec, one_mulVec, add_sub_cancel]
    rw [hy, mul_add, add_mul, hc, ← mul_assoc, w617143, zero_mul, w592612 y, mul_assoc, w020316, mul_zero]
  obtain ⟨z, hz⟩ := h.e _ hT₁
  refine ⟨z, ?_⟩
  have e2 : J' * (J * T * J' * J) = T * ε := by
    calc J' * (J * T * J' * J) = (J' * J) * T * (J' * J) := by simp only [Matrix.mul_assoc]
      _ = T * ε := by rw [h.a, ← w176530, mul_assoc, h.w221971]
  rw [← e2, hz, Matrix.mul_smul, h.a]

theorem w097026 {y₀ : w295602 n ℝ} (hL : y₀ ∈ w715738 L) {y₁ : w295602 n₁ ℝ} (hL₁ : y₁ ∈ w715738 L₁) {T : w427199 n ℂ} (hT : T ∈ w481399 L ℂ) :
    T * w805476 J J' ε k = w805476 J J' ε k * T := by
  obtain ⟨z, hz⟩ := w406374 h hL hL₁ hT
  have w176530 : T * ε = ε * T := w568960 hL hT h.g
  have w502870 : T * J' = z • J' := by rw [← h.c, ← Matrix.mul_assoc, hz, Matrix.smul_mul]
  have w918564 : J * T = z • J := by rw [← h.b, Matrix.mul_assoc, ← w176530, hz, Matrix.mul_smul]
  unfold w805476
  rw [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, w176530, ← Matrix.mul_assoc T (J' * k) J,
    ← Matrix.mul_assoc T J' k, w502870, Matrix.mul_assoc (J' * k) J T, w918564]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
end w805476

section w415076
variable {n : ℕ}

theorem w854931 {L : w148367 n} {R : Type} [CommRing R] {g : w427199 n R} :
    w581521.L.w954675 L g ↔ ∀ i, g * (L.c i).map (Int.cast : ℤ → R) = ad L R (g *ᵥ Pi.single i 1) * g := by
  constructor
  · intro h i
    have h' : ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g := h
    have := h' (Pi.single i 1)
    rwa [w068459] at this
  · intro h
    show ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
    intro x
    have e1 : x = ∑ i, x i • (Pi.single i 1 : Fin n → R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc g * ad L R x = g * ad L R (∑ i, x i • Pi.single i 1) := by rw [← e1]
      _ = ∑ i, x i • (g * (L.c i).map (Int.cast : ℤ → R)) := by
          rw [w581521.L.w963047, Finset.mul_sum]; simp only [w581521.L.w758509, w068459, Matrix.mul_smul]
      _ = ∑ i, x i • (ad L R (g *ᵥ Pi.single i 1) * g) := by simp only [h]
      _ = ad L R (g *ᵥ ∑ i, x i • Pi.single i 1) * g := by
          rw [Matrix.mulVec_sum, w581521.L.w963047, Finset.sum_mul]
          simp only [Matrix.mulVec_smul, w581521.L.w758509, Matrix.smul_mul]
      _ = ad L R (g *ᵥ x) * g := by rw [← e1]

theorem w926961 {K : Type} [Field K] (κ : K →+* ℂ) (g : w427199 n K) (i : Fin n) :
    (fun j => κ ((g *ᵥ Pi.single i 1) j)) = g.map κ *ᵥ Pi.single i 1 := by
  ext j
  rw [RingHom.map_mulVec]
  congr 1
  ext m
  by_cases hm : m = i
  · subst hm; simp
  · simp [Pi.single_apply, hm]

theorem w289697 {L : w148367 n} {K : Type} [Field K] (κ : K →+* ℂ) {g : w427199 n K}
    (h : ∀ y, g.map κ * ad L ℂ y = ad L ℂ (g.map κ *ᵥ y) * g.map κ) : w581521.L.w954675 L g := by
  rw [w854931]
  intro i
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), w951791]
  have e1 : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
  rw [e1, w926961, ← w068459 L ℂ i]
  exact h _

theorem w979337 {L : w148367 n} {K : Type} [Field K] (κ : K →+* ℂ) {g : w427199 n K} (h : w581521.L.w954675 L g) :
    ∀ y, g.map κ * ad L ℂ y = ad L ℂ (g.map κ *ᵥ y) * g.map κ := by
  have hC : w581521.L.w954675 L (g.map κ) := by
    rw [w854931] at h ⊢
    intro i
    have h1 := congrArg (fun M => M.map κ) (h i)
    simp only [Matrix.map_mul (f := κ), w951791] at h1
    have e1 : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
    rw [e1, w926961] at h1
    exact h1
  exact hC

theorem w251647 {L : w148367 n} {K : Type} [Field K] (κ : K →+* ℂ) {g : w427199 n K}
    (h : ∀ T ∈ w481399 L ℂ, T * g.map κ = g.map κ * T) : ∀ T ∈ w481399 L K, T * g = g * T := fun T hT =>
  Matrix.map_injective κ.injective (by simp only [Matrix.map_mul (f := κ)]; exact h _ (w159476 L κ hT))

theorem w621683 (L : w148367 n) (K : Type) [Field K] (κ : K →+* ℂ) {k : w427199 n K}
    (hk : ∀ T ∈ w481399 L K, T * k = k * T) : ∀ T ∈ w481399 L ℂ, k.map κ * T = T * k.map κ := by
  haveI : CharZero K := RingHom.charZero κ
  intro T hT
  refine w059211 L hT fun ω hω => ?_
  have w651674 : ω.map (Rat.cast : ℚ → K) ∈ w481399 L K := by
    rw [w482048] at hω ⊢
    intro i
    have h1 := congrArg (fun M => M.map (Rat.castHom K)) (hω i)
    simp only [Matrix.map_mul (f := Rat.castHom K)] at h1
    have e : ((L.c i).map (Int.cast : ℤ → ℚ)).map (Rat.castHom K) = (L.c i).map (Int.cast : ℤ → K) := by ext; simp
    rw [e] at h1
    exact h1
  have h1 := congrArg (fun M => M.map κ) (hk _ w651674)
  simp only [Matrix.map_mul (f := κ)] at h1
  have e : (ω.map (Rat.cast : ℚ → K)).map κ = ω.map (Rat.cast : ℚ → ℂ) := by ext; simp
  rw [e] at h1
  exact h1.symm

theorem w002864 {L : w148367 n} {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K) :
    w581521.L.w954675 L (g : w427199 n K) ∧ w581521.L.w954675 L ((g⁻¹ : GL (Fin n) K) : w427199 n K) ∧ (∀ T ∈ w481399 L K, T * (g : w427199 n K) = g * T) ∧
      ∀ T ∈ w481399 L K, T * ((g⁻¹ : GL (Fin n) K) : w427199 n K) = (g⁻¹ : GL (Fin n) K) * T := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨a1, a2⟩ := (Submonoid.mem_units_iff _ _).1 h1
  obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨a1, a2, Submonoid.mem_centralizer_iff.1 c1, Submonoid.mem_centralizer_iff.1 c2⟩

theorem w448199 {L : w148367 n} {K : Type} [Field K] (g : GL (Fin n) K) (a1 : w581521.L.w954675 L (g : w427199 n K))
    (a2 : w581521.L.w954675 L ((g⁻¹ : GL (Fin n) K) : w427199 n K)) (c1 : ∀ T ∈ w481399 L K, T * (g : w427199 n K) = g * T)
    (c2 : ∀ T ∈ w481399 L K, T * ((g⁻¹ : GL (Fin n) K) : w427199 n K) = (g⁻¹ : GL (Fin n) K) * T) : g ∈ G L K :=
  Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨a1, a2⟩,
    (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.mem_centralizer_iff.2 c1, Submonoid.mem_centralizer_iff.2 c2⟩⟩
end w415076

section w192567
variable {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q)

theorem w508421 {K : Type} [Field K] (κ : K →+* ℂ) (k : w427199 D.n K) : (b.ext K k).map κ = b.ext ℂ (k.map κ) := by
  ext p r
  simp only [w708367.ext, Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, w622489, map_sum, map_mul, map_intCast]

theorem w286477 {K : Type} [Field K] (κ : K →+* ℂ) {a c : Type} (A : Matrix a c ℤ) : (w622489 K A).map κ = w622489 ℂ A := by
  ext; simp [w622489]

theorem w863972 (K : Type) [Field K] : b.ext K 1 = 1 := by
  unfold w708367.ext
  simp only [Matrix.mul_one]
  exact w693335 b K

variable (hε : ε ∈ w481399 D.L ℂ) (K : Type) [Field K] (κ : K →+* ℂ)
include hε κ

theorem w214621 {k k' : w427199 D.n K} (hk : ∀ T ∈ w481399 D.L K, T * k = k * T) (hk' : ∀ T ∈ w481399 D.L K, T * k' = k' * T) :
    b.ext K k * b.ext K k' = b.ext K (k * k') := by
  have c1 := w621683 D.L K κ hk
  have c2 := w621683 D.L K κ hk'
  have w915672 : ∀ T ∈ w481399 D.L ℂ, (k.map κ * k'.map κ) * T = T * (k.map κ * k'.map κ) := fun T hT => by
    rw [mul_assoc, c2 T hT, ← mul_assoc, c1 T hT, mul_assoc]
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), w508421]
  rw [w939465 b hε _ c1, w939465 b hε _ c2, w939465 b hε _ w915672,
    w817219 b hε _ _ (fun σ _ => c2 _ ((w487447 b hε).w731930 σ).g)]

theorem w715035 {k : w427199 D.n K} (hk : ∀ T ∈ w481399 D.L K, T * k = k * T) (hH : w581521.L.w954675 D.L k) :
    w581521.L.w954675 D₁.L (b.ext K k) :=
  w289697 κ (fun y => by
    have c1 := w621683 D.L K κ hk
    rw [w508421, w939465 b hε _ c1]
    exact w447436 b hε _ (fun σ _ => c1 _ ((w487447 b hε).w731930 σ).g) (fun σ _ => w979337 κ hH) y)

theorem w634473 {k : w427199 D.n K} (hk : ∀ T ∈ w481399 D.L K, T * k = k * T) :
    ∀ T ∈ w481399 D₁.L K, T * b.ext K k = b.ext K k * T :=
  w251647 κ (fun T hT => by
    rw [w508421, w939465 b hε _ (w621683 D.L K κ hk)]
    exact w123332 b hε _ hT)

theorem w069732 {k : w427199 D.n K} (hk : ∀ T ∈ w481399 D.L K, T * k = k * T) :
    b.ext K k * w622489 K b.ι = w622489 K b.ι * k := by
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), w508421, w286477]
  rw [w939465 b hε _ (w621683 D.L K κ hk)]
  exact w586871 b hε _ (w621683 D.L K κ hk)

theorem w394486 {k : w427199 D.n K} (hk : ∀ T ∈ w481399 D.L K, T * k = k * T) (σ : ℂ ≃+* ℂ) :
    b.J'.map σ * (b.ext K k).map κ = k.map κ * b.J'.map σ := by
  have c1 := w621683 D.L K κ hk
  rw [w508421, w939465 b hε _ c1]
  obtain ⟨τ₀, -, -, e⟩ := w649182 b hε (fun _ => k.map κ) (fun σ _ => c1 _ ((w487447 b hε).w731930 σ).g) σ
  exact e

def w192567 : G D.L K →* G D₁.L K where
  toFun k := ⟨⟨b.ext K k.1.1, b.ext K (k⁻¹).1.1,
      by
        have e : k.1.1 * (k⁻¹).1.1 = 1 := k.1.mul_inv
        rw [w214621 b hε K κ (w002864 k.2).2.2.1 (w002864 k⁻¹.2).2.2.1, e, w863972],
      by
        have e : (k⁻¹).1.1 * k.1.1 = 1 := k.1.inv_mul
        rw [w214621 b hε K κ (w002864 k⁻¹.2).2.2.1 (w002864 k.2).2.2.1, e, w863972]⟩,
    w448199 _ (w715035 b hε K κ (w002864 k.2).2.2.1 (w002864 k.2).1)
      (w715035 b hε K κ (w002864 k⁻¹.2).2.2.1 (w002864 k⁻¹.2).1)
      (w634473 b hε K κ (w002864 k.2).2.2.1) (w634473 b hε K κ (w002864 k⁻¹.2).2.2.1)⟩
  map_one' := Subtype.ext (Units.ext (w863972 b K))
  map_mul' k k' := Subtype.ext (Units.ext (w214621 b hε K κ (w002864 k.2).2.2.1 (w002864 k'.2).2.2.1).symm)

theorem w435833 : ∃ Φ : G D.L K →* G D₁.L K, ∀ k, (Φ k).1.1 = b.ext K k.1.1 ∧
    (Φ k).1.1 * w622489 K b.ι = w622489 K b.ι * k.1.1 ∧
      ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (Φ k).1.1.map κ = k.1.1.map κ * b.J'.map σ :=
  ⟨w192567 b hε K κ, fun k => ⟨rfl, w069732 b hε K κ (w002864 k.2).2.2.1,
    fun σ => w394486 b hε K κ (w002864 k.2).2.2.1 σ⟩⟩
end w192567

section w687026
variable {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q) (hε : ε ∈ w481399 D.L ℂ)
include hε

theorem w593197 (σ : ℂ ≃+* ℂ) (k : GL (Fin D₁.n) ℂ) (hk : k ∈ G D₁.L ℂ) : ∃ k₀ ∈ G D.L ℂ,
    b.J'.map σ * k.1 = k₀.1 * b.J'.map σ ∧ k₀.1 * (1 - ε.map σ) = 1 - ε.map σ := by
  have h := (w487447 b hε).w731930 σ
  obtain ⟨a1, a2, c1, c2⟩ := w002864 hk
  have w967363 : (k : w427199 D₁.n ℂ) * (b.J.map σ * b.J'.map σ) = (b.J.map σ * b.J'.map σ) * (k : w427199 D₁.n ℂ) :=
    (c1 _ h.d).symm
  have hkP' : ((k⁻¹ : GL (Fin D₁.n) ℂ) : w427199 D₁.n ℂ) * (b.J.map σ * b.J'.map σ) =
      (b.J.map σ * b.J'.map σ) * ((k⁻¹ : GL (Fin D₁.n) ℂ) : w427199 D₁.n ℂ) := (c2 _ h.d).symm
  let k₀ : GL (Fin D.n) ℂ := ⟨w805476 (b.J.map σ) (b.J'.map σ) (ε.map σ) (k : w427199 D₁.n ℂ),
    w805476 (b.J.map σ) (b.J'.map σ) (ε.map σ) ((k⁻¹ : GL (Fin D₁.n) ℂ) : w427199 D₁.n ℂ),
    by rw [w290358 h w967363, k.mul_inv, w734119 h],
    by rw [w290358 h hkP', k.inv_mul, w734119 h]⟩
  refine ⟨k₀, w448199 _ (fun a => w600497 h w967363 a1 a) (fun a => w600497 h hkP' a2 a)
    (fun T hT => w097026 h D.mem D₁.mem hT) (fun T hT => w097026 h D.mem D₁.mem hT), w469166 h w967363, w155025 h⟩
end w687026

section w659788
open IntermediateField

theorem w400462 {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    (e : Algebra.adjoin A (Set.range ((↑) : t → ℂ)) ≃+* Algebra.adjoin A (Set.range ((↑) : t → ℂ))) :
    ∃ σ : ℂ ≃+* ℂ, ∀ s, σ (algebraMap _ ℂ s) = algebraMap _ ℂ (e s) := by
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : t → ℂ) ht
  exact ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun s => IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e s⟩

theorem w929080 {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    (α : A ≃+* A) : ∃ σ : ℂ ≃+* ℂ, ∀ a : A, σ (algebraMap A ℂ a) = algebraMap A ℂ (α a) := by
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv (↥t) α)).trans ht.1.aevalEquiv.toRingEquiv
  obtain ⟨σ, hσ⟩ := w400462 ht e
  refine ⟨σ, fun a => ?_⟩
  have h1 := hσ (algebraMap A _ a)
  have e1 : e (algebraMap A _ a) = algebraMap A _ (α a) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    try rfl
  rw [e1, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h1
  exact h1

theorem w405859 {ι : Type} (A : Type) [CommRing A] (i₀ : ι) :
    ∃ φ : MvPolynomial ι A ≃ₐ[A] MvPolynomial ι A, φ (MvPolynomial.X i₀) = MvPolynomial.X i₀ + 1 := by
  classical
  let f : ι → MvPolynomial ι A := fun i => MvPolynomial.X i + if i = i₀ then 1 else 0
  let g : ι → MvPolynomial ι A := fun i => MvPolynomial.X i - if i = i₀ then 1 else 0
  refine ⟨AlgEquiv.ofAlgHom (MvPolynomial.aeval f) (MvPolynomial.aeval g) ?_ ?_, ?_⟩
  · apply MvPolynomial.algHom_ext; intro i
    by_cases h : i = i₀ <;> simp [f, g, h]
  · apply MvPolynomial.algHom_ext; intro i
    by_cases h : i = i₀ <;> simp [f, g, h]
  · simp [f]

theorem w378038 {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    {z : ℂ} (hz : z ∈ t) : ∃ σ : ℂ ≃+* ℂ, σ z = z + 1 := by
  obtain ⟨φ, hφ⟩ := w405859 (ι := t) A ⟨z, hz⟩
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans φ.toRingEquiv).trans ht.1.aevalEquiv.toRingEquiv
  obtain ⟨σ, hσ⟩ := w400462 ht e
  refine ⟨σ, ?_⟩
  have hX : algebraMap _ ℂ (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩)) = z := by
    rw [ht.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  have h1 := hσ (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩))
  have e1 : e (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩)) = ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩ + 1) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_apply, hφ]
  rw [e1, hX] at h1
  simpa only [map_add, map_one, hX] using h1

theorem w929449 {z : ℂ} (hz : IsAlgebraic ℚ z) (hr : ∀ r : ℚ, (r : ℂ) ≠ z) :
    ∃ α : algebraicClosure ℚ ℂ ≃+* algebraicClosure ℚ ℂ,
      α ⟨z, mem_algebraicClosure_iff.2 hz⟩ ≠ ⟨z, mem_algebraicClosure_iff.2 hz⟩ := by
  classical
  set A := algebraicClosure ℚ ℂ
  set a : A := ⟨z, mem_algebraicClosure_iff.2 hz⟩
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have w264578 : IsIntegral ℚ z := hz.isIntegral
  have hm : minpoly ℚ a = minpoly ℚ z :=
    (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ A ℂ) (algebraMap A ℂ).injective a).symm
  have w795580 : 2 ≤ (minpoly ℚ z).natDegree := by
    have h1 := minpoly.natDegree_pos w264578
    have h2 : (minpoly ℚ z).natDegree ≠ 1 := fun h => by
      obtain ⟨r, hr'⟩ := minpoly.natDegree_eq_one_iff.1 h
      exact hr r (by rw [← hr']; simp)
    omega
  have hsep : (minpoly ℚ z).Separable := (minpoly.irreducible w264578).separable
  have w749051 : ((minpoly ℚ z).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := ℂ) hsep w749051
  have w525093 : z ∈ (minpoly ℚ z).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]; exact ⟨minpoly.ne_zero w264578, minpoly.aeval ℚ z⟩
  obtain ⟨⟨z', hz'⟩, w713276⟩ := Fintype.exists_ne_of_one_lt_card
    (by convert (show 1 < Fintype.card ↥((minpoly ℚ z).rootSet ℂ) by rw [hcard]; omega))
    (⟨z, w525093⟩ : ↥((minpoly ℚ z).rootSet ℂ))
  have hne' : z' ≠ z := fun h => w713276 (Subtype.ext h)
  rw [Polynomial.mem_rootSet] at hz'
  have w600198 : IsAlgebraic ℚ z' := ⟨minpoly ℚ z, hz'.1, hz'.2⟩
  set a' : A := ⟨z', mem_algebraicClosure_iff.2 w600198⟩
  have w303989 : a' ∈ (minpoly ℚ a).aroots A := by
    rw [hm, Polynomial.mem_aroots]
    refine ⟨hz'.1, ?_⟩
    apply (algebraMap A ℂ).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hz'.2
  let ϕ : ℚ⟮a⟯ →ₐ[ℚ] A := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨a', w303989⟩
  let ψ : A →ₐ[ℚ] A := ϕ.liftNormal A
  have hψ : ψ a = a' := by
    have h1 := AlgHom.liftNormal_commutes ϕ A (AdjoinSimple.gen ℚ a)
    rw [AdjoinSimple.algebraMap_gen, algHomAdjoinIntegralEquiv_symm_apply_gen] at h1
    exact h1
  have hbij : Function.Bijective ψ := Algebra.IsAlgebraic.algHom_bijective ψ
  refine ⟨(AlgEquiv.ofBijective ψ hbij).toRingEquiv, ?_⟩
  show ψ a ≠ a
  rw [hψ]
  intro h
  exact hne' (congrArg Subtype.val h)

theorem w659788 (z : ℂ) (hz : ∀ τ : ℂ ≃+* ℂ, τ z = z) : ∃ r : ℚ, (r : ℂ) = z := by
  by_contra hr
  push_neg at hr
  by_cases halg : IsAlgebraic ℚ z
  · obtain ⟨α, hα⟩ := w929449 halg hr
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis (algebraicClosure ℚ ℂ) ℂ
    obtain ⟨σ, hσ⟩ := w929080 ht α
    have h1 := hσ ⟨z, mem_algebraicClosure_iff.2 halg⟩
    have e0 : algebraMap (algebraicClosure ℚ ℂ) ℂ ⟨z, mem_algebraicClosure_iff.2 halg⟩ = z := rfl
    rw [e0, hz] at h1
    exact hα (Subtype.ext h1.symm)
  · have hT : Transcendental (algebraicClosure ℚ ℂ) z := Transcendental.algebraicClosure halg
    have hs : AlgebraicIndepOn (algebraicClosure ℚ ℂ) id ({z} : Set ℂ) :=
      (algebraicIndependent_singleton_iff (R := algebraicClosure ℚ ℂ)
        (x := fun i : ({z} : Set ℂ) => id (i : ℂ)) ⟨z, rfl⟩).2 hT
    obtain ⟨t, hzt, ht⟩ := exists_isTranscendenceBasis_superset hs
    obtain ⟨σ, hσ⟩ := w378038 ht (hzt rfl)
    rw [hz] at hσ
    have h1 : (1 : ℂ) = 0 := by linear_combination -hσ
    exact one_ne_zero h1
end w659788

section w741713
variable {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q)

noncomputable def w509610 (ρ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ := Classical.choose (w580104 b ρ)

theorem w222954 (ρ : ℂ ≃+* ℂ) : w509610 b ρ ∈ b.s ∧ w822690 F ρ (w509610 b ρ) ∧ ∀ t ∈ b.s, w822690 F ρ t → t = w509610 b ρ :=
  have h := Classical.choose_spec (w580104 b ρ)
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem w873741 (M : w427199 D₁.n ℂ) (hM : w650035 F M) (τ : ℂ ≃+* ℂ) :
    (∑ σ ∈ b.s, M.map σ).map τ = ∑ σ ∈ b.s, M.map σ := by
  have e1 : (∑ σ ∈ b.s, M.map σ).map τ = ∑ σ ∈ b.s, M.map (σ.trans τ) := by
    ext p r; simp [Matrix.sum_apply, map_sum]
  rw [e1]
  refine Finset.sum_nbij' (fun σ => w509610 b (σ.trans τ)) (fun σ => w509610 b (σ.trans τ.symm))
    (fun σ _ => (w222954 b _).1) (fun σ _ => (w222954 b _).1) ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨-, ha, -⟩ := w222954 b (σ.trans τ)
    obtain ⟨-, -, hu⟩ := w222954 b ((w509610 b (σ.trans τ)).trans τ.symm)
    exact (hu σ hσ fun z hz => by simp only [RingEquiv.trans_apply]; rw [← ha z hz]; simp).symm
  · intro σ hσ
    obtain ⟨-, ha, -⟩ := w222954 b (σ.trans τ.symm)
    obtain ⟨-, -, hu⟩ := w222954 b ((w509610 b (σ.trans τ.symm)).trans τ)
    exact (hu σ hσ fun z hz => by simp only [RingEquiv.trans_apply]; rw [← ha z hz]; simp).symm
  · intro σ _
    obtain ⟨-, ha, -⟩ := w222954 b (σ.trans τ)
    ext p r
    exact ha _ (hM p r)

theorem w350360 {A₀ : w427199 D.n ℂ} (hA : w650035 F A₀) : w650035 F (b.J * A₀ * b.J') := fun i j => by
  simp only [Matrix.mul_apply]
  exact IntermediateField.sum_mem _ fun r _ => IntermediateField.mul_mem _
    (IntermediateField.sum_mem _ fun t _ => IntermediateField.mul_mem _ (b.rat.1 i t) (hA t r)) (b.rat.2.1 r j)

theorem w789731 (A₀ : w427199 D.n ℂ) : w921141 b (fun σ => A₀.map σ) = ∑ σ ∈ b.s, (b.J * A₀ * b.J').map σ := by
  unfold w921141; simp only [w224422]

theorem w194829 : w921141 b (fun _ => 1) = 1 := by
  unfold w921141
  rw [← b.rat.2.2.2.2.2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_one, w224422]

theorem w052005 {n : ℕ} (Y : w427199 n ℂ) (hY : ∀ τ : ℂ ≃+* ℂ, Y.map τ = Y) :
    ∃ w626625 : w427199 n ℚ, w626625.map (Rat.cast : ℚ → ℂ) = Y := by
  choose f hf using fun p r => w659788 (Y p r) (fun τ => congrFun (congrFun (hY τ) p) r)
  exact ⟨Matrix.of f, by ext p r; exact hf p r⟩

variable (hε : ε ∈ w481399 D.L ℂ)
include hε

theorem w341150 (A₀ : GL (Fin D.n) ℂ) (hA₀ : A₀ ∈ G D.L ℂ) (hF : w650035 F A₀.1) : ∃ A, b.w938593 A A₀.1 := by
  obtain ⟨a1, a2, c1, c2⟩ := w002864 hA₀
  set kf : (ℂ ≃+* ℂ) → w427199 D.n ℂ := fun σ => A₀.1.map σ with hkf
  set kf' : (ℂ ≃+* ℂ) → w427199 D.n ℂ := fun σ => (A₀⁻¹ : GL (Fin D.n) ℂ).1.map σ with w062307
  have hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ := fun σ _ => by
    have := congrArg (fun M => M.map σ) (c1 ε hε)
    simp only [w224422] at this
    exact this.symm
  have hk' : ∀ σ ∈ b.s, kf' σ * ε.map σ = ε.map σ * kf' σ := fun σ _ => by
    have := congrArg (fun M => M.map σ) (c2 ε hε)
    simp only [w224422] at this
    exact this.symm
  have hH : ∀ σ ∈ b.s, ∀ a, kf σ * ad D.L ℂ a = ad D.L ℂ (kf σ *ᵥ a) * kf σ := fun σ _ =>
    w979337 (σ : ℂ →+* ℂ) a1
  have hY : ∀ τ : ℂ ≃+* ℂ, (w921141 b kf).map τ = w921141 b kf := fun τ => by
    rw [hkf, w789731]; exact w873741 b _ (w350360 b hF) τ
  obtain ⟨w626625, w166180⟩ := w052005 _ hY
  have w329685 : w626625.map (Rat.castHom ℂ) = w921141 b kf := w166180
  have w294601 : w921141 b kf * w921141 b kf' = 1 := by
    rw [w817219 b hε kf kf' hk']
    have e : (fun σ => kf σ * kf' σ) = fun _ => (1 : w427199 D.n ℂ) := by
      funext σ
      rw [hkf, w062307]
      simp only
      rw [← w224422, show (A₀ : w427199 D.n ℂ) * (A₀⁻¹ : GL (Fin D.n) ℂ) = 1 from A₀.mul_inv]
      ext i j; simp [Matrix.one_apply]
    rw [e, w194829]
  have w557112 : IsUnit w626625.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 := congrArg Matrix.det w294601
    have hd : (w626625.map (Rat.castHom ℂ)).det = (Rat.castHom ℂ) w626625.det := (RingHom.map_det (Rat.castHom ℂ) w626625).symm
    rw [Matrix.det_mul, Matrix.det_one, ← w329685, hd, h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have w403411 : w581521.L.w954675 D₁.L w626625 := w289697 (Rat.castHom ℂ) (fun y => by
    rw [w329685]; exact w447436 b hε kf hk hH y)
  have w362383 : ∀ T ∈ w481399 D₁.L ℚ, T * w626625 = w626625 * T := w251647 (Rat.castHom ℂ) (fun T hT => by
    rw [w329685]; exact w123332 b hε kf hT)
  refine ⟨Matrix.nonsingInvUnit w626625 w557112, w448199 _ w403411 (w581521.L.w954675.v308409 w403411 (Matrix.mul_nonsing_inv w626625 w557112)) w362383
    (fun T hT => ?_), ?_⟩
  · show T * w626625⁻¹ = w626625⁻¹ * T
    calc T * w626625⁻¹ = w626625⁻¹ * (w626625 * T) * w626625⁻¹ := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ w557112, one_mul]
      _ = w626625⁻¹ * (T * w626625) * w626625⁻¹ := by rw [w362383 T   hT]
      _ = w626625⁻¹ * T := by rw [mul_assoc, mul_assoc,               Matrix.mul_nonsing_inv _ w557112, mul_one]
  · show b.J' * w626625.map (Rat.cast : ℚ → ℂ) = A₀.1 * b.J'
    rw [w166180]
    obtain ⟨τ₀, -, ha, e⟩ := w649182 b hε kf hk (RingEquiv.refl ℂ)
    have e1 : b.J'.map (RingEquiv.refl ℂ) = b.J' := by ext; simp
    have e2 : kf τ₀ = A₀.1 := by ext i j; exact (ha _ (hF i j)).symm
    rw [e1, e2] at e
    exact e
end w741713

theorem w037199 : w745613 := by
  unfold w745613 w671555
  intro D D₁ F ε q b hε
  exact ⟨fun K _ κ => w435833 b hε K κ, fun A₀ hA₀ hF => w341150 b hε A₀ hA₀ hF,
    fun σ k hk => w593197 b hε σ k hk⟩

end w581521.w608183
