module
public import P.M91420
public import P.M90199

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open MvPolynomial Matrix w439130.V.w618655 w439130.w364882 v100749
open scoped Nat

section w713473

variable {c ι B : Type} [CommRing B]

def w809924 (c : Type) (w : ι → B) : MvPolynomial (c ⊕ ι) ℤ →+* MvPolynomial c B :=
  eval₂Hom (Int.castRingHom _) (Sum.elim X fun i => C (w i))

def w813612 (N : ℕ) (w : ι → B) : Prop :=
  ∀ b : B, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : B) ^ k * b = aeval w P

def w588491 {κ : Type} (t : κ → ℤ) (d : ℤ) (v : κ → MvPolynomial c B) :
    κ → MvPolynomial c B :=
  fun l => if t l ≤ d then homogeneousComponent (d - t l).toNat (v l) else 0

def w750473 {μ κ : Type} (ta : μ → ℤ) (tb : κ → ℤ)
    (D : Matrix μ κ (MvPolynomial c B)) : Prop :=
  ∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n

structure w162458 [Fintype c] [Fintype ι] (w : ι → B) (g : ℕ) {a b : ℕ} (ta : Fin a → ℤ)
    (tb : Fin b → ℤ) (D : Matrix (Fin a) (Fin b) (MvPolynomial c B)) : Prop where
  exists_small : ∃ A : Matrix (Fin a) (Fin b) (MvPolynomial (c ⊕ ι) ℤ),
    v721114 g A ∧ A.map (w809924 c w) = D
  homogeneous : w750473 ta tb D
  w616247 : ∀ k, 0 ≤ ta k ∧ ta k ≤ g
  w138048 : ∀ l, 0 ≤ tb l ∧ tb l ≤ g

end w713473

theorem w771538 (B : Type) [CommRing B] :
    w162458 (c := Unit) (ι := Empty) (B := B) Empty.elim 3 (a := 1) (b := 1) (fun _ => 0)
      (fun _ => 1) (Matrix.of fun _ _ => X ()) where
  exists_small := by
    refine ⟨Matrix.of fun _ _ => X (.inl ()), ⟨by simp, fun _ _ => ⟨by simp, ?_⟩⟩, ?_⟩
    · simp [support_X]
    · ext : 2
      simp [w809924]
  homogeneous _ _ _ := ⟨1, by simp, isHomogeneous_X _ _⟩
  w616247 _ := by simp
  w138048 _ := by simp

def w695996 (G : ℕ → ℕ) : Prop :=
  ∀ (E : w198150) (s : ℕ) (ι c : Type) [Fintype ι] [Fintype c] [LinearOrder c] (w : ι → E.K)
    (y : c → E.K) (N : ℕ), E.w889322 s w → E.w889322 s y → N ≠ 0 → (G s)! ∣ N →
    let 𝔞 := RingHom.ker (aeval (R := w116803 N w) y)
    (∀ F ∈ 𝔞, ∀ m, homogeneousComponent m F ∈ 𝔞) →
    (∀ a, Module.Flat (w116803 N w) (Localization.Away (Ideal.Quotient.mk 𝔞 (X a)))) →
    ∀ (B' ν : Type) [CommRing B'] [Algebra (w116803 N w) B'] (q m : ℕ), G s ≤ m →
      w712523 (w266051 𝔞 (ν →₀ B')) (w058857 𝔞 (ν →₀ B')) q m

def w166515 : Prop :=
  ∀ (c ι B : Type) [CommRing B] (N : ℕ) (w : ι → B), w813612 N w →
    ∀ F : MvPolynomial c B, ∃ (k : ℕ) (P : MvPolynomial (c ⊕ ι) ℤ),
      (N : MvPolynomial c B) ^ k * F = w809924 c w P

def w718710 : Prop :=
  ∀ (c ι B : Type) [CommRing B] (w : ι → B), RingHom.ker (w809924 c w) =
    (RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] B)).map
      (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (c ⊕ ι) ℤ)

def w880558 : Prop :=
  ∀ (c ι B : Type) [CommRing B] (w : ι → B) (n : ℕ) (P : MvPolynomial (c ⊕ ι) ℤ),
    w809924 c w (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P) =
      homogeneousComponent n (w809924 c w P) ∧
    (w809924 c w P).totalDegree ≤ P.totalDegree ∧
    ∀ g, v992012 g P →
      v992012 g (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P)

def w558039 : Prop :=
  ∀ G : ℕ → ℕ, w090038 G → ∀ (c ι κ B : Type) [Fintype c] [Fintype ι] [Fintype κ]
    [CommRing B] (N n g a b : ℕ) (w : ι → B) (h : κ → MvPolynomial ι ℤ)
    (A : Matrix (Fin a) (Fin b) (MvPolynomial (c ⊕ ι) ℤ)), w813612 N w → IsUnit (N : B) →
    IsUnit (n : B) → IsUnit ((G g)! : B) → Fintype.card κ ≤ g →
    (∀ j, aeval w (h j) = 0 ∧ v992012 g (h j)) →
    (∀ F : MvPolynomial ι ℤ, aeval w F = 0 → ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range h)) →
    v721114 g A → ∃ (m : ℕ) (A' : Matrix (Fin b) (Fin m) (MvPolynomial (c ⊕ ι) ℤ)),
      v721114 (G g) A' ∧
        ∀ v, A.map (w809924 c w) *ᵥ v = 0 ↔ ∃ z, A'.map (w809924 c w) *ᵥ z = v

def w910375 : Prop := w166515 → w718710 → w558039

def w814400 : Prop :=
  ∀ (c ι κ B K : Type) [CommRing B] [CommRing K] [Algebra B K] (N n : ℕ) (w : ι → B) (y : c → K)
    (f : κ → MvPolynomial (c ⊕ ι) ℤ), w813612 N w → IsUnit (N : B) → IsUnit (n : B) →
    (∀ j, aeval (Sum.elim y fun i => algebraMap B K (w i)) (f j) = 0) →
    (∀ F : MvPolynomial (c ⊕ ι) ℤ, aeval (Sum.elim y fun i => algebraMap B K (w i)) F = 0 →
      ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range f)) →
    RingHom.ker (aeval (R := B) y) = Ideal.span (Set.range fun j => w809924 c w (f j))

def w031685 : Prop := w166515 → w814400

def w567676 : Prop :=
  ∀ (c B μ κ : Type) [CommRing B] [Fintype κ] (ta : μ → ℤ) (tb : κ → ℤ)
    (D : Matrix μ κ (MvPolynomial c B)), w750473 ta tb D →
    ∀ v, D *ᵥ v = 0 → ∀ d, D *ᵥ w588491 tb d v = 0

def w727876 : Prop :=
  ∀ (c ι B : Type) [Fintype c] [Fintype ι] [CommRing B] (w : ι → B) (g b m : ℕ) (tb : Fin b → ℤ)
    (U : Submodule (MvPolynomial c B) (Fin b → MvPolynomial c B))
    (A : Matrix (Fin b) (Fin m) (MvPolynomial (c ⊕ ι) ℤ)), (∀ l, 0 ≤ tb l ∧ tb l ≤ g) →
    (∀ v ∈ U, ∀ d, w588491 tb d v ∈ U) → v721114 g A →
    (∀ v, v ∈ U ↔ ∃ z, A.map (w809924 c w) *ᵥ z = v) →
    ∃ (n : ℕ) (w525304 : Fin n → ℤ) (D : Matrix (Fin b) (Fin n) (MvPolynomial c B)),
      w162458 w (2 * g * (g + 1)) tb w525304 D ∧ ∀ v, v ∈ U ↔ ∃ z, D *ᵥ z = v

def w514060 : Prop := w880558 → w727876

def w289644 : Prop :=
  ∀ (c B : Type) [CommRing B] (r : ℕ) (P : ℕ → ∀ a b : ℕ, (Fin a → ℤ) → (Fin b → ℤ) →
      Matrix (Fin a) (Fin b) (MvPolynomial c B) → Prop),
    (∀ j a b ta tb D, P j a b ta tb D → w750473 ta tb D) →
    (∀ j < r, ∀ a b ta tb D, P j a b ta tb D → ∃ n w525304 D', P (j + 1) b n tb w525304 D' ∧
      ∀ v, D *ᵥ v = 0 ↔ ∃ z, D' *ᵥ z = v) →
    ∀ a b ta tb D, P 0 a b ta tb D →
      ∃ (C : w768258 c B) (h₀ : C.rank 0 = a) (h₁ : C.rank 1 = b),
        (∀ k, C.twist 0 k = ta (Fin.cast h₀ k)) ∧
        (∀ k l, C.diff 0 k l = D (Fin.cast h₀ k) (Fin.cast h₁ l)) ∧
        (∀ j < r, ∀ v, C.diff j *ᵥ v = 0 → ∃ z, C.diff (j + 1) *ᵥ z = v) ∧
        ∀ j ≤ r, P j (C.rank j) (C.rank (j + 1)) (C.twist j) (C.twist (j + 1)) (C.diff j)

end w439130.w611278.w451509
