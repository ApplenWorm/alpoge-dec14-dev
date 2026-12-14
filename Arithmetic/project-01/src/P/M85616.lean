module
public import P.M46326
public import P.M59133

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w308576

open MvPolynomial v160468 Matrix w439130.v587466 w141474

def w476194 {R K E : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}
    {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : w689945 F B) (ι : E → F.w400530) (e : E)
    (a : Fin g) : B :=
  algebraMap R B (F.minor (Function.update π.base a (ι e))) * Ring.inverse (π.v668546 a)

def w681029 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g) (B : Type)
    [CommRing B] [Algebra R B] [Algebra B K] (π : w689945 F B), 0 < g → ∀ I : Fin g → F.w400530,
      (Matrix.of fun i a => w476194 π id (I i) a).det = algebraMap R B (F.minor I)

def w219898 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g) (B : Type)
    [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] (π : w689945 F B) (f : F.Frame)
    (i : F.Member) (d : Derivation ℤ K K), algebraMap R K (F.jacobian f) ≠ 0 →
    (∀ j, d (algebraMap R K (F.frame f j)) = if i = j then algebraMap R K (F.jacobian f) else 0) →
      ∀ b : B, d (algebraMap B K b) = algebraMap B K ((π.w802952 f).part i b)

def w520367 : Prop :=
  ∀ (R K E Θ : Type) [CommRing R] [Field K] [Algebra R K] [Fintype Θ] (g : ℕ)
    (F : w558219 R K g) (ι : E → F.w400530) (Λ : w673210 R E Θ g) (k : Type) [Field k]
    (ρ : F.v760493 k) (h : R) (T : Type) [CommRing T] [Algebra ρ.Red T] [Algebra k T]
    [IsScalarTower k ρ.Red T] (P : w970956 ρ h T), 0 < g → h ≠ 0 → (∃ o, F.den o ∣ h) → w339436 F ι Λ →
      ∃ c : w677178 P.v452872 Λ, c.η = w476194 P.patch ι

def w486465 : Prop :=
  ∀ (R K E : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (ι : E → F.w400530) (k : Type) [Field k] (ρ : F.v760493 k) (h h' : R) (T T' : Type)
    [CommRing T] [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] [CommRing T']
    [Algebra ρ.Red T'] [Algebra k T'] [IsScalarTower k ρ.Red T'] (P : w970956 ρ h T)
    (P' : w970956 ρ h' T') (φ : P.v452872.v684367 P'.v452872) (e : E),
      φ.matrix *ᵥ (fun i => φ.w830426 (P.v452872.w335355.base (w476194 P.patch ι e i))) =
        fun i => P'.v452872.w335355.base (w476194 P'.patch ι e i)

def w701662 : Prop :=
  ∀ (R K E : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : w558219 R K g)
    (ι : E → F.w400530) (k : Type) [Field k] (ρ : F.v760493 k) (h : R)
    (P : w970956 ρ h (FractionRing ρ.Red)) (Γ : P.v452872.w335355.v700250),
    (letI := P.algebra; w518590 (𝒟 := P.w335355) Γ) → F.w719261 = 1 →
    ∀ (t : kˣ) (φ : P.v452872.w924271 Γ t) (e : E),
      φ.matrix *ᵥ (fun i => φ.w830426 (P.v452872.w335355.base (w476194 P.patch ι e i))) =
        fun i => (t : k) • P.v452872.w335355.base (w476194 P.patch ι e i)

end w439130.w611278.w960669.w308576
