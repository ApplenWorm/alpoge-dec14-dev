module
public import P.M25607
public import P.M21121
public import P.M00354

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w439130.v587466 TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

variable (K) in
def v108557 (h : R) : Subalgebra R K := Algebra.adjoin R {(algebraMap R K h)⁻¹}

def w383236 {ι : Type} (y : ι → K) {m : ℕ} (β : Fin m → ι) : K := ∏ i, y (β i)

theorem w378628 (B : Type) [CommRing B] [Algebra B K] {ι : Type} (y : ι → K) {m : ℕ}
    (β : Fin m → ι) : w383236 y β ∈ w189907 B y m := by
  induction m with
  | zero => simp [w383236, w189907, Submodule.one_eq_span]
  | succ m ih =>
    rw [w383236, Fin.prod_univ_castSucc, w189907, pow_succ]
    exact Submodule.mul_mem_mul (ih _) (Submodule.subset_span ⟨_, rfl⟩)

variable (R K) in
structure w558219 (g : ℕ) where
  w069212 : Type
  w400530 : Type
  Open : Type
  w042895 : Type
  Frame : Type
  Member : Type
  [w923835 : Fintype w069212]
  [w053233 : LinearOrder w069212]
  [w560587 : Fintype w400530]
  [w267061 : Fintype Open]
  [w673313 : Fintype w042895]
  [w434064 : Fintype Frame]
  [w276538 : Fintype Member]
  [w556132 : DecidableEq Member]
  injective : Function.Injective (algebraMap R K)
  scale : K →+* K
  exists_sum : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
    (∀ d, scale (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d
  coord : w069212 → K
  w867504 : ∀ a, coord a ≠ 0
  w262637 : ∀ a, scale (coord a) = coord a
  origin : w069212
  den : Open → R
  den_ne_zero : ∀ k, den k ≠ 0
  w034165 : ∀ k, ∃ d : ℕ, scale (algebraMap R K (den k)) = 2 ^ d * algebraMap R K (den k)
  deriv : Fin g → Derivation R K K
  w526046 : w400530 → Fin g → K
  volume : K
  minor : (Fin g → w400530) → R
  w719261 : ℕ
  w463037 : ℕ
  w804455 : ∀ j f, scale (deriv j f) = deriv j (scale f)
  w186220 : ∀ e j, scale (w526046 e j) = 2 ^ w719261 * w526046 e j
  w179812 : scale volume = 2 ^ w463037 * volume
  w382116 : ∀ k, w126505 (v108557 K (den k)) w400530 g coord
  w880853 : ∀ k j f, (w382116 k).deriv j f = deriv j f
  w692627 : ∀ k, (w382116 k).w526046 = w526046
  w488174 : ∀ k, (w382116 k).volume = volume
  w532347 : ∀ k E, (w382116 k).minor E = algebraMap R _ (minor E)
  smooth : ∀ k c, Algebra.Smooth (v108557 K (den k)) (w667821 (v108557 K (den k)) coord c)
  faithful : ∀ k c, (w382116 k).v577474 c
  w582376 : ∀ k, w371276 (v108557 K (den k)) coord
  order : ℕ
  w018069 : ∀ k (B' : Type) [CommRing B'] [Algebra (v108557 K (den k)) B'] (q m : ℕ), order ≤ m →
    v100749.w712523
      (v100749.w266051 (RingHom.ker (aeval (R := v108557 K (den k)) coord)) (Unit →₀ B'))
      (v100749.w058857 (RingHom.ker (aeval (R := v108557 K (den k)) coord)) (Unit →₀ B')) q m
  rank : ℕ
  projective : ∀ k, Module.Projective (v108557 K (den k)) (w189907 (v108557 K (den k)) coord order)
  finrank_eq : ∀ k, Module.finrank (v108557 K (den k)) (w189907 (v108557 K (den k)) coord order) = rank + 1
  w011551 : w042895 → (Fin (order + 2) → w069212) → R
  w341637 : ℕ
  w120579 : ∀ l γ,
    scale (algebraMap R K (w011551 l γ)) = 2 ^ w341637 * algebraMap R K (w011551 l γ)
  form : ∀ k, w042895 → w189907 (v108557 K (den k)) coord (order + 2) →ₗ[v108557 K (den k)] v108557 K (den k)
  w581860 : ∀ k l γ, form k l ⟨w383236 coord γ, w378628 _ _ _⟩ = algebraMap R _ (w011551 l γ)
  w232816 : ∀ k, ∃ s : w042895 → w189907 (v108557 K (den k)) coord (order + 2), ∀ t, t = ∑ l, form k l t • s l
  w757149 : ℕ
  independent : ∀ k (A : Type) [Field A] (x : v108557 K (den k) →+* A), (w757149 : A) ≠ 0 → ∃ β : Fin rank → Fin order → w069212,
    LinearIndependent A fun b (l : (Fin g → w400530) × Fin g × w042895) => x (form k l.2.2
      ⟨_, (w382116 k).w772129 w867504 l.1 l.2.1 origin
        (w378628 _ coord (β b))⟩)
  exists_point : ∀ k (A : Type) [Field A] (x : v108557 K (den k) →+* A),
    ∃ e : w667821 (v108557 K (den k)) coord origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  frame : Frame → Member → R
  jacobian : Frame → R
  w552726 : ℕ
  w674581 : ∀ f i, scale (algebraMap R K (frame f i)) = 2 * algebraMap R K (frame f i)
  w599597 : ∀ f, scale (algebraMap R K (jacobian f)) = 2 ^ w552726 * algebraMap R K (jacobian f)
  w778950 : ∀ k, Algebra.FormallySmooth ℤ (v108557 K (den k))
  w802952 : ∀ k f, v160468.w114334 ℤ (fun i => algebraMap R (v108557 K (den k)) (frame f i))
    (algebraMap R (v108557 K (den k)) (jacobian f))

attribute [instance] w558219.w923835 w558219.w053233 w558219.w560587
  w558219.w267061 w558219.w673313 w558219.w434064 w558219.w276538
  w558219.w556132

namespace w558219

variable {g : ℕ} (F : w558219 R K g)

structure v760493 (k : Type) [Field k] where
  Red : Type
  [w729769 : CommRing Red]
  [w045931 : IsDomain Red]
  [w468759 : Algebra k Red]
  red : R →+* Red
  grade : ℕ → Submodule k Red
  [w582376 : GradedAlgebra grade]
  w195292 : Algebra.adjoin k (Set.range red) = ⊤
  w851562 : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r → red r ∈ grade d
  w396136 : (F.w757149 : k) ≠ 0
  w738438 : ∀ i, red (F.den i) ≠ 0
  w384605 : ∀ f, red (F.jacobian f) ≠ 0
  w044104 : ∀ u v : Red, v ≠ 0 → (∀ i, ∃ n : ℕ, v ∣ red (F.den i) ^ n * u) → v ∣ u
  regular : ∀ (i : F.Open) (L : Type) [Field L] [Algebra Red L] [IsFractionRing Red L]
    [Algebra (v108557 K (F.den i)) L],
    (∀ r, algebraMap (v108557 K (F.den i)) L (algebraMap R _ r) = algebraMap Red L (red r)) → ∀ a c,
      (1 : L) ⊗ₜ[v108557 K (F.den i)] (⟨_, w834210 F.coord a c⟩ : w667821 (v108557 K (F.den i)) F.coord c) ∈
        nonZeroDivisors (L ⊗[v108557 K (F.den i)] w667821 (v108557 K (F.den i)) F.coord c)

attribute [instance] v760493.w729769 v760493.w045931 v760493.w468759 v760493.w582376

def w355885 {k : Type} [Field k] (ρ : F.v760493 k) : v160468.w192698 k where
  Base := R
  Red := ρ.Red
  w289150 := F.w069212
  Func := Fin F.order → F.w069212
  w042895 := (Fin g → F.w400530) × Fin g × F.w042895
  Frame := F.Frame
  Coord := F.Member
  dim := g
  order := F.order
  w987364 := F.order + 2
  rank := F.rank
  red := ρ.red
  grade := ρ.grade
  frame := F.frame
  jacobian := F.jacobian
  w552726 := F.w552726
  w382180 f := ρ.w851562 _ _ (F.w599597 f)
  w044060 := 0
  w341637 := F.w341637 + F.w463037 + (g - 1 : ℤ) * F.w719261
  w463037 := -F.w463037

end w558219

def w011440 : Prop :=
  ∀ (R K : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ), 0 < g →
    ∀ (F : w558219 R K g) (k : Type) [Field k] (ρ : F.v760493 k), Nonempty F.Open →
      ∃ 𝒜 : v160468.v420879 (F.w355885 ρ),
        (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i E,
          IsUnit (x (ρ.red (F.den i * F.minor E))) → ρ.red (F.minor E) ≠ 0 → 𝒜.v665085 x) ∧
        ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.v703907 x

end w439130.w611278
