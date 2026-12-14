import P.M46779
import P.M57796
import P.M01729
import P.M47078

namespace w595962

open w807688 NumberField CategoryTheory AlgebraicGeometry MvPolynomial w242173.K w123946 Matrix TensorProduct

def w159142 {K : w870640} [NumberField K] (A : w589644 K) (w : w793557 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (w461946 w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (w756521 (w461946 w).subtype)).mapGrp.obj G)

def w916453 (S : ℕ → Prop) : Prop := ∀ (K : w870640) [NumberField K] (A : w589644 K) (w : w793557 K) (E : v200799 w),
  S E.p → w966096 A w → w159142 A w

def v129616 {F ι : Type} [Field F] (R : Subring F) (x : ι → F) (ν : F) : Prop :=
  ν ≠ 0 ∧ (∀ i, x i / ν ∈ R) ∧ ∃ j, x j ≠ 0 ∧ ν / x j ∈ R

structure w766761 {K : w870640} {A : w589644 K} {ι F : Type} [Field F] (c : w874488 A.X ι) (O : Subring K) (π : O)
    (i : K →+* F) (R : Subring F) : Prop where
  sub : ∀ (P Q : w300491 A i) x y, c.w375031 P.v207258 x → c.w375031 Q.v207258 y → v129616 R x 1 →
    v129616 R y 1 → ∃ z, c.w375031 (P - Q).v207258 z ∧ v129616 R z 1
  reduced : ∀ (Φ Ψ : MvPolynomial ι O) n m, Φ.IsHomogeneous n → Ψ.IsHomogeneous (n * m) →
    (∀ (P : w207321 A) y, c.w375031 P.v207258 y → aeval y (map O.subtype (Φ ^ m - C π * Ψ)) = 0) →
    ∀ (P : w300491 A i) x, c.w375031 P.v207258 x → v129616 R x 1 → eval₂ (i.comp O.subtype) x Φ / i π ∈ R

def w079011 {K : w870640} {A : w589644 K} {ι : Type} (c : w874488 A.X ι) (O : Subring K) (π : O) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [Countable F] [IsDomain (F ⊗[K] w340002)] (R : Subring F) [IsLocalRing R],
    R.comap (algebraMap K F) = O → w766761 c O π (algebraMap K F) R

def w534156 : Prop := ∀ (K : w870640) [NumberField K] (A : w589644 K) (w : w793557 K) (ι : Type) [Fintype ι]
  (c : w874488 A.X ι) π, Irreducible π → w079011 c (w461946 w).toSubring π → w159142 A w

def w520252 : Prop := ∀ (K : w870640) [NumberField K] (A : w589644 K) (w : w793557 K) (E : v200799 w) (e : w340002 →+* ℂ)
  (ι : Type) (c : w874488 A.X ι) π, (∀ (R : Subring ℂ) [IsLocalRing R], R.comap e = (v942309 E.e).toSubring →
    w766761 c (w461946 w).toSubring π (e.comp (algebraMap K w340002)) R) → w079011 c (w461946 w).toSubring π

def w076655 : Prop := ∀ (K : w870640) [NumberField K] (A B : w589644 K) (w : w793557 K), w926949 A B →
  w159142 B w → w159142 A w

section
variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

def w106627 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (T : V (Fin g) →ₗ[ℝ] V (Fin h)) :
    Prop := (∃ M : Matrix _ _ ℂ, ∀ a, w443008 W (T a) = M *ᵥ w443008 Ω a) ∧ ∀ a, ∃ b, T (v382633 a) = v382633 b

structure w544855.w365375 (X : w544855 g k Γ) (W : Matrix (Fin h) (Fin h) ℂ)
    (N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)) (Q : V (Fin h) →ₗ[ℝ] V (Fin g)) (q n : ℕ) : Prop where
  w499241 : w421579 W
  w129731 : w106627 X.Ω W N ∧ w106627 X.Ω W Q' ∧ w106627 W X.Ω Q
  retract : ∀ a, Q (N a) = a
  w995028 : ∀ l ∈ X.lattice, ∃ m, N (v382633 l) = w502884 m
  w069986 : ∀ m, ∃ l ∈ X.lattice, Q (w502884 m) = v382633 l
  ne_zero : q ≠ 0
  pullback : ∀ a b, sym (N a) (N b) = q * sym a b
  adjoint : ∀ a b, sym (Q' a) b = q * sym a (Q b)
  square : ∀ a, Q (Q' a) = n • a

def v377743 (r : ℕ) (W : Matrix (Fin h) (Fin h) ℂ) (κ : ℂ) (R : Subring ℂ) : Prop :=
  (r : ℂ)⁻¹ ∈ R ∧ (∀ t : ℚ, ex t ∈ R) ∧ ∀ a : w811617 (Fin h),
    v129616 R (fun b : w529675 (Fin h) r => κ * w385834 W (v382633 (a + w837989 b))) 1

def w544855.w737083 (X : w544855 g k Γ) (r : ℕ) (R : Subring ℂ) (F : V (Fin g) → ℂ) : Prop :=
  ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (v382633 a) ∈ R

structure w544855.w600341 (X : w544855 g k Γ) (r d : ℕ) (R : Subring ℂ) {ι : Type} [Fintype ι]
    (ψ : ι → V (Fin g) → ℂ) : Prop where
  form : ∀ i, w463289 X.Ω X.lattice d (ψ i)
  integral : ∀ i, X.w737083 r R (ψ i)
  w223354 : ∀ F, w463289 X.Ω X.lattice d F → ∃ c : ι → ℂ, F = ∑ i, c i • ψ i ∧ (X.w737083 r R F → ∀ i, c i ∈ R)

def w544855.v761457 (X : w544855 g k Γ) (r : ℕ) (e : w340002 →+* ℂ) {p : ℕ} [Fact p.Prime]
    (ι : w340002 →+* PadicAlgCl p) : Prop := ∀ (σ : Γ) (s : RingAut w340002), (∀ z, σ.1 (e z) = e (s z)) → w963085 ι 1 s →
      ∀ (j : ℕ) y, r ^ j • y = 0 → X.action σ y = y

def w544855.v218822 (X : w544855 g k Γ) (e : w340002 →+* ℂ) : Prop := ∀ n : ℕ, n ≠ 0 → ∃ S : Finset w340002, ∀ σ : Γ,
  (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

end

def w422840 (r : ℕ) : Prop := ∀ g h k Γ (X : w544855 g k Γ) (W : Matrix (Fin h) (Fin h) ℂ) N Q' Q q n κ
  (R₀ R : Subring ℂ) [IsLocalRing R] (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ), X.w365375 W N Q' Q q n →
  v377743 r W κ R₀ → R₀ ≤ R → X.w600341 r ((16 * r ^ 2 * q) ^ 2) R₀ ψ → ∀ a μ, v129616 R (ψ · a) μ →
    (∀ b ν, v129616 R (ψ · b) ν → ∃ ξ, v129616 R (ψ · (a - b)) ξ) ∧ ∀ d F,
      w463289 X.Ω X.lattice (d * (16 * r ^ 2 * q) ^ 2) F → X.w737083 r R₀ F → F a / μ ^ d ∈ R

def w163548 (r : ℕ) : Prop := ∀ (K : w870640) [NumberField K] (e : w340002 →+* ℂ) g k
  (X : w544855 g k (v050344 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p), ¬ p ∣ r →
  X.v761457 r e ι → X.v218822 e →
  ∃ (W : Matrix (Fin (8 * g)) _ ℂ) (N Q' Q q n κ : _), X.w365375 W N Q' Q q n ∧
    v377743 r W κ ((v942309 ι).toSubring.map e)

def w705380 : Prop := ∀ (K : w870640) [NumberField K] (e : w340002 →+* ℂ) g k (X : w544855 g k (v050344 (e '' K)))
  (w : w793557 K) (E : v200799 w) (r s : ℕ) (π : (w461946 w).toSubring), 2 ≤ r → s ≠ 0 → Even s → Irreducible π →
  X.v761457 r e E.e → X.v218822 e →
  (∃ κ ≠ 0, ∀ a, κ * w385834 X.Ω (v382633 a) ∈ (v942309 E.e).toSubring.map e) →
  (∃ (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ), X.w600341 r (s ^ 2) ((v942309 E.e).toSubring.map e) ψ ∧
    ∀ σ i, w276763 σ.1 (X.action σ) (ψ i) (ψ i)) ∧ ∀ d F, Even d → w463289 X.Ω X.lattice d F →
      (∀ σ, w276763 σ.1 (X.action σ) F F) → ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → ∀ z, F (v382633 a) = e z →
        ‖E.e z‖ < 1 → F (v382633 a) / e (π : K) ∈ (v942309 E.e).toSubring.map e

def w850717 (r : ℕ) : Prop := ∀ (K : w870640) [NumberField K] (e : w340002 →+* ℂ) g k
  (X : w544855 g k (v050344 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p), ¬ p ∣ r →
  X.v761457 r e ι → X.v218822 e → ∃ κ, v377743 r X.Ω κ ((v942309 ι).toSubring.map e)

def w254040 : Prop := ∀ (K : w870640) [NumberField K] (A : w589644 K) (e : w340002 →+* ℂ),
  ∃ (k : ℕ) (X : w544855 (dim A) k (v050344 (e '' K))), X.v218822 e ∧
    (∀ (w : w793557 K) (E : v200799 w) (r : ℕ), r.Prime → r ≠ E.p → w966096 A w → X.v761457 r e E.e) ∧
    ∀ (s m : ℕ) (ψ : Fin m → V (Fin (dim A)) → ℂ), s ≠ 0 → 16 ∣ s → (∀ i, w463289 X.Ω X.lattice (s ^ 2) (ψ i)) →
      (∀ F, w463289 X.Ω X.lattice (s ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ)) →
      (∀ σ i, w276763 σ.1 (X.action σ) (ψ i) (ψ i)) →
      ∃ (B : w589644 K) (c : w874488 B.X (Fin m)) (u : V (Fin (dim A)) →+ w300491 B (e.comp (algebraMap K w340002))),
        w926949 A B ∧ Function.Surjective u ∧ ∀ a, c.w375031 (u a).v207258 (ψ · a)

end w595962
