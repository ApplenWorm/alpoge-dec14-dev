import P.M74981
import P.M14733

noncomputable section

open MvPolynomial Metric w439130.V.w618655
open scoped LaurentSeries

namespace w439130.w705092.w494574
open Cone w541206

section
variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

def v080867 (p : ℕ → R) (y : R⸨X⸩) : R := ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * p l

def w884527 (C : w569116 R g) (p : ℕ → R) : Prop :=
  p 0 = 1 ∧ (∀ j ∈ C.w658876, p j = 0) ∧ ∀ a b, p a * p b = v080867 p (C.f a * C.f b)

structure v296206 (R : Type) [CommRing R] (g n : ℕ) extends w569116 R g where
  val : Fin n → ℕ → R

abbrev v185394 (n : ℕ) : Type := (ℕ × ℤ) ⊕ (Fin n × ℕ)

def v185394.v668546 : v185394 n → ℤ := Sum.elim Prod.snd fun q => q.2

def w740608 (g n : ℕ) : Finset (v185394 n) := (w541206.w740608 g).disjSum (Finset.univ ×ˢ Finset.Icc 1 (4 * g + 1))

def w767092 (g n : ℕ) : Finset (v185394 n) := (w541206.w767092 g).disjSum (Finset.univ ×ˢ Finset.Icc (2 * g) (4 * g + 1))

namespace v296206
variable (M : v296206 R g n)

def v493246 : v185394 n → R := Sum.elim (fun p => M.c p.1 p.2) fun q => M.val q.1 q.2

def v225906 : Prop := M.tow569116.v225906 ∧ ∀ i, w884527 M.tow569116 (M.val i)

def map (ρ : R →+* R') : v296206 R' g n := ⟨M.tow569116.map ρ, fun i => ρ ∘ M.val i⟩

def v463352 (M' : v296206 R g n) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop :=
  M.tow569116.v463352 M'.tow569116 μ Φ ∧ ∀ i j, M.val i j = v080867 (M'.val i) (Φ (M.f j))

def w644832 (μ : Rˣ) (M' : v296206 R g n) : Prop := M'.w658876 = M.w658876 ∧ ∀ p, M'.v493246 p = (μ ^ p.v668546 : Rˣ) * M.v493246 p

def w839332 : Prop := ∃ T : R⸨X⸩, w371391 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ M.ring ∧ ∀ i, v080867 (M.val i) (T ^ j) = 0

def w355524 : Prop := IsIntegrallyClosed M.ring ∧ Function.Injective M.val

def w232148 (S : Finset ℕ) : Prop := M.tow569116.w232148 S ∧ M.v225906

def w869807 (S : Finset ℕ) (b : Fin (2 * g) → R) (M' : v296206 R g n) : Prop := M.tow569116.w869807 S b M'.tow569116 ∧
  M'.v225906 ∧ ∃ Φ, M.v463352 M' 1 Φ ∧ Φ (M.v688623 b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1

def w220208 {ι : Type} (M' : ι → v296206 R g n) : Prop := (∀ a, ∃ b, M.w869807 (M' a).w658876 b (M' a)) ∧
  ∀ (L : Type) [Field L] (ρ : R →+* L) S b (D : v296206 L g n), (M.map ρ).w869807 S b D → ∃ a, D = (M' a).map ρ

def w184541 {ι : Type} (δ : ι → R) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  (∃ l, ρ (δ l) ≠ 0) ↔ (M.map ρ).w355524

def v296260 (M : v296206 ℂ g n) : ℝ := ∑ p ∈ w740608 g n with 0 < p.v668546, ‖M.v493246 p‖ ^ (2 * (small g / p.v668546.toNat))

end v296206
end

def w953830 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : w569116 R g), C.v225906 →
  (∀ χ : C.ring →ₐ[R] R, ∃ p, w884527 C p ∧ ∀ y, χ y = v080867 p y.1) ∧ ∀ p, w884527 C p →
    (∃ χ : C.ring →ₐ[R] R, ∀ y, χ y = v080867 p y.1) ∧ (∀ j, v080867 p (C.f j) = p j) ∧
    (∀ p', w884527 C p' → (∀ j ∈ Set.Icc 1 (4 * g + 1), p' j = p j) → p' = p) ∧
    (∀ S : Subring R, (∀ j w, C.c j w ∈ S) → (∀ j ∈ Set.Icc 1 (4 * g + 1), p j ∈ S) → ∀ j, p j ∈ S) ∧
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), w884527 (C.map ρ) (ρ ∘ p) ∧ ∀ y, v080867 (ρ ∘ p) (y.map ρ) = ρ (v080867 p y)) ∧
    ∀ C' μ Φ, C'.v225906 → C.v463352 C' μ Φ → (∃! p', w884527 C' p' ∧ ∀ j, p j = v080867 p' (Φ (C.f j))) ∧
      ∀ p', w884527 C' p' → (∀ j, p j = v080867 p' (Φ (C.f j))) → ∀ y ∈ C.ring, v080867 p y = v080867 p' (Φ y)

def w234946 : Prop := (∀ (R ι : Type) [CommRing R] (g n : ℕ) (M : v296206 R g n) (C' : ι → w569116 R g), 0 < g →
    IsUnit (small g : R) → M.v225906 → M.tow569116.w220208 C' →
      ∃ p : ι → Fin n → ℕ → R, M.w220208 fun a => ⟨C' a, p a⟩) ∧
  ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (g n : ℕ) (M : v296206 K g n) (M' : ι → v296206 K g n) (μ : Kˣ), 0 < g → IsUnit (small g : O) → M.v225906 →
    M.w220208 M' → (∃ a, ∀ p ∈ w767092 g n, (μ : K) ^ p.v668546 * (M' a).v493246 p ∈ (algebraMap O K).range) →
    (∀ a, ∃ p ∈ w767092 g n, (μ : K) ^ p.v668546 * (M' a).v493246 p ∉ algebraMap O K '' IsLocalRing.maximalIdeal O) →
      ∃ (a : ι) (D : v296206 O g n), D.v225906 ∧ (M' a).w644832 μ (D.map (algebraMap O K)) ∧
        ¬ (D.map (IsLocalRing.residue O)).w839332

variable {g n : ℕ}

def w887255 (M : ℂ → v296206 ℂ g n) (N : ℕ) (e : ℤ) (M' : ℂ → v296206 ℂ g n) : Prop := 0 < N ∧ ∃ r > (0 : ℝ),
  (∀ p, DifferentiableOn ℂ (fun s => (M' s).v493246 p) (ball 0 r)) ∧
  (∀ s ∈ ball (0 : ℂ) r, (M' s).w658876 = (M' 0).w658876 ∧ (M' s).v225906) ∧ ∃ Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩,
    (∀ j l, ContinuousOn (fun s => (Φ s ((M (s ^ N)).f j)).coeff l) (ball 0 r \ {0})) ∧
    ∀ s : ℂˣ, ‖(s : ℂ)‖ < r → (M (s ^ N)).v463352 (M' s) (s ^ e) (Φ s)

def w013670 {X : Type} [TopologicalSpace X] {m : ℕ} (U : w166840 X m) (M : X → v296206 ℂ g n) (ψ θ : X → ℝ) : Prop :=
  ∀ σ, U.w650034 σ → (∃ N e M', w887255 (M ∘ σ) N e M' ∧ ¬ (M' 0).w839332 ∧ w253765 σ ψ (-e / N) ∧
      (e = 0 → (M' 0).w355524 → w253765 σ θ 0)) ∧ (w253765 σ θ 0 → ∃ N M', w887255 (M ∘ σ) N 0 M' ∧ (M' 0).w355524)

def w752969 : Prop := ∀ (g n : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R]
  (M : v296206 R g n), 0 < g → M.v225906 → M.v374654 → Function.Injective M.val → ∃ h ≠ (0 : R), ∀ (m : ℕ) (X : Type)
    [TopologicalSpace X] (U : w166840 X m) (ρ : X → R →+* ℂ) (ψ θ : X → ℝ), (∀ a, Continuous fun x => ρ x a) →
    (∀ x, ρ x h ≠ 0) → U.w712291 → (∀ a, U.w418478 fun x => ρ x a) → w013670 U (fun x => M.map (ρ x)) ψ θ →
      ∃ A : v298554 X, A.v225917 U ψ ∧ A.w768802 U θ

structure w012522 (g n : ℕ) (S₀ : Finset ℕ) (Q : System) (co : Fin Q.N → v185394 n) (cell : Fin Q.r → Finset ℕ) :
    Prop where
  box : Set.range co = w740608 g n ∧ (∀ p, Q.wt p = (co p).v668546) ∧ ∀ p, p ∈ Q.w739387 ↔ co p ∈ w767092 g n
  w849280 : Q.W = small g ∧ Q.E = small g * (1 + ∑ i ∈ S₀, i)
  cells : cell Q.base = S₀ ∧ Function.Injective cell ∧ Set.range cell = {S | w147810 g S}
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L),
    (∀ i, aeval x (Q.eqn i) = 0) ↔ ∃ M : v296206 L g n, M.w232148 S₀ ∧ M.v493246 ∘ co = x
  w382262 : ∀ (L : Type) [Field L] [CharZero L] (M : v296206 L g n), M.w232148 S₀ → ∀ z,
    z ∈ Q.w382262 (M.v493246 ∘ co) ↔ ∃ b D, M.w869807 (cell z.1) b D ∧ D.v493246 ∘ co = z.2
  w199536 : ∀ (L : Type) [Field L] [CharZero L] (M : v296206 L g n) S b, M.w232148 S₀ → Q.w869807 (M.v493246 ∘ co) S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L,
      (∀ i, ∑ l, v l * aeval (Sum.elim (M.v493246 ∘ co) b) (pderiv (Sum.inr l) (Q.w333840 S i)) = 0) → v = 0
  discr : ∀ (R : Type) [CommRing R] (D : v296206 R g n) S, IsUnit (small g : R) → D.v225906 → D.v645707 → D.w658876 = cell S →
    D.w184541 fun l => aeval (D.v493246 ∘ co) (Q.δ S l)

def v636811 : Prop := ∀ G G', v383889 1 G G' → ∀ (g n : ℕ) (S₀ : Finset ℕ), 0 < g → w147810 g S₀ →
  ∃ Q co cell, w012522 g n S₀ Q co cell ∧ Q.v074912 (G' (g + n))

def w717738 (P : System → Prop) : Prop := ∀ g n S₀ Q co cell, 0 < g → w012522 g n S₀ Q co cell → P Q

def w436393 : Prop := ∀ g n S₀ Q co cell, 0 < g → w012522 g n S₀ Q co cell → ∀ (R : Type) [CommRing R]
  [Algebra ℚ R] [Algebra.FiniteType ℚ R] (M : v296206 R g n) (len m k : ℕ) (w : Fin 5 → Fin len → R) (X : Type)
  [TopologicalSpace X] (U : w166840 X k) (ρ : X → R →+* ℂ), M.w232148 S₀ → 0 < m → w163708 Q (M.v493246 ∘ co) w m →
  U.w169128 → (∀ a, U.w418478 fun x => ρ x a) → w013670 U (fun x => M.map (ρ x))
    ((m : ℝ)⁻¹ • (v668546 ρ (w 0) - v668546 ρ (w 1))) (v668546 ρ (w 2) - v668546 ρ (w 3))

def v755423 : Prop := ∀ (g n k : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X k)
  (M : X → v296206 ℂ g n) (ψ : X → ℝ), 0 < g → U.w712291 → U.w021741 ψ → (∀ p, U.w418478 fun x => (M x).v493246 p) →
  (∀ x ∈ U.Ω, (M x).w232148 S₀ ∧ IsIntegrallyClosed (M x).ring) →
  (∀ σ, U.w650034 σ → ∃ N e M', w887255 (M ∘ σ) N e M' ∧ w253765 σ ψ (-e / N)) →
    (∀ ε > (0 : ℝ), U.w618655 ((small g * (1 + ∑ i ∈ S₀, i) : ℕ) • ψ - (fun x => Real.log (M x).v296260) + ε • U.α)) ∧
    (k = 1 → U.Le ψ 0 → U.Le 0 ψ → ∃ D, ∀ x ∈ U.Ω, M x = D)

def w746099 : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g →
  (∀ S₀, w147810 g S₀ → ∃ Q co cell, w012522 g n S₀ Q co cell ∧ Q.w834680 r ε B) →
    w820005 g n r ε (B + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g))

def w409829 : Prop := w717738 System.v602443 → w209592 → w436393 → w752969 → v755423 →
  w717738 System.w834283

def w520644 : Prop := ∀ G, w767388 G → w992774 G → ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  w820005 g n s (1 / (s + 1)) (w126701 (w126701 G) s)

def w692568 : Prop := v636811 → w717738 System.v602443 → w717738 System.w738162 → w746099 → w520644

def w464628 : Prop := ∀ (g r : ℕ) (ε B : ℝ), w820005 g 0 r ε B → w803467 g r ε B

theorem w524547 (w960936 : v636811) (w727006 : w717738 System.v602443) (w030617 : w209592) (w910270 : w436393)
    (w719260 : w752969) (w117784 : v755423) (weights : w409829) (w382262 : w827992)
    (w396544 : w746099) (last : w692568) : w520644 :=
  last w960936 w727006 (fun g n S Q co cell hg h => w382262 Q (w727006 g n S Q co cell hg h)
    (weights w727006 w030617 w910270 w719260 w117784 g n S Q co cell hg h)) w396544

end w439130.w705092.w494574
