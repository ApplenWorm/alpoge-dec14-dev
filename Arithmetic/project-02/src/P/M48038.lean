import P.M14733
import P.M46378

noncomputable section

open Set Filter Topology Metric IsLocalRing
open scoped LaurentSeries

namespace w439130.w705092.w541206.w676963
open Cone

structure w987144 : Type 1 where
  K : Type
  [field : Field K]
  [char : CharZero K]
  ι : K →+* Germ (𝓝[≠] (0 : ℂ)) ℂ
  range : ∀ f : ℂ → ℂ, (∃ a, ι a = f) ↔ MeromorphicAt f 0
  O : ValuationSubring K
  mem : ∀ a, a ∈ O ↔ ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ι a = f
  s : Kˣ
  coord : ι s = (id : ℂ → ℂ)
  ev : O →+* ℂ
  value : ∀ (a : O) (f : ℂ → ℂ), AnalyticAt ℂ f 0 → ι a = f → ev a = f 0

attribute [instance] w987144.field w987144.char

def w987144.w788159 (G : w987144) {R : Type} [CommRing R] (ρ : ℂ → R →+* ℂ) (N : ℕ) (ρ' : R →+* G.K) : Prop :=
  ∀ a, G.ι (ρ' a) = (fun s => ρ (s ^ N) a : ℂ → ℂ)

def w987144.w073616 (G : w987144) (N : ℕ) (τ : G.K → G.K) : Prop :=
  ∀ a (f : ℂ → ℂ), G.ι a = f → G.ι (τ a) = (fun s => f (s ^ N) : ℂ → ℂ)

def w537804 {K ι : Type} [Field K] (O : ValuationSubring K) (s : Kˣ) (a : ι → K) (n : ℤ) : Prop :=
  (∀ l, O.valuation (a l) ≤ O.valuation (s ^ n : Kˣ)) ∧ ∃ l, O.valuation (a l) = O.valuation (s ^ n : Kˣ)

def w399005 {K : Type} [Field K] (O : ValuationSubring K) (ev : O →+* ℂ) : Prop :=
  IsDiscreteValuationRing O ∧ (∀ c : ℚ, (c : K) ∈ O) ∧ Function.Surjective ev ∧ RingHom.ker ev = maximalIdeal O

def w927501 : Prop := Nonempty w987144

def w922884 : Prop := ∀ G : w987144, w399005 G.O G.ev ∧ G.O.valuation G.s < 1 ∧
  (∀ a ≠ (0 : G.K), ∃ n : ℤ, G.O.valuation a = G.O.valuation (G.s ^ n : G.Kˣ)) ∧
  (∀ N > 0, ∃ τ : G.K →+* G.K, G.w073616 N τ ∧ ∀ a, G.O.valuation (τ a) = G.O.valuation a ^ N) ∧
  ∀ (R : Type) [CommRing R] (ρ : ℂ → R →+* ℂ), (∀ a, MeromorphicAt (fun s => ρ s a) 0) → ∃ ρ', G.w788159 ρ 1 ρ'

def w219906 : Prop := ∀ (G : w987144) (R X : Type) [CommRing R] (ρ : X → R →+* ℂ) (σ : ℂ → X) (N len : ℕ) ρ'
  (w : Fin len → R), 0 < N → G.w788159 (ρ ∘ σ) N ρ' → (∃ l, ρ' (w l) ≠ 0) →
    ∃ n, w537804 G.O G.s (ρ' ∘ w) n ∧ w253765 σ (v668546 ρ w) (n / N)

def w986905 : Prop := ∀ (G : w987144) (L : Type) [Field L] [Algebra G.K L], FiniteDimensional G.K L →
  ∃ N > 0, ∃ τ : L →+* G.K, G.w073616 N (τ ∘ algebraMap G.K L)

def w982958 : Prop := ∀ (G : w987144) (S : Subalgebra ℚ G.K), S.FG → ∃ r > (0 : ℝ), ∃ e : ℂ → S →+* ℂ, ∀ a,
  DifferentiableOn ℂ (fun s => e s a) (ball 0 r \ {0}) ∧ G.ι a = (fun s => e s a : ℂ → ℂ) ∧
    ∀ h : a.1 ∈ G.O, DifferentiableOn ℂ (Function.update (fun s => e s a) 0 (G.ev ⟨a, h⟩)) (ball 0 r)

def w564420 : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C D : w569116 K g) (μ : Kˣ) Φ, 0 < g → C.v463352 D μ Φ →
  D.f (2 * g) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∃ T : Finset K, ∀ (S : Type) [CommRing S] (ρ : S →+* K)
    (C₀ D₀ : w569116 S g) (μ₀ : Sˣ), Function.Injective ρ → ↑T ⊆ range ρ → IsUnit (small g : S) → C₀.v225906 → D₀.v225906 →
      C₀.map ρ = C → D₀.map ρ = D → ρ μ₀ = μ → ∃ Φ₀, C₀.v463352 D₀ μ₀ Φ₀

def w264127 : Prop := ∀ (G : w987144) (g N : ℕ) (e : ℤ) (R : Type) [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
  (C : w569116 R g) (ρ : ℂ → R →+* ℂ) ρ' (D : w569116 G.O g) Φ, 0 < g → 0 < N → C.v225906 → G.w788159 ρ N ρ' → D.v225906 → D.v645707 →
  (C.map ρ').v463352 (D.map G.O.subtype) (G.s ^ e) Φ → ∃ C', w887255 (fun s => C.map (ρ s)) N e C' ∧ C' 0 = D.map G.ev

def w368749 : Prop := ∀ g > 0, (∀ (R R' ι : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (C : w569116 R g)
    (C' : ι → w569116 R g), IsUnit (small g : R) → C.v225906 → C.w220208 C' → (C.map ρ).w220208 fun a => (C' a).map ρ) ∧
  ∀ (G : w987144) (C : w569116 G.K g), C.v225906 → ∃ N > 0, ∃ (τ : G.K →+* G.K) (r : ℕ) (C' : Fin r → w569116 G.K g),
    G.w073616 N τ ∧ (C.map τ).w220208 C'

def w278783 (P : ∀ {g r : ℕ} {K : Type} [Field K] (Q : System), (Fin Q.N → ℕ × ℤ) → w569116 K g → (Fin r → w569116 K g) →
    Prop) : Prop := ∀ g S₀ Q co cell, 0 < g → w012522 g S₀ Q co cell → ∀ (K : Type) [Field K] [CharZero K] (r : ℕ)
  (C : w569116 K g) (C' : Fin r → w569116 K g), C.w232148 S₀ → Q.w884527 (C.v812463 co) → C.w220208 C' → P Q co C C'

def w738162 : Prop := w278783 fun {g r _} _ Q co C C' => Q.v149832 (C.v812463 co) ∧ 0 < r ∧
  Prod.snd '' Q.w382262 (C.v812463 co) = range (fun a => (C' a).v812463 co) ∧ ∀ a, ∃ p ∈ w767092 g, (C' a).c p.1 p.2 ≠ 0

def v074912 : Prop := w278783 fun {g _ K} _ Q co C C' => ∀ (O : ValuationSubring K) (s : Kˣ), O.valuation s < 1 →
  (∀ a j w, (C' a).c j w ≠ 0 → ∃ n : ℤ, O.valuation ((C' a).c j w) = O.valuation (s ^ n : Kˣ) ^ small g) → ∃ e : ℤ,
    (∀ j : ℤ, Q.w098372 (C.v812463 co) O (s ^ j : Kˣ) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ w767092 g, ((s ^ e : Kˣ) : K) ^ p.2 * (C' a).c p.1 p.2 ∈ O) ∧
    ∀ a, ∃ p ∈ w767092 g, 1 ≤ O.valuation (((s ^ e : Kˣ) : K) ^ p.2 * (C' a).c p.1 p.2)

def w975547 : Prop := w278783 fun {g _ K} _ Q co C C' => ∀ (O : ValuationSubring K) (ev : O →+* ℂ) (μ : Kˣ),
  w399005 O ev → (∃ a, ∀ p ∈ w767092 g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∈ O) →
  (∀ a, ∃ p ∈ w767092 g, 1 ≤ O.valuation ((μ : K) ^ p.2 * (C' a).c p.1 p.2)) → ∃ (D : w569116 O g) (Φ : _), D.v225906 ∧
    D.v645707 ∧ C.v463352 (D.map O.subtype) μ Φ ∧ ¬(D.map ev).w839332 ∧
    (μ = 1 → IsIntegrallyClosed (D.map ev).ring → Q.w767388 (C.v812463 co) O)

def w917515 : Prop := w278783 fun {g _ K} _ Q co C _ => ∀ (O : ValuationSubring K) (ev : O →+* ℂ), w399005 O ev →
  Q.w767388 (C.v812463 co) O → ∃ (D : w569116 O g) (Φ : _), D.v225906 ∧ D.v645707 ∧ C.v463352 (D.map O.subtype) 1 Φ ∧
    IsIntegrallyClosed (D.map ev).ring

end w439130.w705092.w541206.w676963
