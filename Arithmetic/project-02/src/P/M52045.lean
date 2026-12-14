import P.M02877
import P.M48038

noncomputable section

open Set
open scoped LaurentSeries

namespace w439130.w705092.w494574
open Cone w541206 w541206.w676963

def w133309 : Prop := ∀ (G : w987144) (g n N : ℕ) (e : ℤ) (R : Type) [CommRing R] [Algebra ℚ R]
  [Algebra.FiniteType ℚ R] (M : v296206 R g n) (ρ : ℂ → R →+* ℂ) ρ' (D : v296206 G.O g n) Φ, 0 < g → 0 < N → M.v225906 →
  G.w788159 ρ N ρ' → D.v225906 → D.v645707 → (M.map ρ').v463352 (D.map G.O.subtype) (G.s ^ e) Φ →
    ∃ M', w887255 (fun s => M.map (ρ s)) N e M' ∧ M' 0 = D.map G.ev

def w095411 : Prop := ∀ (g n : ℕ) (R R' ι : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (M : v296206 R g n),
  0 < g → IsUnit (small g : R) → M.v225906 → (M.map ρ).v225906 ∧ (∀ S b D, M.w869807 S b D → (M.map ρ).w869807 S (ρ ∘ b) (D.map ρ)) ∧
    ∀ M' : ι → v296206 R g n, M.w220208 M' → (M.map ρ).w220208 fun a => (M' a).map ρ

def w602695 (P : ∀ {g n r : ℕ} {K : Type} [Field K] (Q : System), (Fin Q.N → v185394 n) → v296206 K g n →
    (Fin r → v296206 K g n) → Prop) : Prop := ∀ g n S₀ Q co cell, 0 < g → w012522 g n S₀ Q co cell → ∀ (K : Type)
  [Field K] [CharZero K] (r : ℕ) (M : v296206 K g n) (M' : Fin r → v296206 K g n), M.w232148 S₀ →
    Q.w884527 (M.v493246 ∘ co) → M.w220208 M' → P Q co M M'

def w814233 : Prop := w602695 fun {g n r _} _ Q co M M' => Q.v149832 (M.v493246 ∘ co) ∧ 0 < r ∧
  Prod.snd '' Q.w382262 (M.v493246 ∘ co) = range (fun a => (M' a).v493246 ∘ co) ∧ ∀ a, ∃ p ∈ w767092 g n, (M' a).v493246 p ≠ 0

def w453190 : Prop := w602695 fun {g n _ K} _ Q co M M' => ∀ (O : ValuationSubring K) (s : Kˣ), O.valuation s < 1 →
  (∀ a p, (M' a).v493246 p ≠ 0 → ∃ l : ℤ, O.valuation ((M' a).v493246 p) = O.valuation (s ^ l : Kˣ) ^ small g) → ∃ e : ℤ,
    (∀ j : ℤ, Q.w098372 (M.v493246 ∘ co) O (s ^ j : Kˣ) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ w767092 g n, ((s ^ e : Kˣ) : K) ^ p.v668546 * (M' a).v493246 p ∈ O) ∧
    ∀ a, ∃ p ∈ w767092 g n, 1 ≤ O.valuation (((s ^ e : Kˣ) : K) ^ p.v668546 * (M' a).v493246 p)

def w306293 : Prop := w602695 fun {g n _ K} _ Q co M M' => ∀ (O : ValuationSubring K) (ev : O →+* ℂ) (μ : Kˣ),
  w399005 O ev → (∃ a, ∀ p ∈ w767092 g n, (μ : K) ^ p.v668546 * (M' a).v493246 p ∈ O) →
  (∀ a, ∃ p ∈ w767092 g n, 1 ≤ O.valuation ((μ : K) ^ p.v668546 * (M' a).v493246 p)) → ∃ (D : v296206 O g n) (Φ : _),
    D.v225906 ∧ D.v645707 ∧ M.v463352 (D.map O.subtype) μ Φ ∧ ¬(D.map ev).w839332 ∧
    (μ = 1 → (D.map ev).w355524 → Q.w767388 (M.v493246 ∘ co) O)

def w383322 : Prop := w602695 fun {g n _ K} _ Q co M _ => ∀ (O : ValuationSubring K) (ev : O →+* ℂ), w399005 O ev →
  Q.w767388 (M.v493246 ∘ co) O → ∃ (D : v296206 O g n) (Φ : _), D.v225906 ∧ D.v645707 ∧ M.v463352 (D.map O.subtype) 1 Φ ∧
    (D.map ev).w355524

end w439130.w705092.w494574
