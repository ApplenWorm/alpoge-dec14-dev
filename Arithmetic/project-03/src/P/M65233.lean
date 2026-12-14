import P.M12102

namespace w595962

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

def w731685 (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure v431334 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  w650114 : IsUnit E.det

noncomputable def v553761 (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def w715752 (j : Matrix κ κ ℝ) (N : ℕ) : Prop := ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, v431334 j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ w731685 j, Uᵀ * F a * U = F b

def w687449 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop := ∀ T ∈ w731685 j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ w731685 j ∧ v553761 E S ≤ t}

def w350330 (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop := ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def v593376 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E N,
  Fintype.card κ ≤ N → v431334 j E → w715752 (blockDiagonal fun _ : Fin 4 => j) N → w687449 j E (H N)

def v409455 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → v431334 j E → w687449 j E t → ∀ e ∈ w731685 j, e * e = e →
    w350330 j e (H t).factorial

abbrev w382696 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ := fromCols Ω 1

def w836993 (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i => (x i : ℂ)

def w705118 (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop := ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, w242173.K.w421579 Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ v610481 Ω) ∧ ∀ z ∈ v610481 Ω, k • N *ᵥ z ∈ Λ

open w807688 NumberField in
def w668437 (n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : w870640) [NumberField K] (A : w589644 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ w300491 A σ),
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n → (∀ (w : w793557 K) (E : v200799 w), n < E.p → w966096 A w) →
    w236420 (U := U) t u → P u.ker

def w957564 {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop := w242173.K.w421579 Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ v610481 Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ v610481 Ω

def w701240 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, w668437 n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, w957564 Λ Ω ∧
    ∀ j, w836993 (w382696 Ω) j → w715752 (blockDiagonal fun _ : Fin 4 => j) (H n)

def w810812 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, w668437 n (w705118 · (H n).factorial)

def w386301 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ w668437 n fun {g} Λ => ∃ Λ' ∈ S g, w489685 Λ Λ'

end w595962
