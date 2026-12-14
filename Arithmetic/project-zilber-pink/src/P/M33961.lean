module

public import P.M41338
public import P.M01480
public import P.M64412

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492 Matrix
variable {K : Type} [Field K] {M : w322504.{0} K}

structure w968921 (M : w322504.{0} K) extends w067741 M where
  U : ℕ → M.tov747052.w775052
  V : ℕ → M.tov747052.w775052
  u : K → M.tov747052.w775052
  v : K → M.tov747052.w775052
  U_zero : U 0 = 1
  w912828 : V 0 = 1
  w575865 : ∀ i (l : ℕ), π i * U l = U l * π (i + l)
  w405853 : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  w357999 : ∀ α i (l : ℕ), π i * u α * π (i + l) = α ^ l • (U l * π (i + l))
  w764601 : ∀ α i j, j < i → π i * u α * π j = 0
  w728165 : ∀ β i (l : ℕ), π (i + l) * v β * π i = β ^ l • (V l * π i)
  w317336 : ∀ β i j, i < j → π i * v β * π j = 0
  w405770 : ∀ α β, u (α + β) = u α * u β
  w315343 : ∀ α β, v (α + β) = v α * v β
  join : ∀ i, (tow067741.v494659 i).v945542 (u 1) = (tow067741.v269580 (-i)).v945542 (v 1)

def w968921.v240138 (S : w968921 M) (T : M.Sub Unit) : Prop :=
  (∀ i, Stab (S.π i) T) ∧ ∀ l, Stab (S.U l) T ∧ Stab (S.V l) T

structure w366606 (M : w322504.{0} K) extends w968921 M where
  ρ : SpecialLinearGroup (Fin 2) K →* M.tov747052.w775052ˣ
  w800359 : ∀ α, (ρ (w059592 α)).1 = u α
  w565457 : ∀ β, (ρ (w427728 β)).1 = v β
  w177433 : ∀ t : Kˣ, (ρ (w812066 t)).1 = tow067741.v688623 fun i => (t : K) ^ (-2 * i - 1)

def w543479 (s : OnePoint K) : SpecialLinearGroup (Fin 2) K :=
  s.elim ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩ w059592

def w366606.w132972 (S : w366606 M) (s : OnePoint K) : M.F := w610807 (S.ρ (w543479 s)) S.tow067741.v204373

def w615494 (K : Type) [Field K] (a b : ℤ) (n : ℕ) : ℤ → K :=
  fun i => ((Ring.choose (a * i + b) n : ℤ) : K)
end w357961.w080701
