import Mathlib
import P.M33870
import P.M62015
import P.M58045
import P.M71685
import P.M01585
import P.M95318
import P.M17456

namespace v648205
namespace w636409

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem w776869 (ψ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) : ‖((ψ σ : ℂˣ) : ℂ)‖ = 1 :=
  w554516 ψ σ

theorem w791973 (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) : (w450570 hr σ n).im = 0 :=
  w371057 hr hab σ n

theorem w768095 (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * w294454 σ n ≤ (w450570 hr σ n).re :=
  w713972 hr hab σ n

theorem w831602 (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, ((w450570 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * w294454 σ n) ≤
      2 * w025156 L * Real.log x :=
  w530501 hr hab σ x hx

theorem w807982 (σ : Gal(L/K)) (n : ℕ) : 0 ≤ w294454 σ n :=
  w906340 σ n

theorem w544094 (σ : Gal(L/K)) {p : ℕ} (hp : p.Prime) :
    w294454 σ p = (w199976 σ p : ℝ) * Real.log p :=
  w406397 σ hp

theorem w449189 (σ : Gal(L/K)) (n : ℕ) :
    (w199976 σ n : ℝ) * Real.log n ≤ w294454 σ n :=
  w181212 σ n

theorem w556493 (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * w294454 σ n ≤
      Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n :=
  w707542 σ n

theorem w555996 (σ : Gal(L/K)) (x : ℝ) :
    (w092037 (w698405 σ) x : ℝ) = ∑ n ∈ Finset.Iic ⌊x⌋₊, (w199976 σ n : ℝ) :=
  w211127 σ x

end

end w636409
end v648205
