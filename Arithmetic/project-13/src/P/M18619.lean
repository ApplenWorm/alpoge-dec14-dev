import P.M24180
import P.M47110

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

def w635889 (A : v166225) : Prop := w526667 A.B ∧ w879090 A.dg

def w653858 (A : v166225) (q : Nat.Primes) (n : A.X q) {ι : Type} [Fintype ι]
    (S : A.M.Sub ι) : ℝ :=
  A.dg.deg S + Real.log q * A.B.w689796 q S n

def w673537 (F : Type) [Field F] [NumberField F] (m r : ℕ) : ℝ :=
  r * w155948 F + 2 * (w894435 m + m * (1 + Real.log (Module.finrank ℚ F)))

def w692859 {R : Type} [CommRing R] (ℓ : ℕ) (a b : R) : Prop :=
  ∃ (x y : R) (m : ℕ), ¬ ℓ ∣ m ∧ x * a + y * b = m

def w733907 {R : Type} [CommRing R] (ℓ : ℕ) (a u : R) : Prop := ∃ m : ℕ, ¬ ℓ ∣ m ∧ a ∣ m * u

def w218066 : Prop := ∀ (R : Type) [CommRing R] (s Q : R), IsCoprime s Q →
  ∃ t t' : ∀ e : ℕ, Matrix (Fin e) (Fin e) R, ∀ e, t' e * t e = 1 ∧ w904492.w781849 (s, Q) e =
      w904492.w781849 ((0 : R), (1 : R)) e * t e ∧
    t (e + 1) * w904492.w271316 Q (-s) e = w904492.w271316 (1 : R) 0 e * t e

def w488477 : Prop := ∀ (R : Type) [CommRing R] (s Q : R) (e : ℕ), ∃ r :
    Matrix (Fin e) (Fin (e + 1)) R,
  r * w904492.w271316 Q (-s) e = Q ^ e • (1 : Matrix (Fin e) (Fin e) R) ∧ ∀ i j, r i j = 0 ∨ ∃ a < e,
      r i j = s ^ a * Q ^ (e - 1 - a)

def w567400 : Prop := ∀ (A : v166225) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R : ℕ),
    (A.v132842 q).w907786 n = 0 → A.w152852 y →
  w904492.w327685 y R → A.w781854 q n y = -∑ j ∈ Finset.range (2 * R),
      w653858 A q n (y.step ((R : ℝ) - j))

def w125030 : Prop := ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (q : Nat.Primes) (n : A.X q),
    (A.v132842 q).w907786 n = 0 →
  ∑ v, -A.w781854 q n (E.z v) - 720 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) ≤
      w653858 A q n (E.w915440 (2 * E.w492462))

def w696226 : Prop := ∀ (A : v166225) (q : Nat.Primes) (n : A.X q) (s : A.v129527) (Q e : ℕ)
    (S : A.M.Sub (Fin e)), w635889 A →
  A.B.v776336 q n → 0 < Q → IsCoprime s Q → house (s : A.F) ≤ Q → A.B.tow058570.v968609 S →
  w653858 A q n (S.map (v341367 (w904492.w271316 (Q : A.v129527) (-s) e)) : A.M.Sub (Fin (e + 1))) ≤
    w653858 A q n S - w322504.w553964 S * Real.log Q + w673537 A.F (2 * e + 1) e

def w626245 : Prop := ∀ (A : v166225) (q : Nat.Primes) (n : A.X q) (s : A.v129527) (Q j : ℕ)
    (S : A.M.Sub (Fin (j + 1)))
  (𝔓 : Finset Nat.Primes), w635889 A → A.B.v776336 q n → 0 < Q → IsCoprime s Q →
      house (s : A.F) ≤ Q →
  A.B.tow058570.v968609 S → q ∉ 𝔓 → let t := w904492.w781849 (s, (Q : A.v129527)) (j + 1)
  w653858 A q n S - w653858 A q n (S ⊓ v747052.Sub.v663963 (v341367 t) (⊥ : A.M.Sub Unit)) -
      w653858 A q n (S.map (v341367 t) : A.M.Sub Unit) + ∑ ℓ ∈ 𝔓,
          Real.log ℓ * (A.B.w901952 ℓ t S).toReal ≤
    j * Real.log Q * w322504.w553964 (S.map (v341367 t) : A.M.Sub Unit) + w673537 A.F (j + 2) 1

def w444442 (A : v166225) (ℓ : Nat.Primes) (a : A.v129527) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    (A.v132842 ℓ).T.tov747052.Sub Unit :=
  ((Finset.range r).sup fun i => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.B.w199037 ℓ (Z i))) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.v132842 ℓ).T.o

def w914001 : Prop := ∀ (A : v166225) (ℓ : Nat.Primes) (a : A.v129527) (Z : ℕ → A.M.Sub Unit) (r : ℕ)
    (U : A.M.Sub Unit), a ≠ 0 →
  Monotone Z → ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim *
    ∑ i ∈ Finset.range r, max (w322504.w553964 U - w322504.w553964 (Z i)) 0) ≤
        (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) (w444442 A ℓ a Z r)

def w506853 : Prop := ∀ (A : v166225) (ℓ : Nat.Primes) (k : ℕ) (a : Fin k → A.v129527)
    (Y : Fin k → (A.v132842 ℓ).T.tov747052.Sub Unit)
  (X : (A.v132842 ℓ).T.tov747052.Sub Unit) (U : A.M.Sub Unit), (Pairwise fun v w => w692859 ℓ (a v) (a w)) →
  (∀ v, A.B.op ℓ (Matrix.of fun _ _ : Unit => a v) (A.v132842 ℓ).T.o ≤ Y v ∧ X ≤ Y v) →
  ∑ v, (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) (Y v) ≤ (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) X

def w065974 : Prop := ∀ (A : v166225) {k R H N z} (C : A.w569116 k R H N z) (ℓ : Nat.Primes)
    (s a : A.v129527) (Q e : ℕ) (v : Fin k),
  w733907 ℓ a (s - N v * Q) → A.B.op ℓ (w904492.w781849 (s, (Q : A.v129527)) e) (A.B.w199037 ℓ (C.E.w915440 e)) ≤
    w444442 A ℓ a (fun i => (z v).step ((R : ℝ) - i)) (2 * R)

def w194877 : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (u : Fin k → 𝓞 F) (X : ℝ),
    (∀ v, u v ≠ 0) → 0 ≤ X →
  (Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧
      (D : 𝓞 F) ∈ Ideal.span {u v, u w}) →
  ∃ (𝔓 : Finset Nat.Primes) (a : Nat.Primes → Fin k → 𝓞 F),
      (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (u v)) ∧
    (∀ ℓ v, a ℓ v ≠ 0 ∧ w733907 ℓ (a ℓ v) (u v)) ∧
        (∀ ℓ : Nat.Primes, Pairwise fun v w => w692859 ℓ (a ℓ v) (a ℓ w)) ∧
    ∀ v, let x := ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ
               (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ F)
      w370835 (u v) - k * X ≤ x ∧ x ≤ w370835 (u v)

def w349613 : Prop := ∀ (A : v166225) (y z : A.M.F) (R' R : ℕ), w904492.w327685 y R' →
    w904492.w327685 z R →
  (R' + y.v463997) * (R - z.v463997) - w225675 y.w219048 * w225675 z.w219048 ≤ ∑ j ∈ Finset.range (2 * R'),
      ∑ i ∈ Finset.range (2 * R),
    max (w322504.w553964 (y.step ((R' : ℝ) - j)) - w322504.w553964 (z.step ((R : ℝ) - i))) 0

def w591042 : Prop := ∀ (A : v166225) {k R H N z} (C : A.w569116 k R H N z) (s : A.v129527) (Q : ℕ),
    (∀ v, s ≠ N v * Q) → 0 < Q →
  A.w152852 (w029595 C s Q) ∧ w904492.w327685 (w029595 C s Q) (k * R) ∧ (w029595 C s Q).v463997 = ∑ v, (z v).v463997 ∧
  (∀ j : ℕ, C.E.w915440 (j + 1) ⊓ v747052.Sub.v663963 (v341367 (w904492.w781849 (s, (Q : A.v129527)) (j + 1)))
      (⊥ : A.M.Sub Unit) =
      (C.E.w915440 j).map (v341367 (w904492.w271316 (Q : A.v129527) (-s) j)) ∧
    (C.E.w915440 (j + 1)).map (v341367 (w904492.w781849 (s, (Q : A.v129527)) (j + 1))) =
        (w029595 C s Q).step ((k * R : ℕ) - (j : ℝ))) ∧
  ∑ j ∈ Finset.range (2 * (k * R)), (w322504.w553964 (C.E.w915440 j) - j * w322504.w553964
      ((w029595 C s Q).step ((k * R : ℕ) - (j : ℝ)))) =
    w225675 (w029595 C s Q) ^ 2 - (k * R : ℝ) ^ 2

def w322533 : Prop := ∀ (A : v166225) {k R H N z} (C : A.w569116 k R H N z) (s : A.v129527) (Q : ℕ),
    w635889 A → (∀ v, s ≠ N v * Q) →
  0 < Q → IsCoprime s Q → ∃ (𝔓 : Finset Nat.Primes) (x : Fin k → ℝ),
    (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (s - N v * Q)) ∧
    (∀ v, w370835 (s - (N v : A.v129527) * (Q : A.v129527)) - k * Real.log (2 * H) ≤ x v ∧ x v ≤
        w370835 (s - (N v : A.v129527) * (Q : A.v129527))) ∧
    ∑ v, x v * ((k * R + (w029595 C s Q).v463997) * (R - (z v).v463997) - w225675 (w029595 C s Q).w219048 * w225675
        (z v).w219048) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.w901952 ℓ (w904492.w781849 (s, (Q : A.v129527)) (j + 1)) (C.E.w915440 (j + 1))).toReal

def w360063 : Prop := ∀ (A : v166225) {k R H N z} (C : A.w569116 k R H N z),
    ∃ (f : A.w682678 → ℝ) (g : Nat.Primes → ℝ),
  A.w098372 f g ∧ w212787 g (2 * (k * R) * (∑ v, A.D (z v) + w993491 2000 k R H)) ∧
  ∀ (P : A.w682678) (s : A.v129527) (Q : ℕ) (σ : v608917 P.1), 2 * H < (P.1 : ℕ) → IsUnit (Q : v608917 P.1) →
      Q * σ = P.2 s →
    (∀ v, IsUnit (σ - (N v : v608917 P.1))) → dist (A.w420401 P (w029595 C s Q))
      (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => A.w420401 P (z v)) (w356867 σ)) ^ 2 ≤
               4 * (k * R) * f P

def w125520 : Prop := w218066 → w488477 → w696226
def w784839 : Prop := w218066 → w626245
def w800799 : Prop := w914001 → w506853 → w065974 → w194877 →
    w349613 → w591042 →
  w322533
def w398372 : Prop := w567400 → w125030 → w696226 → w626245 →
    w591042 →
  w322533 → w360063 → ∀ A : v166225, w635889 A → w995773 A 2000

theorem w784425 (h : w815592) (w727006 : ∀ A : v166225, w635889 A → w995773 A 2000) :
    w957949 :=
  fun A₀ d₀ F _ _ frob =>
    let ⟨B, dg, h₁, h₂⟩ := h A₀ d₀ F frob
    ⟨B, dg, w727006 _ ⟨h₁, h₂⟩⟩

end w439130.w906888.w682013.v992012
