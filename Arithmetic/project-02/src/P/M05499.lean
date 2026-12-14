import P.M63603
import P.M25365
import P.M25736

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

set_option linter.unusedVariables false

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s : ℕ} (b : Fin s → k)

def w300491 (N w : ℕ) (φ : K) : Prop := ∀ Q, w405182 X b N Q → v (Q.val φ) * (⨅ l, v (Q.val X.x - b l)) ^ w ≤ 1

def v405338 (p : k[X]) (m : ℕ) (a A : ℝ) : Prop := ∀ i j, j ≠ i → a * w290733 v p (b i) (v (b i - b j)) ≤
  A * (∏ l ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l))) ^ m

def w355524 (r R : ℝ) : Prop := 0 < r ∧ ∀ i j, j ≠ i → r ≤ v (b i - b j) ∧ v (b i - b j) ≤ R

end

section

variable {E K : Type} [Field E] [NumberField E] [Algebra E w687479] [Field K] [Algebra w687479 K] (A : Set K)
  (X : Frame w687479 K) (m : ℕ)

structure w258546 {N : ℕ} (f : Fin N → K) (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E)
    (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E) : Prop where
  mem : ∀ j, f j ∈ A
  basis : LinearIndependent w687479 f ∧ Submodule.span w687479 (.range f) = X.R m 0
  inf : ∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : w687479 →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) →
    w588337 σ m (∑ j, up (γ v i j) • f j) X.x ≤ 1
  fin : ∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue w687479 ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
    w070328 V v' → ∃ c ∈ V, ∃ u ∈ A, ∑ j, up (γ' v i j) • f j = c * (X.D u / u) ^ m
  unit : {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite

variable (E) in
def w704062 (h : ℝ) : Prop := ∀ (N : ℕ) (f : Fin N → K) (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) γ',
  w258546 A X m f γ γ' → w907786 γ γ' ≤ h

def w502244 (C : w285463 E) (j : C.field →+* K) : Prop :=
  (∀ a : E, j (algebraMap E _ a) = algebraMap w687479 K (up a)) ∧ adjoin w687479 (Set.range j) = ⊤

end

def w694177 (N₀ N w : ℕ) (p : ∀ (K : Type) [Field K] [Algebra w687479 K] (_ : Frame w687479 K) (s : ℕ),
    (Fin s → w687479) → Prop) : Prop :=
  w350983 fun K _ _ X s b => v957260 X + s ≤ N₀ → w * N₀ ^ 2 + N₀ ≤ N → 0 < w → p K X s b

def w562264 (p : ∀ (E K : Type) [Field E] [NumberField E] [Algebra E w687479] [Field K] [Algebra w687479 K]
    (C : w285463 E), (C.field →+* K) → Prop) : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Algebra E w687479]
  [Field K] [Algebra w687479 K] [w030724 w687479 K] (C : w285463 E) (j : C.field →+* K), w502244 C j → p E K C j

def w566519 : Prop := ∀ N₀ N w, w694177 N₀ N w fun K _ _ X _ b => {Q | w405182 X b N Q}.Finite ∧
  ∀ (r : ℕ) (f : Fin r → K), LinearIndependent w687479 f → (∀ j, f j ∈ X.R w 0) → ∃ Q : Fin r → w877358 w687479 K,
    (∀ j, w405182 X b N (Q j) ∧ (Q j).val X.x ∉ Set.range b) ∧ (Matrix.of fun i j => (Q j).val (f i)).det ≠ 0

def w212161 : Prop := ∀ (E P : Type) [Field E] [Finite P] (v : AbsoluteValue E ℝ) (r : ℕ) (a : Fin r → P → E),
  (∃ Q : Fin r → P, (Matrix.of fun i j => a i (Q j)).det ≠ 0) → ∃ γ : Matrix (Fin r) (Fin r) E,
    v γ.det * ⨆ Q : Fin r → P, v (Matrix.of fun i j => a i (Q j)).det = 1 ∧ ∀ i y, v (∑ j, γ i j * a j y) ≤ 1

def w138621 : Prop := ∀ (v : AbsoluteValue w687479 ℝ) (p : w687479[X]) (c e : w687479) (N : ℕ) (Λ : Finset ℕ) (t : ℝ), e ≠ 0 →
  (∀ l ∈ Λ, l ≤ N ∧ v (p.eval (c + l * e)) ≤ t) → p.natDegree < Λ.card →
    (IsNonarchimedean v → v N.factorial ^ N * w290733 v p c (v e) ≤ t) ∧
      ((∀ j : ℕ, v j = j) → w290733 v p c (v e) ≤ (N + 1) ^ (N + 1) * t)

def w647606 : Prop := ∀ N₀ N w, ∃ A : ℝ, w694177 N₀ N w fun _ _ _ X _ b => ∀ (v : AbsoluteValue w687479 ℝ), ∀ φ ∈ X.R w 0,
  w300491 v X b N w φ → ∀ i, 0 < i → i ≤ N₀ →
    (IsNonarchimedean v → v405338 v b (v159054 X ((φ * v809484 X b ^ w) ^ i)) (w * i) (v N.factorial ^ N) 1) ∧
      ((∀ j : ℕ, v j = j) → v405338 v b (v159054 X ((φ * v809484 X b ^ w) ^ i)) (w * i) 1 A)

def w946872 : Prop := ∀ N₀ N w, w694177 N₀ N w fun K _ _ X _ b => ∀ (v : AbsoluteValue w687479 ℝ), IsNonarchimedean v →
  ∀ φ ∈ X.R w 0, w300491 v X b N w φ → ∀ V, w070328 V v →
    ∃ i, (N.factorial : K) ^ (N + 1) * φ * (X.x - algebraMap w687479 K (b i)) ^ w ∈ V

def w712523 : Prop := w350983 fun _ _ _ X _ b => ∀ w i : ℕ, 0 < w → 0 < i → ∀ φ ∈ X.R w 0, ∀ l,
  (v159054 X ((φ * v809484 X b ^ w) ^ i)).eval (b l) = 0

def v809032 : Prop := ∀ (s m : ℕ) (b : Fin s → ℂ) (p : ℂ[X]) (A r R : ℝ) (T : ℂ) (i : Fin s), 2 ≤ s → 0 < m →
  w355524 (fun z : ℂ => ‖z‖) b r R → p.natDegree ≤ (s - 2) * m → p.eval (b i) = 0 → v405338 (fun z : ℂ => ‖z‖) b p m 1 A →
  (∀ l, ‖T - b i‖ ≤ ‖T - b l‖) → ‖p.eval T‖ ≤ (s * m + 1) * 2 ^ (s * m) * A *
    (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m * min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))

def w405625 : Prop := ∀ N₀ N w, ∃ A : ℝ, w694177 N₀ N w fun K _ _ X _ b => ∀ (χ : K →+* ℂ) (r R : ℝ), ∀ φ ∈ X.R w 0,
  w300491 (fun a => ‖χ (algebraMap w687479 K a)‖) X b N w φ → w355524 (fun a => ‖χ (algebraMap w687479 K a)‖) b r R →
    ∃ i, ∀ ρ, ρ = ‖χ (X.x - algebraMap w687479 K (b i))‖ →
      0 < ρ ∧ ‖χ φ‖ * ρ ^ w ≤ A * min 1 (min (ρ / r) (R / ρ)) ^ (1 / N₀ : ℝ)

def w022176 : Prop := ∀ δ > (0 : ℝ), ∃ A : ℝ, ∀ (c : ℂ) (r R : ℝ), 0 < r → r ≤ R →
  ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2) ≤ ENNReal.ofReal (A * (R / r) ^ δ)

def w249194 : Prop := ∀ N₀ N w, ∀ δ > (0 : ℝ), ∃ A : ℝ, w694177 N₀ N w fun K _ _ X _ b => ∀ (σ : w687479 →+* ℂ) (r R : ℝ),
  ∀ φ ∈ X.R w 0, w300491 (fun a => ‖σ a‖) X b N w φ → w355524 (fun a => ‖σ a‖) b r R → ∀ q : ℚ,
    |(q : ℝ)| * (A * (R / r) ^ δ) ≤ 1 → w588337 σ w ((q : w687479) • φ) X.x ≤ 1

def w451606 : Prop := w147547 fun F K _ _ _ _ _ _ C => ∀ S : Finset K, ∃ Z : Finset w687479,
  w066914 fun E _ _ _ => (∀ a ∈ Z, w231743 E a) → ∀ φ ∈ S, C.v542217 E φ

def w872275 : Prop := ∀ N₀ : ℕ, ∃ A : ℝ, w066914 fun E _ _ _ => ∀ s ≤ N₀, ∀ b : Fin s → E, Function.Injective b →
  ∃ r R : InfinitePlace E → ℝ, (∀ v, r v ≤ R v ∧ w355524 v b (r v) (R v)) ∧
    ∑ v, v.mult * Real.log (R v / r v) ≤ finrank ℚ E * (A * (ht (fun i => up (b i)) + 1))

def w048777 : Prop := ∀ N₀ N w, w694177 N₀ N w fun K _ _ X _ b => ∀ (r : ℕ) (f : Fin r → K),
  LinearIndependent w687479 f → (∀ j, f j ∈ X.R w 0) → ∃ Z : Finset w687479, w066914 fun E _ _ _ => (∀ a ∈ Z, w231743 E a) →
    (∀ T : Ext E, {v | w860467 (T.fin v) X b N w f ≠ 1}.Finite) ∧
    ∀ v : AbsoluteValue E ℝ, ∃ γ : Matrix (Fin r) (Fin r) E, ∀ v' : AbsoluteValue w687479 ℝ, (∀ a, v' (up a) = v a) →
      v γ.det * w860467 v' X b N w f = 1 ∧ ∀ i, w300491 v' X b N w (∑ j, up (γ i j) • f j)

def w795810 : Prop := ∀ N₀ N w r : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → ∃ A : ℝ,
  w147547 fun F K _ _ _ _ _ _ C => ∀ (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (f : Fin r → K),
  w566199 C X b N₀ → LinearIndependent w687479 f → Submodule.span w687479 (.range f) = X.R w 0 → ∃ Z : Finset w687479,
    w066914 fun E _ _ _ => w231743 F ≤ w231743 E → (∀ a ∈ Z, w231743 E a) → ∀ T : Ext E,
      ∃ (γ : InfinitePlace E → Matrix (Fin r) (Fin r) E) (γ' : _), w258546 {y | C.v542217 E y} X w f γ γ' ∧
        T.v333875 (fun v => -Real.log (w860467 v X b N w f)) ≤ w907786 γ γ' + finrank ℚ E * (ε * ht b + A)

def w278331 : Prop := w147547 fun _ K _ _ _ _ _ _ C =>
  ∃ (X : Frame w687479 K) (s N₀ : ℕ) (b : Fin s → w687479), w566199 C X b N₀

def w835471 : Prop := w562264 fun E _ _ _ _ _ _ C j => ∀ (σ : w687479 →+* ℂ) (m : ℕ) (φ t : C.field),
  w588337 σ m (j φ) (j t) = w588337 (σ.comp (algebraMap E w687479)) m φ t

def w884449 : Prop := w562264 fun E K _ _ _ _ _ C j => ∀ (F : Type) [Field F] [Algebra F w687479] (n : ℕ)
  (P : w209440 F K n) (X : Frame w687479 K) (σ : w687479 →+* ℂ) (m : ℕ), (∀ y, P.v542217 F y → y ∈ Set.range j) → P.v542217 F X.x →
  ∀ φ ∈ Set.range j, w588337 σ m φ X.x ≤ 1 → (2 ≤ m → w837924 P X σ m φ) ∧ (0 < m → w837924 P X σ (m * 2) (φ ^ 2))

def w399436 : Prop := w147547 fun F K _ _ _ _ _ _ P => ∀ (X : Frame w687479 K) (s N₀ m : ℕ) (b : Fin s → w687479),
  w566199 P X b N₀ → 0 < m → ∃ B : ℝ, w066914 fun E _ _ _ => ∀ (C : w285463 E) (j : C.field →+* K), w502244 C j →
    (∀ y, P.v542217 F y → y ∈ Set.range j) → w704062 E (Set.range j) X m (finrank ℚ E * B)

def v260703 : Prop := w562264 fun E K _ _ _ _ _ C j => ∀ (X : Frame w687479 K) (m : ℕ) (h : ℝ), X.x ∈ Set.range j →
  0 < m → (w433260 C m h ↔ w704062 E (Set.range j) X m h)

def w896968 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F),
  ∃ (n : ℕ) (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F), w486150 n z G

def Base : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (n : ℕ) (z : Fin 2 → C.field)
  (G : MvPolynomial (Fin 2) F), w486150 n z G → ∃ (K : Type) (_ : Field K) (_ : Algebra F w687479) (_ : Algebra w687479 K)
    (_ : w030724 w687479 K) (j : C.field →+* K) (P : w209440 F K n), w502244 C j ∧ w236986 w687479 K = C.w236986 ∧
      finrank ℚ F * P.H ≤ w338772 G ∧ 0 ≤ P.H ∧ ∀ y, P.v542217 F y ↔ y ∈ Set.range j

def w013981 : Prop := w562264 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : w209440 F K n) (X : Frame w687479 K)
  (l : FinitePlace F) (ν : ℕ), 2 ≤ w236986 w687479 K → (∀ y, P.v542217 F y ↔ y ∈ Set.range j) → P.v542217 F X.x →
    w459834 C (l.maximalIdeal.valuation F).valuationSubring ν → w163250 P X (w236986 w687479 K) l ν

def v938478 : Prop := w562264 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : w209440 F K n),
  (∀ y, P.v542217 F y ↔ y ∈ Set.range j) → w066914 fun E _ _ _ => ∀ [Algebra F E] (C' : w285463 E) (p : C'.X ⟶ C.X),
    (∀ a : F, up (algebraMap F E a) = up a) → v624124 p →
      ∃ j' : C'.field →+* K, w502244 C' j' ∧ ∀ y, P.v542217 E y ↔ y ∈ Set.range j'

def v687229 : Prop := ∀ N₀ g : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, w562264 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : w209440 F K n)
  (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (V : ℝ), (∀ y, P.v542217 F y ↔ y ∈ Set.range j) → w566199 P X b N₀ →
    w893729.w303889 X b g ((N₀ + 1) ^ 2) V → ∀ h ∈ w483221 C 1, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

def w290679 : Prop := w325526 → Val.v602443 → w566519
def w052449 : Prop := w212161
def w458913 : Prop := w138621
def w909620 : Prop := w325526 → Val.v602443 → w440041 → w138621 → w647606
def w269324 : Prop := Val.v602443 → Val.w703609 → w647606 → w946872
def w063029 : Prop := w325526 → Val.v602443 → w712523
def w939165 : Prop := v809032
def w216596 : Prop := Val.v602443 → w647606 → w712523 → v809032 → w405625
def w182625 : Prop := w022176
def w631019 : Prop := Val.v602443 → w405625 → w022176 → w249194
def w024683 : Prop := w451606
def w248894 : Prop := w110534 → w872275
def w194741 : Prop := w325526 → w440041 → w566519 → w212161 → w048777
def w705264 : Prop := w110534 → w946872 → w249194 → w451606 → w872275 → w048777 → w795810
def w505547 : Prop := w325526 → w377330 → w278331
def w300451 : Prop := Scheme.w123865 → w835471
def w728667 : Prop := w325526 → Scheme.w123865 → Scheme.w539757 → Scheme.w098163 → w835471 → w884449
def w748844 : Prop := w325526 → w110534 → w727153 → w894451 → w566519 → w884449 → w399436
def w851518 : Prop := w325526 → w110534 → Scheme.w123865 → Scheme.w539757 → Scheme.v227629 → Scheme.w897666 →
  Scheme.w799452 → Scheme.w345507 → Scheme.w424800 → w835471 → v260703
def w735283 : Prop := Scheme.w123865 → w896968
def w563477 : Prop := Scheme.w123865 → Scheme.w539757 → Scheme.v227629 → Scheme.w799452 → Scheme.w782076 →
  Scheme.v298554 → Base
def w509399 : Prop := w325526 → Scheme.w123865 → Scheme.w539757 → Scheme.w874488 → Scheme.w617297 → w013981
def w338593 : Prop := Scheme.w123865 → w110534 → v938478
def w748449 : Prop := w285463.w125935 → w110534 → w795810 → v260703 → v938478 → v687229
def w487821 : Prop := w325526 → w285463.w125935 → w110534 → w795810 → w278331 → w399436 → v260703 →
  w896968 → Base → v938478 → w697256
def w436322 : Prop := w110534 → Scheme.w149693 → w884449 → v260703 → Base → w013981 → v938478 →
  v687229 → w697256 → (∀ g, 2 ≤ g → w285463.w544339 g) → w994404 → w078805

end w439130.w893729.w303889
