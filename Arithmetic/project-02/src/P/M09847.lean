import P.M01964
import P.M21158

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

def w147547 (p : ∀ (F K : Type) [Field F] [NumberField F] [Algebra F w687479] [Field K] [Algebra w687479 K] (n : ℕ),
    w209440 F K n → Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Algebra F w687479] [Field K] [Algebra w687479 K]
  [w030724 w687479 K] (n : ℕ) (C : w209440 F K n), p F K n C

def w350983 (p : ∀ (K : Type) [Field K] [Algebra w687479 K] (_ : Frame w687479 K) (s : ℕ), (Fin s → w687479) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra w687479 K] [w030724 w687479 K] (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479),
    v782116 X b → p K X s b

section

variable {F K : Type} [Field F] [Algebra F w687479] [Field K] [Algebra w687479 K] {n : ℕ} (C : w209440 F K n)
  (β : Valuation w687479 ℝ≥0) (X : Frame w687479 K) {s : ℕ} (b : Fin s → w687479) (W : Finset ℕ) {g : ℕ}
  (G : ∀ w, Fin (dim g w) → K)

structure w566199 (N : ℕ) : Prop where
  branch : v782116 X b
  points : v819083 F b
  rat : C.v542217 F X.x
  le : v957260 X + s ≤ N

def w135607 : Prop := ∀ w ∈ W, ∀ j c, ∀ ρ > 0, ∀ μ, v930162 β X.x c ρ μ → μ (G w j) * ρ ^ w ≤ 1

def v820467 (ν : ℕ) : Prop := ∀ i, ∃ Z : Finset ℝ, ∀ ρ > 0, ρ ∉ Z → ∀ μ, v930162 β X.x (b i) ρ μ →
  (∀ w ∈ W, ∀ j j', μ (G w j * X.D (G w j') - G w j' * X.D (G w j)) * ρ ^ (2 * w + 1) < 1) ∧
    ∀ j : Fin (dim g 2), ν ≤ j → μ (G 2 j) * ρ ^ 2 < 1

structure w767388 (ν : ℕ) : Prop where
  w305471 : ∀ w ∈ W, w623087 (v115716 β) X b w (G w) 0
  low : w135607 β X W G
  thin : v820467 β X b W G ν

abbrev v481252 (c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (w : ℕ) (i : Fin (dim g w)) : K :=
  ∑ j, up (c w i j) • G w j

variable (F) in
def v970510 [NumberField F] (N : ℕ) (B : ℝ) : Prop := ∃ κ : FinitePlace F → ℝ, 0 ≤ κ ∧
  (∀ S : Finset (FinitePlace F), ∑ l ∈ S, κ l ≤ B) ∧ ∀ l : FinitePlace F, l N.factorial = 1 →
    ∃ (v : AbsoluteValue w687479 ℝ) (t : ℝ), IsNonarchimedean v ∧ 0 < t ∧ (∀ a : F, v (up a) = l a ^ t) ∧
      ∀ w ∈ W, w623087 v X b w (G w) (t * κ l)

end

def w377330 : Prop := w147547 fun F K _ _ _ _ _ _ C =>
  (∀ X : Frame w687479 K, C.v542217 F X.x → ∀ γ φ, C.ρ γ (X.D φ) = X.D (C.ρ γ φ)) ∧
  (∀ (r : ℕ) (e : Fin r → K) (a : Fin r → w687479), LinearIndependent w687479 e → (∀ i, C.v542217 F (e i)) →
    C.v542217 F (∑ i, a i • e i) → ∀ i, w231743 F (a i)) ∧
  ∀ (r : ℕ) (a : Fin r → w687479) (ψ : Fin r → K), LinearIndependent F a → (∀ i, C.v542217 F (ψ i)) →
    ∑ i, a i • ψ i = 0 → ∀ i, ψ i = 0
def w934456 : Prop := w325526 → w110534 → w377330

def w386083 : Prop := w147547 fun F K _ _ _ _ _ _ C => ∀ (X : Frame w687479 K) (s N : ℕ) (b : Fin s → w687479),
  w566199 C X b N → C.v542217 F (v809484 X b) ∧ ∀ φ, C.v542217 F φ → w101466 X φ → ∀ γ : w687479 ≃ₐ[F] w687479,
    (v159054 X φ).map (γ : w687479 →+* w687479) = v159054 X φ
def w117590 : Prop := Val.v602443 → w386083

def w323539 : Prop := w147547 fun F K _ _ _ _ _ _ C => ∀ (X : Frame w687479 K) (s N : ℕ) (b u : Fin s → w687479),
  w566199 C X b N → (∀ (γ : w687479 ≃ₐ[F] w687479) i j, γ (b i) = b j → γ (u i) = u j) →
    ∀ η ∈ X.R 2 0, C.v542217 F η → w231743 F (v908891 X b u η)
def w697108 : Prop := w110534 → Val.v602443 → w386083 → w323539

def w527779 : Prop := ∀ (K : Type) [Field K] [Algebra w687479 K] [w030724 w687479 K] (X : Frame w687479 K),
  (∀ g w : ℕ, w236986 w687479 K = g → 2 ≤ g → 2 ≤ w → finrank w687479 (X.R w 0) = dim g w ∧ ∀ e : Fin (dim g w) → K,
    Submodule.span w687479 (.range e) = X.R w 0 → LinearIndependent w687479 e) ∧
  (∀ w i : ℕ, ∀ φ ∈ X.R w 0, φ ^ i ∈ X.R (w * i : ℕ) 0) ∧
  ∀ Y : Frame w687479 K, Y.D X.x ≠ 0 ∧ (∀ u, Y.D u = Y.D X.x * X.D u) ∧ ∀ w : ℕ,
    (∀ φ, φ ∈ X.R w 0 ↔ φ * Y.D X.x ^ w ∈ Y.R w 0) ∧ (∀ A φ, w483372 X A w φ → w483372 Y A w (φ * Y.D X.x ^ w)) ∧
    ∀ (r : ℕ) (e : Fin r → K), Submodule.span w687479 (.range e) = X.R w 0 →
      Submodule.span w687479 (.range fun j => e j * Y.D X.x ^ w) = Y.R w 0
def w777522 : Prop := w325526 → w527779

def w657086 : Prop := w147547 fun F K _ _ _ _ _ _ C => ∀ (X Y : Frame w687479 K) (g ν : ℕ) (l : FinitePlace F),
  C.v542217 F X.x → C.v542217 F Y.x → w163250 C X g l ν → w163250 C Y g l ν
def w476077 : Prop := w377330 → w527779 → w657086

def w924205 : Prop := ∀ (v : AbsoluteValue w687479 ℝ) (e p : ℕ → w687479) (n : ℕ) (z : w687479) (t : ℝ), 0 ≤ t → e 0 = 1 →
  (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * p (j - i)) → ∑ j ∈ Finset.range (n + 1), e j * z ^ (n - j) = 0 →
  (∀ i < n, v (p (i + 1)) ≤ t ^ (i + 1)) →
    ((∀ j : ℕ, v j = j) → v z ≤ n * t) ∧ (IsNonarchimedean v → v n.factorial * v z ≤ t)
def w183224 : Prop := w924205

def w440041 : Prop := w350983 fun K _ _ X _ b => ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ Q : w877358 w687479 K, Q.v494659 0 X.x →
  Q.val X.x ∉ Set.range b → Q.v494659 0 φ ∧ ∃ e : ℕ → w687479, e 0 = 1 ∧
    (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * (v159054 X ((φ * v809484 X b ^ w) ^ (j - i))).eval (Q.val X.x)) ∧
    ∑ j ∈ Finset.range (v957260 X + 1), e j * (Q.val φ * (∏ i, (Q.val X.x - b i)) ^ w) ^ (v957260 X - j) = 0
def w175145 : Prop := w325526 → Val.v602443 → v184042 → w440041

def w495612 : Prop := ∀ (N : ℕ) (α : ℝ), 0 ≤ α → ∃ A > (0 : ℝ), ∀ (p : ℂ[X]) (c : ℂ) (ρ : ℝ), p.natDegree ≤ N → 0 < ρ →
  ENNReal.ofReal (A * ‖p.eval c‖ ^ α * ρ ^ 2) ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α)
def w976125 : Prop := w495612

def w983377 : Prop := ∀ N m : ℕ, 0 < m → ∃ A : ℝ, 0 ≤ A ∧ w147547 fun _ K _ _ _ _ _ _ C => ∀ (X Y : Frame w687479 K)
  (s : ℕ) (b : Fin s → w687479) (σ : w687479 →+* ℂ), w566199 C Y b N → ∀ φ ∈ X.R m 0, w837924 C X σ m φ →
    ∀ Q : w877358 w687479 K, Q.v494659 0 Y.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ ‖σ (Q.val Y.x - b j)‖) →
      ‖σ (Q.val (φ * Y.D X.x ^ m))‖ * ρ ^ m ≤ Real.exp A
def w463438 : Prop := Val.v602443 → w527779 → w924205 → w440041 → w495612 → w983377

def w627925 : Prop := w350983 fun K _ _ X _ _ => ∀ (v : AbsoluteValue w687479 ℝ) (β : Valuation w687479 ℝ≥0) (N : ℕ),
  ⇑v = v115716 β → v957260 X ≤ N → ∀ c, ∀ ρ > 0, ∀ μ, v930162 β X.x c ρ μ → w070328 μ.valuationSubring v ∧
    (∀ a, μ (algebraMap w687479 K a) = β a) ∧ ∀ (w : ℕ) (φ : K),
    (w483372 X μ.valuationSubring w φ → v N.factorial ^ (N ^ 2 * w) * (μ φ * ρ ^ w) ≤ 1) ∧
    (w483372 X μ.valuationSubring.nonunits w φ → v N.factorial ^ (N ^ 2 * w) * (μ φ * ρ ^ w) < 1)
def w863018 : Prop := Val.v602443 → w627925

def w882863 : Prop := w350983 fun K _ _ X _ b => ∀ (v : AbsoluteValue w687479 ℝ) (N m : ℕ), IsNonarchimedean v →
  v957260 X ≤ N → ∀ φ ∈ X.R m 0, (∀ V : ValuationSubring K, w070328 V v → w483372 X V m φ) → ∀ Q : w877358 w687479 K, Q.v494659 0 X.x → ∀ ρ > (0 : ℝ),
    (∀ j, ρ ≤ v (Q.val X.x - b j)) → v N.factorial ^ (N ^ 2 * m + 1) * (v (Q.val φ) * ρ ^ m) ≤ 1
def w472276 : Prop := Val.v602443 → w924205 → w440041 → w627925 → w882863

def w740555 : Prop := w147547 fun F K _ _ _ _ _ _ C => ∀ (X : Frame w687479 K) (s N : ℕ) (b : Fin s → w687479)
  (β : Valuation w687479 ℝ≥0) (p : ℕ) (T : Finset (Set K)) (i : Fin s), w566199 C X b N → p ≠ 0 → β p < 1 →
    {ρ | 0 < ρ ∧ ∃ μ, v930162 β X.x (b i) ρ μ ∧ {φ ∈ μ.valuationSubring | C.v542217 F φ} ∈ T}.Finite
def w299423 : Prop := Val.v602443 → w386083 → w740555

def w208598 : Prop := w350983 fun K _ _ X _ _ => ∀ (β : Valuation w687479 ℝ≥0) (N w : ℕ), v957260 X ≤ N →
  β N.factorial = 1 → ∀ c, ∀ ρ > 0, ∀ μ, v930162 β X.x c ρ μ → ∀ (θ φ ψ : K) (a a' : w687479), θ ≠ 0 → μ θ * ρ ≤ 1 →
    μ (φ / θ ^ w) ≤ 1 → μ (ψ / θ ^ w) ≤ 1 → μ (φ / θ ^ w - algebraMap w687479 K a) < 1 →
    μ (ψ / θ ^ w - algebraMap w687479 K a') < 1 → μ (φ * X.D ψ - ψ * X.D φ) * ρ ^ (2 * w + 1) < 1
def w888355 : Prop := Val.v602443 → w208598

def w359712 : Prop := w350983 fun K _ _ X _ b => ∀ (v : AbsoluteValue w687479 ℝ) (β : Valuation w687479 ℝ≥0)
  (N w r p : ℕ) (e : Fin r → K), ⇑v = v115716 β → v957260 X ≤ N → v N.factorial = 1 → p ≠ 0 → v p < 1 → 0 < w →
  LinearIndependent w687479 e → Submodule.span w687479 (.range e) = X.R w 0 →
  (∀ j c, ∀ ρ > 0, ∀ μ, v930162 β X.x c ρ μ → μ (e j) * ρ ^ w ≤ 1) →
  (∀ (a : Fin r → w687479) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, w070328 V v ∧
    ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • e j ∈ V) → w623087 v X b w e 0
def w404269 : Prop := Val.v602443 → w359712

def w066915 : Prop := w147547 fun F K _ _ _ _ _ _ C => ∀ (X : Frame w687479 K) (s N g ν : ℕ) (b : Fin s → w687479)
  (l : FinitePlace F) (W : Finset ℕ), w566199 C X b N → w236986 w687479 K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) →
  l N.factorial = 1 → w163250 C X g l ν → ∃ G : ∀ w, Fin (dim g w) → K, (∀ w ∈ W, ∀ j, C.v542217 F (G w j)) ∧
    ∀ v β, w652623 v l → ⇑v = v115716 β → w767388 β X b W G ν
def w269476 : Prop := w110534 → w527779 → w627925 → w740555 → w208598 → w359712 → w066915

def w701519 : Prop := w350983 fun K _ _ X _ b => ∀ (β : Valuation w687479 ℝ≥0) (W : Finset ℕ) (g ν : ℕ)
  (G G' : ∀ w, Fin (dim g w) → K), 2 ∈ W → w767388 β X b W G ν → (∀ w ∈ W, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) w687479,
    (∀ i j, β (A i j) < 1) ∧ ∀ i, G' w i = G w i + ∑ j, A i j • G w j) → w767388 β X b W G' ν
def w400715 : Prop := Val.v602443 → w701519

def w830550 : Prop := w350983 fun K _ _ X _ b => ∀ (β : Valuation w687479 ℝ≥0) (g ν n₀ n₁ : ℕ)
  (G : ∀ w, Fin (dim g w) → K) (q : w687479), 0 < n₀ → Odd n₁ → β q < 1 → w767388 β X b (v673867 n₀ n₁) G ν →
    ∀ η ∈ v737671 (v115716 β) X n₀ n₁ G q ν, η ∈ X.R 2 0 ∧ ∀ i, {ρ | 0 < ρ ∧ 1 ≤ w648733 (v115716 β) X b 2 η (b i) ρ}.Finite
def w183353 : Prop := Val.v602443 → w527779 → w830550

def w165156 : Prop := w147547 fun F K _ _ _ _ _ _ C => ∀ (X : Frame w687479 K) (g ν n₀ n₁ : ℕ)
  (G : ∀ w, Fin (dim g w) → K) (q : F) (v : AbsoluteValue w687479 ℝ) (l : FinitePlace F), C.v542217 F X.x → w652623 v l →
  (∀ w ∈ v673867 n₀ n₁, ∀ j, C.v542217 F (G w j)) → ∀ η ∈ v737671 v X n₀ n₁ G (up q) ν,
    η ∈ v248192 (k := w687479) v {η' ∈ v737671 v X n₀ n₁ G (up q) ν | C.v542217 F η'}
def w270216 : Prop := w110534 → w377330 → w165156

def w914608 : Prop := w147547 fun F K _ _ _ _ _ _ C => ∀ (P : v185051 F) (X : Frame w687479 K) (s r N g ν n₀ n₁ : ℕ)
  (b : Fin s → w687479) (u : Fin r → Fin s → w687479) (η : ℝ) (G : ∀ w, Fin (dim g w) → K) (q : F)
  (v : AbsoluteValue w687479 ℝ) (β : Valuation w687479 ℝ≥0) (l : FinitePlace F), w566199 C X b N → w878740 F b u η →
  0 < n₀ → Odd n₁ → w652623 v l → ⇑v = v115716 β → q ≠ 0 → l q < 1 → (∀ w ∈ v673867 n₀ n₁, ∀ j, C.v542217 F (G w j)) →
  w767388 β X b (v673867 n₀ n₁) G ν → v692232 v X b n₀ n₁ G (up q) ν u 0 (Real.log (v (up (P.π l / P.p l))))
def w920036 : Prop := Val.v602443 → w523920 → w323539 → w830550 → w165156 → w914608

def w014799 : Prop := w147547 fun F K _ _ _ _ _ _ C => ∀ (X : Frame w687479 K) (s N g ν : ℕ) (b : Fin s → w687479)
  (l : FinitePlace F) (W : Finset ℕ) (e : ∀ w, Fin (dim g w) → K) (v₀ : AbsoluteValue w687479 ℝ) (t κ : ℝ),
  w566199 C X b N → w236986 w687479 K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) → 2 ∈ W → l N.factorial = 1 → w163250 C X g l ν →
  (∀ w ∈ W, ∀ j, C.v542217 F (e w j)) → IsNonarchimedean v₀ → 0 < t → 0 ≤ κ → (∀ a : F, v₀ (up a) = l a ^ t) →
  (∀ w ∈ W, w623087 v₀ X b w (e w) (t * κ)) → ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
    (∀ w i j, l (c₀ w i j) ≤ Real.exp κ) ∧ ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
      (∀ w ∈ W, ∀ i j, l (c w i j - c₀ w i j) < Real.exp (-κ)) →
        (∀ w ∈ W, (c w).det ≠ 0) ∧ ∀ v β, w652623 v l → ⇑v = v115716 β → w767388 β X b W (v481252 e c) ν
def w245465 : Prop := Val.v602443 → w377330 → w527779 → w066915 → w701519 → w014799

def w216880 : Prop := ∀ d : ℕ, ∃ A : ℝ, 0 ≤ A ∧ w147547 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d → ∀ (P : v185051 F)
  (X : Frame w687479 K) (s r N g n₀ n₁ : ℕ) (b : Fin s → w687479) (u : Fin r → Fin s → w687479) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (ν : FinitePlace F → Fin g), w566199 C X b N →
  w878740 F b u η → w236986 w687479 K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ v673867 n₀ n₁, ∀ j, C.v542217 F (e w j)) →
  v970510 F X b (v673867 n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ w163250 C X g l (ν l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F), q ≠ 0 ∧
    ht (fun _ : Fin g => up q) ≤ A * (B + ∑ l ∈ S, v558972 l + v341924 F + 1) ∧
    (∀ k, ∀ w ∈ v673867 n₀ n₁, (c k w).det ≠ 0 ∧
      ∀ i, ht (fun j => up (c k w i j)) ≤ A * (B + ∑ l ∈ S, v558972 l + v341924 F + 1)) ∧
    ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, w652623 v l →
      v692232 v X b n₀ n₁ (v481252 e (c (ν l))) (up q) (ν l) u 0 (Real.log (v (up (P.π l / P.p l))))
def w496843 : Prop := w110534 → Val.v602443 → w914608 → w014799 → w216880

structure w727153 : Prop where
  form : w527779
  w863747 : w657086
  eq : w440041
  inf : w983377
  fin : w882863
  w495957 : w216880

end w439130.w893729.v010040
