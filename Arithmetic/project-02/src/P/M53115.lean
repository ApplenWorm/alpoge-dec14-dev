import P.M40294

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial Module w439130.V w439130.V.w618655 w374723

structure w523590 (n : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Fin n → K
  D : Basis (Fin n) K (Derivation ℚ K K)
  basis : IsTranscendenceBasis ℚ τ
  dual : w513250 D τ
  fg : (⊤ : IntermediateField ℚ K).FG

attribute [instance] w523590.field w523590.charZero

namespace w523590
variable {n r : ℕ} (X : w523590 n)

def w889322 (s : ℕ) (e : Fin r → X.K) : Prop := r ≤ s ∧ ∀ i, w854558 s X.τ (e i)
def Le (O : ValuationSubring X.K) (m : ℕ) (f : X.K) (u : Fin n → X.K) : Prop :=
  O.valuation f ≤ O.valuation (w927390 X.D u) ^ m
def w611105 (t : Fin r → X.K) (m : ℕ) (f : X.K) : Prop := ∀ O, w556954 n O → w032380 O t → ∃ u, X.Le O m f u
def w455119 (t : Fin r → X.K) (m : ℕ) (f : X.K) : Prop :=
  ∀ O, w556954 n O → w032380 O t → ∃ u, (∀ i, O.valuation (u i) = 1) ∧ X.Le O m f u
def w071360 (O : ValuationSubring X.K) (e : ℕ) (f : X.K) : Prop :=
  ∀ B, 1 ≤ B → (∀ l, O.valuation (X.τ l) ≤ B) → O.valuation f ≤ B ^ e
def w678504 (O : ValuationSubring X.K) (L m : ℕ) (f : X.K) : Prop := ∃ u, (∀ i, O.valuation (u i) = 1) ∧
  (X.Le O m f u ∨ ∃ π, O.valuation π < 1 ∧ π ^ L * w927390 X.D u ≠ 0 ∧ X.w071360 O (2 * n) (π ^ L * w927390 X.D u)⁻¹)
def w948751 (s : ℕ) (b : X.K) (S : Set X.K) : Prop :=
  ∃ O l, v452669 s X.τ O ∧ w854558 s X.τ l ∧ b * l ∉ O ∧ ∀ f ∈ S, f * l ∈ O
end w523590

structure w289150 {n : ℕ} (B : w523590 n) : Type 1 where
  Y : w523590 n
  ι : B.K →+* Y.K
  map : ι ∘ B.τ = Y.τ
  r : ℕ
  t : Fin r → Y.K
  a : Y.K

structure v894449 (n : ℕ) : Type 1 where
  B : w523590 n
  N : ℕ
  y : Fin N → B.K
  m : ℕ
  log : Set (w289150 B)
  reg : Set (w289150 B)
  one : ∃ i, y i = 1
  basis : ∀ l, ∃ i, y i = B.τ l
  sub : reg ⊆ log
  nonempty : reg.Nonempty
  ne : ∀ C ∈ log, C.a ≠ 0
  cover : ∀ O : ValuationSubring B.K, (∀ q : ℚ, (q : B.K) ∈ O) → ∃ C ∈ log, ∃ O', w032380 O' C.t ∧ O'.comap C.ι = O

namespace v894449
variable {n : ℕ} (P : v894449 n)

def v074912 (s : ℕ) : Prop := w678714 s P.B.τ ∧ P.B.w889322 s P.y ∧ P.m ≤ s ∧
  ∀ C ∈ P.log, w678714 s C.Y.τ ∧ C.Y.w889322 s C.t ∧ w854558 s C.Y.τ C.a
def w869807 (L : ℕ) (f : P.B.K) : Prop := (∀ C ∈ P.log, C.Y.w611105 C.t (P.m * L) (C.a ^ L * C.ι f)) ∧
  ∀ C ∈ P.reg, C.Y.w455119 C.t (P.m * L) (C.a ^ L * C.ι f)
def w181039 (L : ℕ) (f : P.B.K) : Prop := ∀ i, (∀ C ∈ P.log, C.Y.w611105 C.t P.m (C.a * C.ι (P.y i * f))) ∧
  ∀ C ∈ P.reg, ∀ O, w032380 O C.t → C.Y.w678504 O L P.m (C.a * C.ι (P.y i * f))
end v894449

def w524718 : Prop := ∀ (n : ℕ) (Y : w523590 n), (∀ (X : w523590 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ →
    (∀ j a, ι (X.D j a) = Y.D j (ι a)) ∧ (∀ u, ι (w927390 X.D u) = w927390 Y.D (ι ∘ u)) ∧
    (∀ s a, w854558 s Y.τ (ι a) ↔ w854558 s X.τ a) ∧ ∀ O, ∃ O' : ValuationSubring Y.K, O'.comap ι = O) ∧
  ∀ K : IntermediateField ℚ Y.K, (∀ l, Y.τ l ∈ K) → ∃ (X : w523590 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ ∧ Set.range ι = K

def w609333 : Prop := ∀ (n : ℕ) (X : w523590 n) (O : ValuationSubring X.K),
  (∀ q : MvPolynomial (Fin n) ℚ, Prime q → w032380 O X.τ → O.valuation (aeval X.τ q) < 1 →
    (∀ c : MvPolynomial (Fin n) ℚ, ¬ q ∣ c → O.valuation (aeval X.τ c) = 1) →
      w556954 n O ∧ ∀ u, aeval X.τ q * w927390 X.D u ∈ O) ∧
  (∀ l, w900403 X.τ l O → w556954 n O ∧ ∀ u, w927390 X.D u ∈ O) ∧
  ∀ π ≠ (0 : X.K), w556954 n O → O.valuation π < 1 →
    ∃ u₀, (∀ i, O.valuation (u₀ i) = 1) ∧ ∀ u, X.Le O 1 (π * w927390 X.D u) u₀

def w258671 : Prop := ∀ (n e : ℕ) (P : v894449 n) (b Δ : P.B.K), P.w181039 (e + 2 * n * P.m + 1) b →
  (∀ C ∈ P.log, ∀ O, w032380 O C.t → C.Y.w071360 O e (C.ι Δ) ∧ C.Y.w071360 O e (C.a * C.ι (Δ * b))) →
    P.w869807 (e + 2 * n * P.m + 1) (b ^ (e + 2 * n * P.m + 1) * Δ)

variable (G : ℕ → ℕ)

def w654715 : Prop := ∀ (n : ℕ) (X : w523590 n), (∃ s, w678714 s X.τ) ∧ ∀ s, w678714 s X.τ →
  ∃ (d : ℕ) (y : Fin (d + 2) → X.K) (T : Fin n → Fin (d + 2)), Function.Injective y ∧ y 0 = 0 ∧ y 1 = 1 ∧ gen y = ⊤ ∧
    y ∘ T = X.τ ∧ X.w889322 (2 * s + 2) y

def w438379 : Prop := ∀ (s n : ℕ) (X : w523590 n), w678714 s X.τ →
  (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ v992012 (G s) H ∧ ∀ O : ValuationSubring X.K, w032380 O X.τ →
    O.valuation (aeval X.τ H) = 1 → ∀ x, IsIntegral (ring X.τ) x → ∀ j, X.D j x ∈ O) ∧
  (∃ (N : ℕ) (e : Fin N → X.K), X.w889322 (G s) e ∧
    ∀ x, IsIntegral (ring X.τ) x → (∀ l O, w900403 X.τ l O → x / X.τ l ^ s ∈ O) → x ∈ v814383 e) ∧
  ∀ (N : ℕ) (w : Fin N → X.K) (O : ValuationSubring X.K), X.w889322 s w →
    ((∀ i, X.τ i ∈ gen w) → w032380 O w → ∀ φ ∉ O, ∃ O', v452669 (G s) X.τ O' ∧ w032380 O' w ∧ φ ∉ O') ∧
    (v452669 s X.τ O → (∃ l, w l ∉ O) → ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ G s) ∧
      ∀ c : Fin N → ℚ, ∑ i, c i • w i ∈ O → ∑ i, c i * a i = 0)

def v462320 : Prop := ∀ s n : ℕ, n ≤ s → ∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ v992012 (G s) H ∧
  (∀ c : MvPolynomial (Fin n) ℤ, c ≠ 0 → v992012 s c → ∃ c', v992012 (G s) c' ∧ H = c * c') ∧
    ∀ (X : w523590 n) (O : ValuationSubring X.K) (x : X.K), w854558 s X.τ x → X.w071360 O (G s) (aeval X.τ H * x)

def w977956 : Prop :=
  ∀ (s n : ℕ) (X Y : w523590 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ → w678714 s Y.τ → w678714 (G s) X.τ

def w238208 : Prop := ∀ (s n : ℕ) (P : v894449 n), P.v074912 s → ∃ (N : ℕ) (e : Fin N → P.B.K), P.B.w889322 (G s) e ∧
  ∀ f, P.w869807 1 f → f ∈ v814383 e

def w606356 : Prop := ∀ (s n m N r : ℕ) (X : w523590 n) (e : Fin N → X.K) (t : Fin r → X.K), w678714 s X.τ → X.w889322 s e →
  X.w889322 s t → m ≤ s → ∀ f ∈ v814383 e, X.w611105 t m f → ∀ O, w032380 O t → ∃ u, X.w889322 (G s) u ∧ X.Le O m f u

def w538548 : Prop := ∀ (s n m N r : ℕ) (X : w523590 n) (e : Fin N → X.K) (t : Fin r → X.K) (b : X.K), w678714 s X.τ →
  X.w889322 s e → X.w889322 s t → m ≤ s → ¬ X.w611105 t m b → X.w948751 (G s) b {f | f ∈ v814383 e ∧ X.w611105 t m f}

def w539434 : Prop := ∀ (s n m r : ℕ) (X : w523590 n) (t : Fin r → X.K) (b : X.K) (O : ValuationSubring X.K)
  (u : Fin n → X.K), w678714 s X.τ → X.w889322 s t → m ≤ s → w854558 s X.τ b → w032380 O t → X.w889322 s u →
  (∀ i, O.valuation (u i) = 1) → w927390 X.D u ≠ 0 → X.Le O m b u ∨ (∃ u', X.w889322 (G s) u' ∧
    (∀ i, O.valuation (u' i) = 1) ∧ O.valuation (w927390 X.D u) < O.valuation (w927390 X.D u')) ∨
      X.w948751 (G s) b {f | X.w455119 t m f}

def w089976 : Prop := ∀ (s n L m r : ℕ) (X : w523590 n) (t : Fin r → X.K) (b : X.K) (O : ValuationSubring X.K),
  w678714 s X.τ → X.w889322 s t → L ≤ s → m ≤ s → w854558 s X.τ b → w032380 O t →
    X.w678504 O L m b ∨ X.w948751 (G s) b {f | X.w455119 t m f}

def w189600 : Prop := ∀ (s n L N : ℕ) (P : v894449 n) (e : Fin (N + 1) → P.B.K), P.v074912 s → P.B.w889322 s e → L ≤ s →
  (∃ l, ¬ P.w181039 L (e l)) → ∃ e' : Fin N → P.B.K, P.B.w889322 (G s) e' ∧ (∀ i, e' i ∈ v814383 e) ∧
    ∀ f ∈ v814383 e, (∀ i, P.w869807 1 (P.y i * f)) → f ∈ v814383 e'

def w764110 : Prop := ∀ (s n L N : ℕ) (P : v894449 n) (e : Fin N → P.B.K), P.v074912 s → P.B.w889322 s e → L ≤ s →
  ∀ f ∈ v814383 e, f ≠ 0 → (∀ i, P.w869807 1 (P.y i * f)) → ∃ b ∈ v814383 e, b ≠ 0 ∧ w854558 (G s) P.B.τ b ∧ P.w181039 L b

def w113038 : Prop := ∀ (s n : ℕ) (P : v894449 n) (f : P.B.K), P.v074912 s → f ≠ 0 → (∀ i, P.w869807 1 (P.y i * f)) →
  ∃ (L : ℕ) (F : P.B.K), 0 < L ∧ L ≤ G s ∧ F ≠ 0 ∧ w854558 (G s) P.B.τ F ∧ P.w869807 L F

def w266849 : Prop := w850248.w248227 → w850248.w469660 → w524718
def w680806 : Prop := w654715 → w349269 → w545283 → w609333
def w891773 : Prop := w609333 → w258671
def w214403 : Prop := w654715 → ∀ G G', Lift G G' → w223174 G → w624018 G → w531063 G → v468098 G →
  w438379 G'
def w317058 : Prop := ∀ G G', Lift G G' → v462320 G'
def w963404 : Prop := w524718 → ∀ G G', Lift G G' → v074912.v602443 G → v717933 G → w977956 G'
def w792010 : Prop := w850248.w657585 → w524718 → w609333 → ∀ G G', Lift G G' → v074912.v602443 G →
  w438379 G → v462320 G → w238208 G'
def w309955 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w242247 G → w438379 G → w606356 G → w538548 G'
def w271290 : Prop := w739132 → w823705 → ∀ G G', Lift G G' → v074912.v602443 G → w196431 G → v240138 G → w539434 G'
def w287199 : Prop := ∀ G G', v383889 1 G G' → w539434 G → w089976 G'
def w046173 : Prop := w524718 → ∀ G G', Lift G G' → v074912.v602443 G → w438379 G → w538548 G → w089976 G →
  w189600 G'
def w919662 : Prop := ∀ G G', v383889 1 G G' → w189600 G → w764110 G'
def w947287 : Prop := w524718 → w258671 → ∀ G G', Lift G G' → v074912.v602443 G → v462320 G → w238208 G →
  w764110 G → w113038 G'

end w439130.w705092.Cone
