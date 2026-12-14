module
public import P.M91314
public import P.M41613

@[expose] public section

noncomputable section
namespace w439130.w534333
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328
open w439130.V.w052580 w439130.v875870 w439130.w056610 Real

def w464824 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s : ℕ} (t : Fin s → P.K) (b : P.K) : Prop :=
  w260337 g P T ∧ w798481.w360299 P T ∧ s ≤ g ∧ e ≤ g ∧ (∀ j, w854558 g (P.x ∘ T) (t j)) ∧
    w854558 g (P.x ∘ T) b ∧ b ≠ 0 ∧ ∀ O : ValuationSubring P.K, w556954 ℚ P.n O → w032380 O t →
      ∃ u : Fin P.n → P.K, (∀ l, O.valuation (u l) = 1) ∧ 1 ≤ O.valuation (b * P.w965591 u ^ e)

def w012146 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (u : Fin P.n → P.K) : Prop :=
  (∀ l, w854558 g (P.x ∘ T) (u l)) ∧ P.w965591 u ≠ 0

open Classical in
def w921011 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : w877358 F) : ℝ :=
  if ∃ v, w = .inr v ∧ w874488.w621167 P y v then w.w370835 else 0

variable (G : ℕ → ℕ)

def w539101 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), w464824 g P T e t b → w032380 O t → w012146 g P T u →
  (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.w965591 u ^ e) ∨ ∃ u', w012146 (G g) P T u' ∧
    (∀ l, O.valuation (u' l) = 1) ∧ O.valuation (P.w965591 u) < O.valuation (P.w965591 u')

def v922859 : Prop := ∀ (E : w198150) (g : ℕ) (F : Type) [Field F] [NumberField F] (z : v294081 E.K F) (w : FinitePlace F),
  Fintype.card E.τ ≤ g → w845992 (G g) E.y z → w877358.bound (.inr w) (v038148 (G g)) = 1 →
    ∃ O : ValuationSubring E.K, (∀ q : ℚ, (q : E.K) ∈ O) ∧ ∀ x, w854558 g E.y x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1)

def w058635 (Q : ℕ → Prop) : Prop := ∀ (g L : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K)
  (b : P.K) (u : Fin P.n → P.K), Q L → L ≤ g → w464824 g P T e t b → w012146 g P T u →
  ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F) (w : FinitePlace F), w845992 (G g) (P.x ∘ T) z →
    w877358.bound (.inr w) (v038148 (G g)) = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', w012146 (G g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
        (1 ≤ w (z.val b) * w (z.val (P.w965591 u')) ^ e ∨
          exp (L * w877358.w370835 (.inr w)) * w (z.val (P.w965591 u)) ≤ w (z.val (P.w965591 u')))

def w572940 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K),
  w464824 g P T e t b → ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F) (w : w877358 F),
    w845992 (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u, w012146 (G g) P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u)) +
        log (w.bound (v038148 (G g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def w091069 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  w906782 g P T m k f → w798481.w360299 P T → (∀ i, w287141 P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F) (w : w877358 F), w845992 (G g) (P.x ∘ T) z →
    ∃ u, w012146 (G g) P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u) + w921011 P (z.val ∘ P.x) w) +
        log (w.bound (v038148 (G g))) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def w189289 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), w260337 g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), w440010 P.x y → w536890 (G g) (y ∘ T) ∨
    ∃ z : v294081 P.K F, w845992 g (P.x ∘ T) z ∧ z.val ∘ P.x = y

def w195868 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  w906782 g P T m k f → w798481.w360299 P T → (∀ i, w854558 (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F), w845992 (G g) (P.x ∘ T) z →
      let c := fun w : w877358 F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def w409675 : Prop := ∀ e err, w493314 e err → ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ)
  (f : Fin N → P.K), w906782 g P T m k f → w798481.w360299 P T → (∀ i, w287141 P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F), w845992 (e (G g) (finrank ℚ F) + G g) (P.x ∘ T) z →
    w536890 (e (G g) (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨ logHeight (z.val ∘ f) / finrank ℚ F ≤
      m * P.w372658 (z.val ∘ P.x) + (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err (G g) (finrank ℚ F) (log |(discr F : ℝ)|) / finrank ℚ F + G g)

def w694430 : Prop := w739132 → ∀ G G', Lift G G' → v074912.v602443 G → w196431 G → v240138 G → w539101 G'
def w441190 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w242247 G → w819699 G → v922859 G'
def w863332 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → v922859 G → w539101 G → w058635 G' (· = 1)
def w841388 : Prop := w110534 → ∀ G G', v383889 1 G G' → w058635 G (· = 1) → w058635 G' fun _ => True
def w129071 : Prop := w110534 → ∀ G G', Lift G G' → v074912.v602443 G → w604267.w676429 G →
  w058635 G (fun _ => True) → w572940 G'
def w125046 : Prop := w110534 → ∀ G G', Lift G G' → v074912.v602443 G → w195868 G → w604267.w676429 G →
  w572940 G → w091069 G'
def w167865 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w242247 G → Field.w659887 G →
  w189289 G'
def w331877 : Prop := w110534 → ∀ G G', Lift G G' → v074912.v602443 G → w332159 G → w195868 G'
def w675116 : Prop := w110534 → w874488.w919304 → ∀ G G', Lift G G' → v074912.v602443 G → w195868 G →
  w091069 G → w409675 G'
def w637777 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w195868 G → w189289 G → w409675 G →
  (w854806 G → w386600 G') ∧ (w805800 G → w622430 G')
def w610643 : Prop := ∀ G G', Lift G G' → w805659.w797880 G →
  (w386600 G → w910345 G') ∧ (w622430 G → w625251 G')
def w634635 : Prop := w930427 → w394570 → w892421 → w604267.w090592 →
  ∀ G G', Lift G G' → v074912.v602443 G → w910345 G → w052580.w513902 G'

end w439130.w534333
