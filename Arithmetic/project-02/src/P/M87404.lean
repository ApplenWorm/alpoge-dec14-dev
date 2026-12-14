module
public import P.M70335
public import P.M90049

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580 w439130.v875870
open w439130.w056610 w439130.w534333 Real

structure v407544 (s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) {F : Type} [Field F] [NumberField F]
    (z : v294081 P.K F) : Prop where
  w630204 : w845992 s (P.x ∘ T) z
  transfer : ∀ A B : Set P.K, (∀ x ∈ A ∪ B, w854558 s (P.x ∘ T) x) →
    (∀ O : ValuationSubring P.K, w032380 O (fun x : A => (x : P.K)) → ∃ b ∈ B, 1 ≤ O.valuation b) →
    ∀ w : w877358 F, (∀ x ∈ A, w.norm (z.val x) ≤ 1) → ∃ b ∈ B, 1 ≤ w.bound N * w.norm (z.val b)
  frames : ∀ (N' : ℕ+) (ℓ : w877358 F → ℝ), ℓ.support.Finite → (∀ w, ∃ u, w012146 s P T u ∧
    ℓ w ≤ log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u) + log (w.bound N')) →
      ∑ᶠ w, ℓ w ≤ 1 / (s + 1) * logHeight (z.val ∘ P.x) + E + 2 * finrank ℚ F * log (N' : ℕ)

variable (a : ℕ) (G : ℕ → ℕ)

def w058635 : Prop := ∀ (g L s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r : ℕ)
  (t : Fin r → P.K) (b : P.K) (u : Fin P.n → P.K), w790775 a P T → w464824 g P T e t b → w012146 g P T u →
  G^[L] g ≤ s → ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F) (w : FinitePlace F), v407544 s N E P T z →
    w877358.bound (.inr w) N = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', w012146 s P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧ (1 ≤ w (z.val b) * w (z.val (P.w965591 u')) ^ e ∨
        exp (L * w877358.w370835 (.inr w)) * w (z.val (P.w965591 u)) ≤ w (z.val (P.w965591 u')))

def w200407 : Prop := ∀ (g s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r n : ℕ)
  (t : Fin r → P.K) (b : Fin n → P.K), w790775 a P T → w911223 g P T e t b → G g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F) (w : w877358 F), v407544 s N E P T z →
    (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u i, w012146 s P T u ∧ z.val (b i) ≠ 0 ∧ z.val (P.w965591 u) ≠ 0 ∧
      1 ≤ w.bound N * (w.norm (z.val (b i)) * w.norm (z.val (P.w965591 u)) ^ e)

def w572940 : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r : ℕ)
  (t : Fin r → P.K) (b : P.K), w790775 a P T → w464824 g P T e t b → G^[j + 1] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F) (w : w877358 F), v407544 s N E P T z →
    (∀ i, w.norm (z.val (t i)) ≤ 1) → ∃ u, w012146 s P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u)) +
        (e + 1) * log (w.bound N) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1)

def w091069 : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ)
  (f : Fin r → P.K), w790775 a P T → w906782 g P T m k f → w798481.w360299 P T →
  (∀ i, w287141 P m k (f i)) → f ≠ 0 → G^[j + 1] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F) (w : w877358 F), v407544 s N E P T z →
    ∃ u, w012146 s P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u) + w921011 P (z.val ∘ P.x) w) +
        (m + 1) * log (w.bound N) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1)

def w195868 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ) (f : Fin r → P.K),
  w790775 a P T → w906782 g P T m k f → w798481.w360299 P T → (∀ i, w854558 (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F), w845992 (G g) (P.x ∘ T) z →
      let c := fun w : w877358 F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def w486196 : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ)
  (f : Fin r → P.K), w790775 a P T → w906782 g P T m k f → w798481.w360299 P T →
  (∀ i, w287141 P m k (f i)) → f ≠ 0 → G^[(j + 1) * G g] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F), v407544 s N E P T z → logHeight (z.val ∘ f) / finrank ℚ F ≤
    m * P.w372658 (z.val ∘ P.x) + (k + 1 / (j + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
      (m * E / finrank ℚ F + (4 * m + 2) * log (N : ℕ) + 1)

def v494048 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K), w790775 a P T →
  w260337 g P T → (∀ i, w854558 g (P.x ∘ T) (f i)) → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F), w845992 (G g) (P.x ∘ T) z →
    logHeight (z.val ∘ P.x) ≤ G g * (finrank ℚ F + logHeight (z.val ∘ f))

def Core (g s : ℕ) : Prop := ∃ G, w733139 (g + 1) G ∧ w195868 (g + 1) G ∧ w486196 (g + 1) G ∧ v494048 (g + 1) G ∧
  G^[(2 * G (G g) + 1) * G g] g ≤ s

def w798252 (s : ℕ → ℕ) (N : ℕ → ℕ+) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), w790775 (g + 1) P T → w260337 g P T → w798481.w360299 P T →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y →
      w536890 (e g (finrank ℚ F)) (y ∘ T) ∨ ∃ z : v294081 P.K F, z.val ∘ P.x = y ∧
        v407544 (s g) (N g) (err g (finrank ℚ F) (log |(discr F : ℝ)|)) P T z

def w841388 : Prop := ∀ a G G', v155653 a G G' → w539101 a G → w058635 a G'
def w252277 : Prop := w110534 → ∀ a G G', v155653 a G G' → w269328 a G → w200407 a G'
def w129071 : Prop := w110534 → ∀ a G G', v155653 a G G' → w200407 a G → w058635 a G → w572940 a G'
def w125046 : Prop := w110534 → ∀ a G G', v155653 a G G' → w195868 a G → w200407 a G → w572940 a G →
  w091069 a G'
def w331877 : Prop := w110534 → ∀ a G G', v155653 a G G' → w195868 a G'
def w438568 : Prop := w110534 → w874488.w919304 → ∀ a G G', v155653 a G G' → w195868 a G →
  w091069 a G → w486196 a G'
def w695735 : Prop := ∀ a G G', v155653 a G G' → v494048 a G'
def w637777 : Prop := w991617 → ∀ s N e err, (∀ g, Core g (s g)) → (∀ g d L, 0 ≤ L → 0 ≤ err g d L) →
  w798252 s N e err → w487073 e fun g m d L => m * err g d L / d + (4 * g + 2) * log (N g : ℕ) + 1
def w610643 : Prop := w991617 → ∀ s N e err, (∀ g, Core g (s g)) → (∀ g d L, 0 ≤ L → 0 ≤ err g d L) →
  w798252 s N e err → w375652 (fun _ P m f => ∀ i, w287141 P m 0 (f i)) s e
    fun g d L => s g * (err g d L / d + log (N g : ℕ) + 1)
def w464641 : Prop := w930427 → w394570 → w892421 → w604267.w090592 →
  ∀ A e err, w375652 (fun _ P m f => ∀ i, w287141 P m 0 (f i)) A e err →
    w670783 (fun g => e ((g + 2) ^ 2)) fun g => err ((g + 2) ^ 2)

end w439130.w777336
