module
public import P.M91314
public import P.M26075

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 NumberField MvPolynomial Module w439130.V.w618655 w439130.V.w052580 w439130.w056610 w439130.w534333

def w502590 (g : ℕ) : ℕ := w719260 8 (10 ^ 25 * (g + 1) ^ 2)

def w452489 (g : ℕ) : ℕ := w719260 8 (10 ^ 27 * (g + 1) ^ 4)

def w386415 (B d : ℕ) (L : ℝ) : ℝ := B * (L / d + (1 + Real.log d) ^ B)

def w670783 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : w475708 k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.v777681),
    let w := w223371 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, w854558 g t (w o)) →
      (∀ i, w913216 g w (f i)) → w736076 k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.w884527 x → x b ≠ 0 →
        (w536890 (e g (finrank ℚ F)) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def w989021 : Prop := w487073 (fun g _ => w502590 g) fun g _ d L => w386415 (w502590 g) d L
def w822014 : Prop := w375652 (fun _ P m f => ∀ i, w287141 P m 0 (f i)) w502590
  (fun g _ => w502590 g) fun g d L => w386415 (w502590 g) d L
def w564861 : Prop :=
  w670783 (fun g _ => w452489 g) fun g d L => w386415 (w452489 g) d L
def w762330 : Prop := w534333.w622430 w502590
def w579327 : Prop := w534333.w625251 w502590
def w074428 : Prop :=
  w670783 (w300917 w452489) fun g d L => w452489 g * (L / d) + w452489 (g + d)

end w439130.w777336
