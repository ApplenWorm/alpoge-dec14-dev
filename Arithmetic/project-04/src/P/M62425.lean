module
public import P.M53531
public import P.M08075
public import P.M07793
public import P.M87487
public import P.M70360
public import P.M00443

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def w862530 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (φ : InfinitePlace E → ℝ),
    ∑ v : InfinitePlace F, (v.mult : ℝ) * φ (v.comap (algebraMap E F)) = finrank E F * ∑ w : InfinitePlace E, (w.mult : ℝ) * φ w

def w603788 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E), x ≠ 0 →
    ∑ᶠ v : FinitePlace F, log (⨆ i, v.val (x i : F)) = finrank E F * ∑ᶠ w : FinitePlace E, log (⨆ i, w.val (x i))

def w371338 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E),
    logHeight (fun i => (x i : F)) = finrank E F * logHeight x

def w280448 : Prop := w862530 → w603788 → w371338

def w563970 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : w247009 F δ) (c : F), c ≠ 0 →
    (∀ e m, c * (f.form e).coeff m ∈ E) → ∃ h : w247009 E δ, ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e

def w387633 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : w247009 F δ) (h : w247009 E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      ∀ x : Fin 2 → E, h.w504043 x ↔ f.w504043 (fun i => (x i : F))

def w289624 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : w247009 F δ) (h : w247009 E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      (∀ t : F, f.w504043 ![t, 1] → t ∈ E) → ∀ B, h.w153270 B → f.w153270 B

def w838222 : Prop := w387633 → w933987 → w289624

def w488612 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : w247009 F δ) (c : F)
    (h : w247009 (IntermediateField.adjoin ℚ {t : F | f.w504043 ![t, 1]}) δ),
    w693223 f → c ≠ 0 → (∀ e, (h.form e).map (algebraMap _ F) = C c * f.form e) → h.v645707

def w028867 : Prop := w387633 → w342719 → w371338 → w488612

def w708268 : Prop :=
  w666377 → w694467 → w161289 → w563970 → w289624 → w488612 → v760493

end w439130.w165611
