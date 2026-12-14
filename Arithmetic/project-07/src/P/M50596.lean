module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w519749
open MvPolynomial w439130.v648205.w626428
open scoped Polynomial

def w519749 : Prop := ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
  Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
    f.totalDegree = 2 ∧ ¬ Irrational α

def w165602 (α : ℝ) : Set (ℚ × ℚ) := {z | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1}

def w721864 (f : w260135) (α : ℝ) : Prop :=
  0 < α ∧ Set.BijOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ w165602 α} (Set.range (Nat.cast : ℕ → ℚ))

def w470296 : Prop := ∀ (f : w260135) (q : ℚ), 0 < q → 3 ≤ f.totalDegree → w731249 f (w165602 q) ∨ w733592 f (w165602 q)

def w881802 : Prop := v652689 → v690086 → w470296

def w501367 : Prop := ∀ (f : w260135) (a : ℝ), 3 ≤ f.totalDegree → 0 < a → v490912 f 1 f.totalDegree a = 0 →
  w518530 (w447486 1 a) (w731249 f)

def w915954 : Prop := w501375 → w501367

def v977017 : Prop := ∀ (f : w260135) (a : ℝ), 3 ≤ f.totalDegree → 0 < a → Irrational a → w518530 (w447486 1 a) (w731249 f) ∨ v820467 f

def w054365 : Prop := w501367 → w558872 → w597018 → w375132 → w790625 → w180748 → v977017

def w752995 : Prop := ∀ (f : w260135) (α : ℝ), w721864 f α → 3 ≤ f.totalDegree → w731249 f (w165602 α)

def w793228 : Prop := w415724 → w470296 → v977017 → w869498 → w665932 → w896614 → w752995

def w116075 : Prop := ∀ (f : w260135) (α : ℝ), w721864 f α → w731249 f (w165602 α) → ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ),
  ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ w165602 α ∧ val f z = n ∧
    (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def w943111 : Prop := w048710 → w116075

def w148872 : Prop := ∀ (f : w260135) (α : ℝ), w721864 f α → f.totalDegree ≤ 2

def w350709 : Prop := w576023 → w752995 → w116075 → w148872

def v935882 : Prop := ∀ (f : w260135) (α : ℝ), w721864 f α → f.totalDegree ≤ 2 → ∃ c p q d e g : ℚ,
  f = C c * (C p * X 0 + C q * X 1) ^ 2 + C d * X 0 + C e * X 1 + C g

def w234481 : Prop := ∀ α p q : ℝ, 0 < α → 0 < p → 0 < p + q * α → ∃ K : ℝ, ∀ R : ℝ, 1 ≤ R →
  {z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R}.Finite ∧
    |({z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R}.ncard : ℝ) -
      α * R ^ 2 / (2 * p * (p + q * α))| ≤ K * R

def w271827 : Prop := ∀ (f : w260135) (α : ℝ), w721864 f α → f.totalDegree ≤ 2 → f.totalDegree = 2 ∧ ¬ Irrational α

def w137102 : Prop := w869498 → v935882 → w234481 → w271827

def w707102 : Prop := w148872 → w271827 → w519749

structure w836271 : Prop where
  w749808 : w881802
  w470917 : w915954
  w855713 : w054365
  w089073 : w793228
  w470156 : w943111
  w581111 : w350709
  conjugate : v935882
  w025488 : w234481
  w230542 : w137102
  w825190 : w707102

theorem w836271.top (n : w836271) (h : w626428.w836271) (J : w141201) (K : w227225) : w519749 := by
  have c := h.w063380 J
  have d := h.w229679 h.w351737
  have a := h.w474006 h.w351737
  have g := h.w923725 c h.w972646 h.w419272 d
  have w415444 := h.w603045 c h.w972646 d h.w088000
  have w302158 := h.w317822 c h.w972646 h.w088000 (h.w417308 c) h.w490235
  have t := h.w131146 h.w956456 h.transport h.w990157 h.w536905 h.w576438 g
    (h.w576548 c h.w972646 h.w419272 d h.w402671 h.w812503) w415444 h.w865985 w302158 h.w649585
  have s := h.w039692 h.w956456 h.transport (h.w942306 h.w351737) t
    (h.w014413 h.w956456 h.transport h.w896313) h.w990157 h.w536905 h.w529921
  have m := h.w742863 h.w956456 a h.w073891 h.transport s
    (h.w078709 h.w956456 (h.w503792 a) h.w073891 h.w226569 s)
  have o := (h.w919885 h.transport).1
  exact n.w825190 (n.w581111 h.w971852 (n.w089073 h.w956456 (n.w749808 h.transport m)
    (n.w855713 (n.w470917 h.w351737) h.w576438 g w415444 h.w865985 w302158) o
    (h.w848976 h.w419272 h.w967193 (h.w007950 h.w239582)) h.w266775)
    (n.w470156 (h.w377090 K h.w419272 h.parameter h.w836093)))
    (n.w230542 o n.conjugate n.w025488)

end w439130.v648205.w519749
