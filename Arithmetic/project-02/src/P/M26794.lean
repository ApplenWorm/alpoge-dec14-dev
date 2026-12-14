import P.M89478

noncomputable section

namespace w439130.w893729.v010040

open Module NumberField w848704
open scoped Classical

def w066914 (p : ∀ (F : Type) [Field F] [NumberField F] [Algebra F w687479], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra F w687479], p F

section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

def v558972 (l : FinitePlace F) : ℝ := Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)

variable (F) in
def v341924 : ℝ := Real.log |(discr F : ℝ)|

variable (F) in
structure v185051 where
  p : FinitePlace F → ℕ
  π : FinitePlace F → F
  prime : ∀ l, (p l).Prime
  lt : ∀ l : FinitePlace F, l (p l) < 1
  le : ∀ l, Real.log (p l) ≤ v558972 l
  size : ∀ l : FinitePlace F, l (π l) = Real.exp (-v558972 l)
  top : ∀ (l : FinitePlace F) (a : F), l a < 1 → l a ≤ l (π l)

def v185051.w444202 (P : v185051 F) (l : FinitePlace F) : ℝ := Real.log (l (P.π l / P.p l))

variable [Algebra F w687479] [Algebra E w687479]

def w652623 (v : AbsoluteValue w687479 ℝ) (l : FinitePlace F) : Prop :=
  IsNonarchimedean v ∧ ∃ t : ℝ, 0 < t ∧ ∀ a : F, v (up a) = l a ^ t

structure Std (T : Ext E) : Prop where
  inf : ∀ v, ∃ σ : w687479 →+* ℂ, ∀ a, T.inf v a = ‖σ a‖
  fin : ∀ v, IsNonarchimedean (T.fin v)

variable (F) in
structure w098372 (T : Ext E) where
  inf : InfinitePlace E → InfinitePlace F
  fin : FinitePlace E → FinitePlace F
  t : FinitePlace E → ℝ
  pos : ∀ v, 1 ≤ t v
  inf_eq : ∀ v (a : F), T.inf v (up a) = inf v a
  w427449 : ∀ v (a : F), T.fin v (up a) = fin v a ^ t v
  fibre : ∀ l, {v | fin v = l}.Finite
  w372228 : ∀ φ : InfinitePlace F → ℝ,
    finrank ℚ F * ∑ v, v.mult * φ (inf v) = finrank ℚ E * ∑ l, l.mult * φ l
  w424332 : ∀ φ : FinitePlace F → ℝ, (Function.support φ).Finite →
    finrank ℚ F * ∑ᶠ v, t v * φ (fin v) = finrank ℚ E * ∑ᶠ l, φ l

end

def w836612 : Prop := w066914 fun E _ _ _ => ∃ T : Ext E, Std T
def w224429 : Prop := w836612

def v476997 : Prop := w066914 fun F _ _ _ => ∀ v : AbsoluteValue w687479 ℝ, IsNonarchimedean v →
  (∃ n : ℕ, n ≠ 0 ∧ v n < 1) → ∃ l : FinitePlace F, w652623 v l
def w525086 : Prop := v476997

def v375591 : Prop := w066914 fun F _ _ _ => ∀ v (l : FinitePlace F), w652623 v l →
  ∃ v' : AbsoluteValue w687479 ℝ, (∀ a : F, v' (up a) = l a) ∧ ∀ a, v' a ≤ 1 ↔ v a ≤ 1
def w738993 : Prop := v375591

def w712604 : Prop := w066914 fun E _ _ _ =>
  (∀ (T : Ext E) (φ : InfinitePlace E → ℝ) (ψ : FinitePlace E → ℝ), ∃ y : AbsoluteValue w687479 ℝ → ℝ,
    (∀ v, y (T.inf v) = φ v) ∧ ∀ v, y (T.fin v) = ψ v) ∧
  (∀ Z : Finset w687479, ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : Algebra E' w687479),
    w231743 E ≤ w231743 E' ∧ ∀ a ∈ Z, w231743 E' a) ∧
  (∀ a : w687479, (∀ γ : w687479 ≃ₐ[E] w687479, γ a = a) → w231743 E a) ∧ 0 ≤ v341924 E ∧
  ∀ n : ℕ, n ≠ 0 → (Function.support fun v : FinitePlace E => Real.log (v n)).Finite ∧
    ∑ᶠ v : FinitePlace E, Real.log (v n) = -(finrank ℚ E * Real.log n)
def w659582 : Prop := w712604

def w551169 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (φ : InfinitePlace F → ℝ),
    ∑ v : InfinitePlace E, v.mult * φ (v.comap (algebraMap F E)) = finrank F E * ∑ l, l.mult * φ l
def w632442 : Prop := w551169

def w469611 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  ∃ (f : FinitePlace E → FinitePlace F) (t : FinitePlace E → ℕ), (∀ v, 0 < t v) ∧
    (∀ v (a : F), v (algebraMap F E a) = f v a ^ t v) ∧
    ∀ l, ∃ S : Finset (FinitePlace E), (∀ v, v ∈ S ↔ f v = l) ∧ ∑ v ∈ S, t v = finrank F E
def w140674 : Prop := w469611

def w977090 : Prop := w066914 fun F _ _ _ => w066914 fun E _ _ _ => ∀ T : Ext E, w231743 F ≤ w231743 E →
  Nonempty (w098372 F T)
def w815817 : Prop := w551169 → w469611 → w977090

def w083799 : Prop := w066914 fun E _ _ _ => ∀ (ι : Type) [Finite ι] (a : ι → E),
  Height.logHeight a = finrank ℚ E * v319926 fun i => up (a i)
def w271129 : Prop := w551169 → w469611 → w083799

def w206330 : Prop := w066914 fun E _ _ _ => ∀ (T : Ext E) (ι : Type) [Finite ι] (a : ι → w687479),
  (∀ i, w231743 E (a i)) → (a ≠ 0 → (Function.support fun v => Real.log (⨆ i, T.fin v (a i))).Finite ∧
    T.v333875 (fun v => Real.log (⨆ i, v (a i))) = finrank ℚ E * v319926 a) ∧
  (Function.support fun v => Real.log (max 1 (⨆ i, T.fin v (a i)))).Finite ∧
    T.v333875 (fun v => Real.log (max 1 (⨆ i, v (a i)))) = finrank ℚ E * ht a
def w310818 : Prop := w083799 → w206330

def w557574 : Prop := (∀ (ι κ : Type) [Finite ι] [Finite κ] (a : ι → w687479) (a' : κ → w687479),
  (∀ j, a' j = 0 ∨ a' j = 1 ∨ ∃ i, a' j = a i) → 0 ≤ ht a' ∧ ht a' ≤ ht a) ∧
  w066914 fun E _ _ _ => ∀ (ι : Type) [Finite ι] (a : ι → E) (i : ι),
    Height.logHeight₁ (a i) ≤ finrank ℚ E * ht fun i => up (a i)
def w724665 : Prop := w712604 → w083799 → w557574

def w658579 : Prop := ∀ (F : Type) [Field F] [NumberField F], Nonempty (v185051 F)
def w404896 : Prop := w658579

def v816798 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : v185051 F),
  (Function.support P.w444202).Finite ∧ ∑ᶠ l, P.w444202 l ≤ v341924 F
def w991312 : Prop := v816798

def w078946 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∃ ω : Basis (Fin (finrank ℚ F)) ℚ F, ∀ i, IsIntegral ℤ (ω i) ∧
    ∀ v : InfinitePlace F, v (ω i) ≤ Real.exp (C * (v341924 F + 1))
def w159997 : Prop := w078946

def v090508 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (S : Finset (FinitePlace F)) (t : FinitePlace F → F) (Q : ℕ), Q ≠ 0 → (∀ l ∈ S, l (t l) ≤ 1) →
    ∃ z : F, (∀ l : FinitePlace F, l z ≤ 1) ∧ (∀ l ∈ S, l (z - t l) ≤ l Q) ∧
      ∀ v : InfinitePlace F, v z ≤ Q * Real.exp (C * (v341924 F + 1))
def w622455 : Prop := w078946 → v090508

def w689945 : Prop := ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ w066914 fun F _ _ _ => finrank ℚ F ≤ d → ∀ (ι : Type) [Finite ι]
  (S : Finset (FinitePlace F)) (t : FinitePlace F → ι → F) (κ : FinitePlace F → ℝ),
  (∀ l ∈ S, 0 ≤ κ l ∧ ∀ i, l (t l i) ≤ Real.exp (κ l)) → ∃ z : ι → F,
    (∀ l ∈ S, ∀ i, l (z i - t l i) < Real.exp (-κ l)) ∧
      ht (fun i => up (z i)) ≤ C * (∑ l ∈ S, (κ l + v558972 l) + v341924 F + 1)
def w087120 : Prop := w712604 → w083799 → w658579 → v090508 → w689945

def Flat : Prop := w066914 fun F _ _ _ => ∀ v (l : FinitePlace F), w652623 v l → ∀ (ι : Type) [Finite ι]
  (x : ι → w687479), (∀ i, v (x i) ≤ 1) → ∃ (n : ℕ) (β : Fin n → w687479) (z : Fin n → ι → F), LinearIndependent F β ∧
    (∀ j, v (β j) ≤ 1 ∧ ∀ i, l (z j i) ≤ 1) ∧ ∀ i, x i = ∑ j, β j * up (z j i)
def w704903 : Prop := Flat

structure w110534 : Prop where
  ext : w836612
  restrict : v476997
  root : v375591
  plain : w712604
  below : w977090
  rel : w083799
  sum : w206330
  part : w557574
  w473136 : w658579
  w023846 : v816798
  patch : w689945
  flat : Flat

end w439130.w893729.v010040
