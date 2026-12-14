import P.M60296
import P.M57935
import P.M43994
import P.M07877
import P.M49435
import P.M43443

set_option autoImplicit false
noncomputable section
namespace w259781
open IntermediateField E291425 w955610 w803620 GT Set NumberField Module Height
open Real (log posLog)
section w395860
variable {k E F : Type} [Field k] [Field E] [Algebra k E] [Field F]
def w875754 (v : w877358 k E) (ζ : E) : Prop := v.v121985 ζ < 0 ∧ ∀ v' : w877358 k E, v' ≠ v → v'.w961495 ζ 0
variable (k) in
def v574918 (t ω : E) (d : ℕ) : Prop := ∀ v : w877358 k E, v.w961495 ω (d * min (v.v121985 t) 0)
def lam (ζ : w877358 k E → E) (p : E → F) (w : AbsoluteValue F ℝ) (v : w877358 k E) : ℝ := posLog (w (p (ζ v))) / (-v.v121985 (ζ v) : ℤ)
def w384056 [NumberField F] (ζ : w877358 k E → E) (p : E → F) (v : w877358 k E) : ℝ := logHeight₁ (p (ζ v)) / (-v.v121985 (ζ v) : ℤ)
open Classical in
def v807956 {σ : Type} (j : E) (u : σ → E) (v : w877358 k E) : ℤ := -v.v121985 j - if ∃ i, v.v121985 (u i) ≠ 0 then 1 else 0
def w584844 {B σ : Type} [NumberField F] (p : E → F) (j : B → E) (u : B → σ → E) (a : InfinitePlace F → B) (b : FinitePlace F → B) : ℝ :=
  w473002 (fun w => log (w225675 w)) (p ∘ j) (fun β i => p (u β i)) a b
variable (k E)
def w623087 (q : ∀ (F : Type) [Field F], (E → F) → AbsoluteValue F ℝ → ℝ → ℝ → Prop) : Prop := ∃ (G : Finset E) (T : Finset k) (C : ℕ),
  ∀ (F : Type) [Field F] (p : E → F) (w : AbsoluteValue F ℝ), w300491 ℤ G p → (IsNonarchimedean w ∨ w 2 = 2) →
    q F p w C (C * (posLog (w 2) + ∑ c ∈ T, posLog (w (p (algebraMap k E c)))))
def w518530 (q : ∀ (F : Type) [Field F] [NumberField F], (E → F) → ℝ → Prop) : Prop := ∃ (G : Finset E) (T : Finset k) (C : ℕ),
  ∀ (F : Type) [Field F] [NumberField F] (p : E → F), w300491 ℤ G p → q F p (C * (finrank ℚ F + ∑ c ∈ T, logHeight₁ (p (algebraMap k E c))))
end w395860
def w625077 (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], Prop) : Prop :=
  ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [w030724 k E], q k E
def w817750 (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], E → Prop) : Prop := w625077 fun k E _ _ _ => ∀ t : E, Transcendental k t → q k E t
def w656009 (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] (q : ℕ → ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (R → E) → ℕ → Prop) : Prop :=
  ∃ (G : Finset R) (T : Finset Ω) (C : ℕ), w625077 fun k E _ _ _ => ∀ p : R → E, w300491 ℤ G p → q C k E p (∑ c ∈ T, v957260 k (p (algebraMap Ω R c)))

def w202058 : Prop := w817750 fun k E _ _ _ t => ∀ (ω : Fin (v957260 k t) → E) (d : Fin (v957260 k t) → ℕ), LinearIndependent k⟮t⟯ ω → (∀ j, v574918 k t (ω j) (d j)) →
  ∀ D : w877358 k E →₀ ℕ, ∃ f : Fin (D.degree + v957260 k t - ∑ j, d j) → E, LinearIndependent k f ∧ ∀ i (v : w877358 k E), v.w961495 (f i) (-D v)
def w624149 : Prop := w625077 fun k E _ _ _ => (∀ D : w877358 k E →₀ ℕ, (∃ f : Fin (D.degree + 1 - w236986 k E) → E, LinearIndependent k f ∧ ∀ i (v : w877358 k E), v.w961495 (f i) (-D v)) ∧
    (∀ n (f : Fin n → E), LinearIndependent k f → (∀ i (v : w877358 k E), v.w961495 (f i) (-D v)) → n ≤ D.degree + 1) ∧
    ∀ D' : w877358 k E →₀ ℕ, w236986 k E + D'.degree ≤ D.degree → ∃ f ≠ (0 : E), ∀ v : w877358 k E, v.w961495 f (D' v - D v)) ∧
  (∀ v : w877358 k E, ∃ ζ, w875754 v ζ ∧ v957260 k ζ ≤ w236986 k E + 1) ∧ ∀ t : E, Transcendental k t → ∀ (ω : Fin (v957260 k t) → E) (d : Fin (v957260 k t) → ℕ),
    LinearIndependent k⟮t⟯ ω → (∀ j, v574918 k t (ω j) (d j)) → w236986 k E + v957260 k t ≤ ∑ j, d j + 1
def w883958 : Prop := w817750 fun k E _ _ _ t => ∃ (ω : Fin (v957260 k t) → E) (d : Fin (v957260 k t) → ℕ), LinearIndependent k⟮t⟯ ω ∧ (∀ j, v574918 k t (ω j) (d j)) ∧
  ∑ j, d j + 1 ≤ w236986 k E + v957260 k t ∧ ∀ r f, v574918 k t f r → ∃ c : Fin (v957260 k t) → Polynomial k, f = ∑ j, Polynomial.aeval t (c j) * ω j ∧ ∀ j, c j ≠ 0 → (c j).natDegree + d j ≤ r
def w564082 : Prop := w817750 fun k E _ _ _ t => ∀ a d, v574918 k t a d → ∃ τ : Polynomial k, τ.natDegree ≤ d ∧ (Algebra.trace k⟮t⟯ E a : E) = Polynomial.aeval t τ
def w933428 : Prop := w625077 fun k E _ _ _ => ∀ S : Finset (w877358 k E), 2 * w236986 k E + S.card ≤ 2 → ∃ (E' : Type) (_ : Field E') (_ : Algebra k E') (_ : w030724 k E')
  (φ : E →ₐ[k] E') (S' : Finset (w877358 k E')), v857391 φ = 2 ∧ 2 * w236986 k E' + S'.card ≤ 2 ∧ ∀ v ∈ S, ∀ w : w877358 k E', (∀ u, v.w961495 u 0 → w.w961495 (φ u) 0) → w ∈ S'
def w802107 : Prop := w625077 fun k E _ _ _ => w344779 k E = 2 - 2 * w236986 k E

def w299484 : Prop := w625077 fun k E _ _ _ => ∀ (Y : Finset E) (a : E), (∀ v : w877358 k E, (∀ y ∈ Y, v.w961495 y 0) → v.w961495 a 0) →
  w623087 k E fun _ _ p w C e => posLog (w (p a)) ≤ C * ∑ y ∈ Y, posLog (w (p y)) + e
def w464237 (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (w877358 k E → E) → Prop) : Prop := w625077 fun k E _ _ _ => ∀ ζ, (∀ v, w875754 v (ζ v)) → q k E ζ
def w025473 : Prop := w464237 fun k E _ _ _ ζ => ∀ (S : Finset (w877358 k E)) (Y : Finset E), (∀ f ∈ Y, f ≠ 0 ∧ ∀ v ∉ S, v.v121985 f = 0) → w623087 k E fun _ _ p w _ e =>
  (∀ f ∈ Y, p f ≠ 0 ∧ |log (w (p f)) + ∑ v ∈ S, v.v121985 f * lam ζ p w v| ≤ e) ∧ ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → min (lam ζ p w v) (lam ζ p w v') ≤ e
def w825833 : Prop := w464237 fun k E _ _ _ ζ => ∀ (v₀ v : w877358 k E) (y : E), ∀ δ > (0 : ℝ), w518530 k E fun _ _ _ p e =>
  |w384056 ζ p v - w384056 ζ p v₀| ≤ δ * w384056 ζ p v₀ + e ∧ |logHeight₁ (p y) - v957260 k y * w384056 ζ p v₀| ≤ δ * w384056 ζ p v₀ + e
def w832185 : Prop := w464237 fun k E _ _ _ ζ => ∀ (B σ : Type) [Fintype B] [Fintype σ] (j : B → E) (u : B → σ → E) (b : w877358 k E → B) (S : Finset (w877358 k E)),
  (∀ β, j β ≠ 0 ∧ (∀ i, u β i ≠ 0) ∧ ∀ v ∉ S, v.v121985 (j β) = 0 ∧ ∀ i, v.v121985 (u β i) = 0) → w518530 k E fun _ _ _ p e =>
    ∃ a b', ∑ v ∈ S, v807956 (j (b v)) (u (b v)) v * w384056 ζ p v ≤ w584844 p j u a b' + e
def w655437 : Prop := ∀ (F₀ : Type) [Field F₀] [NumberField F₀] (n : ℕ) (M : ℝ), 0 < n → ∃ C : ℝ, ∀ (A : Type) [CommRing A] [Algebra F₀ A] (ω : Basis (Fin n) F₀ A) (r : Fin n → ℝ),
  (∀ i, IsIntegral ℤ (ω i) ∧ 1 ≤ r i) → Algebra.discr F₀ ω ≠ 0 → (∀ (s : F₀ →+* ℂ) i j, ‖s (Algebra.trace F₀ A (ω i * ω j))‖ ≤ M * (r i * r j)) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F₀ F) (_ : A →ₐ[F₀] F), finrank F₀ F ≤ n ∧
      n * log |(discr F : ℝ)| ≤ finrank ℚ F * (2 * ∑ i, log (r i) + C)
def w188430 : Prop := w817750 fun k E _ _ _ t => ∀ (G : Finset E) (T : Finset k), ∃ C b₀ : ℕ, ∀ b ≥ b₀, ∃ (F : Type) (_ : Field F) (_ : NumberField F) (p : E → F),
  w300491 ℤ G p ∧ p t = b ∧ finrank ℚ F ≤ C ∧ (∀ c ∈ T, logHeight₁ (p (algebraMap k E c)) ≤ C) ∧
    v957260 k t * log |(discr F : ℝ)| ≤ finrank ℚ F * (2 * (w236986 k E + v957260 k t - 1 : ℕ) * log b + C)
def w975152 : Prop := w625077 fun k E _ _ _ => ∀ (B σ ι : Type) [Fintype B] [Fintype σ] [Fintype ι] (j : B → E) (u : B → σ → E) (y : ι → E) (e : ι → ℝ) (C : ℕ) (c : ℕ → ℝ)
  (G : Finset E), (∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) → (∀ (F : Type) [Field F] [NumberField F] (p : E → F), w300491 ℤ G p → ∀ a b,
    w584844 p j u a b ≤ ∑ i, e i * logHeight₁ (p (y i)) + c (finrank ℚ F) + C * log |(discr F : ℝ)|) →
  ∀ b : w877358 k E → B, (∑ᶠ v, v807956 (j (b v)) (u (b v)) v : ℤ) ≤ ∑ i, e i * v957260 k (y i) + 4 * C * w236986 k E

def w317678 (q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] (n : ℕ), (Fin n → R) → (Fin n → Derivation Ω R R) → Prop) : Prop :=
  w046856 fun Ω R _ _ _ => ∀ n z D, w067722 z D → q Ω R n z D
def w667959 : Prop := w317678 fun Ω R _ _ _ n z D => ∀ (B : Type) [Fintype B] (u : B → Fin n → R), (∀ β, w527511 D (u β) ≠ 0) → ∀ ε > (0 : ℝ),
  ∃ (G : Finset R) (T : Finset Ω) (C : ℕ) (c : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (p : R → F), w300491 ℤ G p → ∀ a b,
    w584844 p (fun β => w527511 D (u β)) u a b ≤ ε * ∑ i, (logHeight₁ (p (z i)) + ∑ β, logHeight₁ (p (u β i))) +
      C * ∑ t ∈ T, logHeight₁ (p (algebraMap Ω R t)) + c (finrank ℚ F) + C * log |(discr F : ℝ)|
def w339021 : Prop := w046856 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (s : ι → R) (y : R), IsAlgebraic (adjoin Ω (range s)) y →
  w656009 Ω R fun C k _ _ _ _ p h => v957260 k (p y) ≤ C * (∑ i, v957260 k (p (s i)) + h)
def w743580 : Prop := w317678 fun Ω R _ _ _ n z D => ∀ (B : Type) [Fintype B] (u : B → Fin n → R), (∀ β, w527511 D (u β) ≠ 0) → ∀ ε > (0 : ℝ), w656009 Ω R fun C k E _ _ _ p h =>
  ∀ b : w877358 k E → B, (∑ᶠ v, v807956 (p (w527511 D (u (b v)))) (p ∘ u (b v)) v : ℤ) ≤ ε * ∑ i, v957260 k (p (z i)) + C * (w236986 k E + h)
def w592593 : Prop := ∀ (R E : Type) [Field R] [Field E] (G : Finset R) (p : R → E) (V : ValuationSubring E), w300491 ℤ G p → ∃ O : ValuationSubring R,
  ∀ a ∈ Algebra.adjoin ℤ (G : Set R), ∀ a' ∈ Algebra.adjoin ℤ (G : Set R), p a' ≠ 0 → (O.valuation a ≤ O.valuation a' ↔ V.valuation (p a) ≤ V.valuation (p a'))
def w162231 : Prop := w046856 fun Ω R _ _ _ => (∀ (A : Type) (q : A → ValuationSubring R → Prop), (∀ a, ∃ Y : Finset R, ∀ O O', (∀ y ∈ Y, y ∈ O ↔ y ∈ O') → q a O → q a O') →
    (∀ O, Over Ω O → ∃ a, q a O) → ∃ (U : Finset A) (T : Finset Ω), ∀ O, (∀ c ∈ T, algebraMap Ω R c ∈ O) → ∃ a ∈ U, q a O) ∧
  ∀ (ι : Type) [Fintype ι] (y : ι → R) (f : R), (∀ O, Over Ω O → O.valuation f ≤ w874281 O y) →
    ∃ T : Finset Ω, ∀ O : ValuationSubring R, O.valuation f ≤ w803620.ht (fun c : T => algebraMap Ω R c) O * w874281 O y
def w398483 : Prop := w317678 fun Ω R _ _ _ _ _ D => ∀ m > 0, ∀ (ι : Type) [Fintype ι] (s : ι → R) c g, w161820 D m (fun O => w803620.ht s O ^ c) g →
  ∀ O, Over Ω O → (∀ i, s i ∈ O) → w588642 D O m g 1
def w095298 (q : ∀ (Ω R ι α : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] [Fintype α] (n : ℕ), (Fin n → R) → (Fin n → Derivation Ω R R) → Set ι → (ι → R) → ι →
    ℕ → (α → R) → Prop) : Prop := w317678 fun Ω R _ _ _ n z D => ∀ (ι α : Type) [Fintype ι] [Fintype α] J x j₀, j₀ ∈ J → x j₀ ≠ 0 → ∀ m > 0, ∀ a ≠ 0, q Ω R ι α n z D J x j₀ m a
def w815774 : Prop := w095298 fun Ω R _ _ _ _ _ _ _ n _ D J x j₀ m a => ∀ f, v795747 D J x m a f → ∀ A > 0, ∀ O, Over Ω O → ∃ u : Fin n → R, w527511 D u ≠ 0 ∧
  (w932892 J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧ O.valuation (f ^ A * x j₀) ≤ (w874281 O a * O.valuation (w527511 D u) ^ m) ^ A * w874281 O x
def w003348 : Prop := w095298 fun Ω R _ _ _ _ _ _ _ _ z D J x _ m a => ∀ s (f : Fin s → R), (∀ i, v795747 D J x m a (f i)) → ∀ ε > (0 : ℝ), w656009 Ω R fun C k E _ _ _ p h =>
  (E291425.ht k (p ∘ f) : ℝ) ≤ m * v655071 k J (p ∘ x) + E291425.ht k (p ∘ a) + ε * (E291425.ht k (p ∘ x) + ∑ i, v957260 k (p (z i))) + C * (w236986 k E + h)
def w758318 : Prop := w046856 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → w074876 Ω J x →
  w656009 Ω R fun C k E _ _ _ p h => E291425.ht k (p ∘ x) ≤ (C * (2 * w236986 k E + v655071 k J (p ∘ x) - 2 + h) : ℕ)
def w418981 : Prop := w046856 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (x : ι → R), w074876 Ω univ x ↔ w909576 Ω R
def w867095 : Prop := w339021 → (w003348 → w487073) ∧ (w758318 → w610495)
def w460411 : Prop := w456900 → w128749 → w418981 → w758318 → w772194
def w942839 : Prop := w846000 → w487073 → v794786
end w259781
