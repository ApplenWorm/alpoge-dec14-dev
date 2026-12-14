import P.M02834
import P.M37035

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial NumberField Height Module Real w439130.V.w618655 w374723 v746865

def w523590.v113175 {n : ℕ} (X : w523590 n) {E : Type} [Field E] (val : X.K → E) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] (ρ : E →+* L) (x : L), w854558 s (ρ ∘ val ∘ X.τ) x → ∃ a, w854558 s X.τ a ∧ ρ (val a) = x

namespace System
variable (Q : System) {n : ℕ} (X : w523590 n)

def w131981 (s : ℕ) (x : Fin Q.N → X.K) : Prop := Q.v074912 s ∧ w678714 s X.τ ∧ Q.v107955 X s x ∧ ∀ z ∈ Q.w382262 x,
  X.w889322 s z.2 ∧ ∀ p ∈ Q.w739387, ∃ a, w854558 s X.τ a ∧ a ^ Q.wt p = z.2 p

def w884518 (x : Fin Q.N → X.K) (s m j L : ℕ) (f : X.K) : Prop := ∀ p, ∀ a ≠ (0 : X.K), Q.pow x p ≠ 0 →
  w854558 s X.τ a → (∀ (r : ℕ) (t : Fin r → X.K), X.w889322 s t → (∀ O, w032380 O t → Q.w098372 x O a) →
    X.w611105 t m (Q.pow x p ^ L * a ^ j * f)) ∧ ∀ z ∈ Q.w382262 x, ∀ l, aeval (Q.v563462 a⁻¹ z.2) (Q.δ z.1 l) ≠ 0 →
      ∃ (Y : w523590 n) (ι : Y.K →+* X.K) (x' z' : Fin Q.N → Y.K) (b : Y.K), Q.w028488 ι x a z l x' z' ∧
        gen (Fin.append x' z') = ⊤ ∧ ι b = Q.pow x p ^ L * a ^ j * f ∧
          Y.w455119 (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') m b

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def w633073 (x : Fin Q.N → F) (x' : Fin Q.N → E) : Prop := Q.w884527 x' ∧ Q.v149832 x' ∧
  ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁) (_ : Algebra E E₁) (_ : IsScalarTower F E E₁)
    (_ : IsGalois F E₁) (ν : E₁), ν ≠ 0 ∧ algebraMap F E₁ ∘ x = Q.v563462 ν (algebraMap E E₁ ∘ x')

variable (F) in
def w966096 (x : Fin Q.N → E) (v : FinitePlace E) : Prop := ∃ z ∈ Q.w382262 x, ∃ p ∈ Q.w739387, z.2 p ≠ 0 ∧
  ∀ a, a ^ Q.wt p = z.2 p → (∀ p', v (Q.v563462 a⁻¹ z.2 p') ≤ 1) ∧ (∃ l, v (aeval (Q.v563462 a⁻¹ z.2) (Q.δ z.1 l)) = 1) ∧
    w741585 F v (Set.range (Fin.append (Q.v563462 a⁻¹ x) (Q.v563462 a⁻¹ z.2)))

def w635590 (x : Fin Q.N → E) (h : ℝ) : Prop := ∃ (a : InfinitePlace E → E) (b : FinitePlace E → E),
  (∀ v, Q.w652623 x v.1 (a v)) ∧ (∀ v, Q.w652623 x v.1 (b v)) ∧ {v : FinitePlace E | v (b v) ≠ 1}.Finite ∧
    ∑ v : InfinitePlace E, v.mult * log (v (a v)) + ∑ᶠ v : FinitePlace E, log (v (b v)) ≤ h

end System

def w246501 : Prop := ∀ (Q : System) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (x : Fin Q.N → F) (x' : Fin Q.N → E) (S : Set (FinitePlace F)), Q.v602443 → Q.w633073 x x' → Q.w085875 x S →
    ∀ v ∉ v834982 E S, v (Q.W : E) = 1 → Q.w966096 F x' v

def w681570 : Prop := ∀ (Q : System) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (x : Fin Q.N → F) (x' : Fin Q.N → E) (h : ℝ), Q.v602443 → Q.w633073 x x' → Q.w635590 x' (finrank F E * h) →
    ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁), Q.w635590 (algebraMap F E₁ ∘ x) (finrank F E₁ * h)

def w758628 : Prop := ∀ (n : ℕ) (K E : Type) [Field K] [CharZero K] [Field E] [CharZero E] [IsAlgClosed E]
  (τ : Fin n → K) (t : Fin n → E), AlgebraicIndependent ℚ τ → ∃ z : w267866 K E, (∀ l, τ l ∈ z.A ∧ z.val (τ l) = t l) ∧
    ∀ e, ¬ w536890 e t → ∀ f, w854558 e τ f → f ∈ z.A

variable (G G' : ℕ → ℕ)

def w556898 : Prop := ∀ (g N : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin N → F), N ≤ g →
  ∃ (s n : ℕ) (T : Fin n → Fin N), g ≤ s ∧ n ≤ N ∧ G^[99] s ≤ G' g ∧ ¬ w536890 (G^[99] s) (y ∘ T) ∧
    ∀ p, w854558 s (y ∘ T) (y p)

def w286863 : Prop := ∀ (s e n : ℕ) (F : Type) [Field F] [NumberField F] (t : Fin n → F), n < s → s ≤ e →
  ¬ w536890 (G e) t → ∃ (X : w523590 n) (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (z : w267866 X.K E),
    IsGalois F E ∧ finrank F E ≤ G s ∧ X.Over z F (G s) ∧ X.w597018 z e ∧ z.val ∘ X.τ = algebraMap F E ∘ t ∧
      X.v113175 id s ∧ X.v113175 z.val s

def w080735 : Prop := ∀ (s n : ℕ) (Q : System) (L : Type) [Field L] [CharZero L] (t : Fin n → L) (x : Fin Q.N → L),
  Q.v074912 s → Q.v602443 → n ≤ s → Q.w884527 x → (∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, v992012 s P ∧
    aeval (fun o : Option (Fin n) => o.elim (x p) t) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) t) (pderiv none P) ≠ 0) →
    ∀ S b, Q.w869807 x S b → ∀ l, w854558 (G s) t (b l)

def w627231 : Prop := ∀ s : ℕ, ∃ s₁, s < s₁ ∧ s₁ ≤ G s ∧ ∀ (n : ℕ) (Q : System) (X : w523590 n) (E : Type) [Field E]
  [CharZero E] (z : w267866 X.K E) (x : Fin Q.N → X.K), Q.v074912 s → Q.v602443 → n ≤ s → X.w889322 s x → X.w597018 z (G s) →
  X.v113175 id s₁ → X.v113175 z.val s₁ → Q.w884527 (z.val ∘ x) → Q.w884527 x ∧ Q.v149832 x ∧ Q.v149832 (z.val ∘ x) ∧
    (Q.w382262 x).encard ≤ G s ∧ Q.w382262 (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.w382262 x ∧
      ∀ w ∈ Q.w382262 x, X.w889322 s₁ w.2 ∧ ∀ p ∈ Q.w739387, ∃ a, w854558 s₁ X.τ a ∧ a ^ Q.wt p = w.2 p

def w016441 : Prop := ∀ (s e n : ℕ) (Q : System) (F : Type) [Field F] [NumberField F] (x : Fin Q.N → F)
  (p₀ : Fin Q.N) (T : Fin n → Fin Q.N), Q.v074912 s → Q.v602443 → Q.w884527 x → 0 < Q.wt p₀ → x p₀ ≠ 0 → n ≤ s → s ≤ e →
  (¬ w536890 (G e) fun l => Q.pow x (T l) / Q.pow x p₀) →
  (∀ p, w854558 s (fun l => Q.pow x (T l) / Q.pow x p₀) (Q.pow x p / Q.pow x p₀)) →
  ∃ (X : w523590 n) (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (z : w267866 X.K E) (x' : Fin Q.N → X.K),
    IsGalois F E ∧ finrank F E ≤ G s ∧ X.Over z F (G s) ∧ X.w597018 z e ∧ Q.w131981 X (G s) x' ∧
      Q.w633073 x (z.val ∘ x') ∧ Q.w382262 (z.val ∘ x') = (fun w => (w.1, z.val ∘ w.2)) '' Q.w382262 x'

def w334626 : Prop := ∀ (s n : ℕ) (Q : System) (X : w523590 n) (x : Fin Q.N → X.K) (Γ : Type) [LinearOrder Γ]
  (v : X.K → Γ), Q.v602443 → Q.w131981 X s x → ∃ (a : X.K) (r : ℕ) (c : Fin r → X.K), a ≠ 0 ∧ w854558 s X.τ a ∧
    X.w889322 s c ∧ (X.w889322 (G s) fun i => a / c i) ∧ (∀ i, c i ≠ 0 ∧ v a ≤ v (c i)) ∧
    (∀ O, (w032380 O fun i => a / c i) → Q.w098372 x O a) ∧ ∃ z ∈ Q.w382262 x, ∀ p ∈ Q.w739387, z.2 p = 0 ∨
      ∃ a', w854558 s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v a

def w033513 : Prop := ∀ (s n : ℕ) (Q : System) (X : w523590 n) (x : Fin Q.N → X.K), Q.v602443 → Q.w738162 → Q.w131981 X s x →
  ∃ (m j L : ℕ) (f : X.K), 0 < m ∧ 0 < j ∧ 0 < L ∧ m + j + L ≤ G s ∧ s * m ≤ (s + 1) * j ∧ f ≠ 0 ∧
    w854558 (G s) X.τ f ∧ Q.w884518 X x s m j L f

def w500946 : Prop := ∀ s : ℕ, ∃ s₁, s ≤ s₁ ∧ s₁ ≤ G s ∧ ∀ (s₂ n m j L : ℕ) (Q : System) (X : w523590 n) (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (z : w267866 X.K E) (x : Fin Q.N → X.K) (f : X.K)
  (p : Fin Q.N), Q.v602443 → Q.w131981 X s x → Q.w884518 X x s₁ m j L f → s₁ + j + L ≤ s₂ → f ≠ 0 → w854558 s₂ X.τ f →
  X.w597018 z (G s₂) → Q.w382262 (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.w382262 x → Q.pow x p ≠ 0 →
    (∀ v : InfinitePlace E, ∃ a, w854558 s X.τ a ∧ Q.w652623 (z.val ∘ x) v.1 (z.val a) ∧
      X.w588642 X.w611105 z.val (.inl v) (G s₂) m (Q.pow x p ^ L * a ^ j * f)) ∧ ∀ v : FinitePlace E,
    (∃ a, w854558 s X.τ a ∧ Q.w652623 (z.val ∘ x) v.1 (z.val a) ∧
      X.w588642 X.w611105 z.val (.inr v) (G s₂) m (Q.pow x p ^ L * a ^ j * f)) ∧ (Q.w966096 F (z.val ∘ x) v →
    ∃ a, w854558 s X.τ a ∧ Q.w652623 (z.val ∘ x) v.1 (z.val a) ∧ X.w419391 z F v (G s₂) m (Q.pow x p ^ L * a ^ j * f))

def w717359 : Prop := ∀ (s n : ℕ) (Q : System) (X : w523590 n) (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] [IsGalois F E] (z : w267866 X.K E) (x : Fin Q.N → X.K) (S : Set (FinitePlace F)), Q.v602443 →
  Q.w738162 → Q.w131981 X s x → X.Over z F s → finrank ℚ E ≤ s → X.w597018 z (G s) → S.Finite →
  Q.w382262 (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.w382262 x →
  (∀ v ∉ v834982 E S, v (Q.W : E) = 1 → Q.w966096 F (z.val ∘ x) v) →
    Q.w635590 (z.val ∘ x) (finrank F E * ((1 + 1 / (s + 1)) * (w563039 S + log |(discr F : ℝ)|) + G s))

def w158839 : Prop := w920195 → w110070 → v476997 → w091326 → w246501
def w308718 : Prop := w110534 → w920195 → w110070 → v476997 → w681570
def w075858 : Prop := ∀ G, w767388 G → w556898 G (w126701 G)
def w839621 : Prop := V.w850248.w248227 → V.w850248.w469660 → w758628 → ∀ G G', Lift G G' →
  v074912.v602443 G → w242247 G → w189488 G → w286863 G'
def w282919 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w080735 G'
def w489669 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w242247 G → w189488 G → w080735 G → w627231 G'
def w029952 : Prop := w110070 → ∀ G G', Lift G G' → v074912.v602443 G → w189488 G → w286863 G →
  w627231 G → w016441 G'
def w795334 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w334626 G'
def w231483 : Prop := w524718 → w110070 → w382368 → ∀ G G', Lift G G' → v074912.v602443 G → w977956 G →
  w334626 G → w113038 G → w033513 G'
def w216165 : Prop := w524718 → ∀ G G', Lift G G' → v074912.v602443 G → w189488 G → w334626 G → w500946 G'
def w502539 : Prop := w110534 → w920195 → ∀ G G', Lift G G' → v074912.v602443 G → w242247 G → w189488 G →
  w033513 G → w500946 G → w734745 G → w717359 G'
def w691210 : Prop := w920195 → w246501 → w681570 → ∀ G G', w767388 G → w556898 G G' →
  w016441 G → w717359 G → w992774 G'

end w439130.w705092.Cone
