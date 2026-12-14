import P.M50963
import P.M32477

noncomputable section

open MvPolynomial NumberField w341306 w675311.w403748 w675311.w335229

namespace w675311.F

def Hom {N : ℕ} {A : Type} [CommRing A] (I : Ideal (v288669 N A)) : Prop := ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I

def w442380 {N : ℕ} {A : Type} [CommRing A] (I P : Ideal (v288669 N A)) : Prop := P.IsPrime ∧ Hom P ∧ I ≤ P ∧ (∃ l, X l ∉ P) ∧
  ∃ (e : ℕ) (a : Fin N → v288669 N A), ∀ l, (a l).IsHomogeneous e ∧ X l ^ e - a l ∈ P ∧ ∀ f ∈ P, v795985 I (a l * f)

def w453841 (Q : ∀ (N _n : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : O) (_ : Ideal (v288669 N K))
    (_ : Ideal (v288669 N O)), Prop) : Prop := ∀ (N n : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (π : O)
  (I : Ideal (v288669 N K)), IsDiscreteValuationRing O → Irreducible π → w755449 n I → v609327 I = I → Hom I →
    w335229.v374654 n (I.comap (map O.subtype)) → Q N n K O π I (I.comap (map O.subtype))

def w688989 : Prop := ∀ (N : ℕ) (k : Type) [Field k] (I : Ideal (v288669 N k)), Hom I → ∃ e, w837952 e I

def w992643 : Prop := w453841 fun N n _ _ O _ _ J => ∀ (q : ℕ) (G : Fin q → v288669 N O), gen G = J →
  w802996 (N - (n + 1)) G

def v265048 : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [IsAlgClosed k] [Fintype J] (G : J → v288669 N k) (x : Fin N → k),
  Hom (gen G) → w802996 c G → w662836 (gen G) (RingHom.id k) x → ∃ P, w442380 (gen G) P

def w895257 : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → v288669 N k) (κ : Fin c → Fin N) (P : Ideal (v288669 N k)),
  P.IsPrime → gen G ≤ P → v015178 G id κ ∉ P → (∀ f ∈ P, ∃ h ∉ P, h * f ∈ gen G) →
    ∀ f : MvPolynomial {i // i ∉ Set.range κ} k, rename Subtype.val f ∈ P → f = 0

def w877269 : Prop := w453841 fun N _ _ _ O π _ J => ∀ P, w442380 (J ⊔ Ideal.span {C π}) P → ∀ m, ∃ j₀, ∀ (f h : v288669 N O) (j : ℕ),
  f.IsHomogeneous m → f ∉ J ⊔ Ideal.span {C π} → h ∉ P → h * f ∈ J ⊔ Ideal.span {C π ^ j} → j ≤ j₀

def w078010 : Prop := w453841 fun _ _ _ _ _ π _ J => ∀ P, w442380 (J ⊔ Ideal.span {C π}) P → P = v609327 (J ⊔ Ideal.span {C π})

def w573230 : Prop := ∀ (N : ℕ) (k k₀ k₁ : Type) [Field k] [Field k₀] [IsAlgClosed k₀] [Field k₁] (φ₀ : k →+* k₀)
  (φ₁ : k →+* k₁) (I : Ideal (v288669 N k)), (I.map (map φ₀)).IsPrime → (I.map (map φ₁)).IsPrime

def v381901 : Prop := w453841 fun _ _ K _ O _ _ J => ∀ [NumberField K] (k : Type) [Field k] (φ : O →+* k),
  (v609327 (J.map (map φ))).IsPrime

def w145915 {N : ℕ} {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (v288669 N K)) (g : GL (Fin N) K) : Prop :=
  (∀ i j, g.val i j ∈ O) ∧ ∀ i l, ∃ (e : ℕ) (f : v288669 N O), f.IsHomogeneous (e + 1) ∧
    X l ^ e * ∑ j, C ((g⁻¹).val i j) * X j - map O.subtype f ∈ I

def v518328 : Prop := w453841 fun _ n _ _ O _ I _ => ∀ g, w145915 O I g → w335229.v374654 n ((move g I).comap (map O.subtype))

def v150027 : Prop := w453841 fun N _ _ _ O π I J => (v609327 (J ⊔ Ideal.span {C π})).IsPrime → ∃ g, w145915 O I g ∧
  ∀ l : Fin N → O, v795985 ((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}) (∑ i, C (l i) * X i) → ∀ i, π ∣ l i

def w818322 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S) (I : Ideal (v288669 N K)), w755449 n I →
  (∀ f, f ∈ I ↔ v795985 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) → w774226 n S I →
    ∀ v ∉ S, w856574 n (v.valuation K).valuationSubring I

structure w345249 : Prop extends v119115 where
  w727006 : W.v602443
  w300677 : W.w215908
  proper : D.v774258
  summand : D.w992467

structure w992703 : Prop where
  w450864 : w345249 → w688989
  w335694 : w345249 → w992643
  split : w345249 → v265048
  w713959 : w345249 → w895257
  w374107 : w345249 → w992643 → w895257 → w877269
  w842031 : w345249 → w688989 → w877269 → w078010
  w132631 : w345249 → w573230
  connected : w345249 → w992643 → v265048 → w078010 → w573230 → v381901
  transfer : w345249 → v518328
  maximal : w345249 → w877269 → v150027
  natural : w345249 → v381901 → v518328 → v150027 → w818322

theorem w269337 (o : w345249) (q : w992703) : w818322 :=
  have w064880 := q.w450864 o
  have w691167 := q.w335694 o
  have w027095 := q.split o
  have w130763 := q.w713959 o
  have w675515 := q.w374107 o w691167 w130763
  have w060429 := q.w842031 o w064880 w675515
  have w607690 := q.w132631 o
  have w296553 := q.connected o w691167 w027095 w060429 w607690
  have w553033 := q.transfer o
  have w627356 := q.maximal o w675515
  have w766579 := q.natural o w296553 w553033 w627356
  w766579

theorem w927771 (l : W.v602443) (h : w818322) {a b : ℕ} {c : ℕ → ℕ → ℕ → ℕ} (w : w403748.v804745 a b c) :
    w335229.v804745 a b c := fun N n d K _ _ S =>
  (w N n d K S).imp fun _ t => ⟨t.1, t.2.1, fun I m ln g => t.2.2 I m ln (h N n d K S I ((l N n K I).1 d a b m).1 m.cut g)⟩

theorem w846923 (l : W.v602443) (h : w818322) : (w403748.v502029 → w335229.v502029) ∧ (w403748.w695740 → w335229.w695740) ∧
    (w965656.w374723 → w335229.w206673) :=
  ⟨Exists.imp fun _ t => ⟨t.1, fun a ha => w927771 l h (t.2 a ha)⟩,
    Exists.imp fun _ t => ⟨t.1, fun a b ha hb => w927771 l h (t.2 a b ha hb)⟩,
    Exists.imp fun _ t => ⟨t.1, fun N n d K _ _ S κ e =>
      ⟨fun I i g => (t.2 N n d K S κ e).1 I ⟨i.1, i.2.1, i.2.2, h N n d K S I i.1 i.2.1 g⟩, (t.2 N n d K S κ e).2.imp
        fun _ u => ⟨u.1, fun I i g => u.2 I ⟨i.1, i.2.1, i.2.2, h N n d K S I i.1 i.2.1 g⟩⟩⟩⟩⟩

end w675311.F
