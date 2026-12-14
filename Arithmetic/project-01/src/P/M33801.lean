import P.M69904
import P.M73450
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter
noncomputable section

def v159054 (κ : Type) {Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (s : Set Ω) : Cardinal := Algebra.trdeg κ (adjoin κ s)

def v343061 {ι Ω : Type} [Field Ω] (y : ι → Ω) : Set Ω := {a | ∃ i j, a = y i / y j}

def w001567 (k : Type) {ι Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (y : ι → Ω) : Ideal (MvPolynomial ι k) :=
  RingHom.ker (aeval y : MvPolynomial ι k →ₐ[k] Ω)

def Over (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) : Prop :=
  ∀ c : k, algebraMap k Ω c ∈ O

def w082618 {k ι Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) (y : ι → Ω)
    (D : Ideal (MvPolynomial ι k)) : Prop :=
  Over k O ∧ (∀ i, y i ∈ O) ∧ ∀ P, P ∈ D ↔ O.valuation (aeval y P) < 1

def w972657 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (E' E : Set Ω) : Prop :=
  ∀ a ∈ E', ∃ b ∈ E, O.valuation a = O.valuation b

def w874281 {ι Ω : Type} [Fintype ι] [Field Ω] (O : ValuationSubring Ω) (y : ι → Ω) : O.ValueGroup :=
  Finset.univ.sup fun i => O.valuation (y i)

def w418408 (s : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((s ∩ Set.Iio n).ncard : ℝ) / n) (hyperfilter ℕ) (nhds 0)

structure w593071 (k : Type) [Field k] where
  n : ℕ
  M : ℕ
  d : ℕ
  two_le : 2 ≤ d
  I : Ideal (MvPolynomial (Fin n ⊕ Fin M) k)
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin n ⊕ Fin M) k ⧸ I)
  indep : ∀ P : MvPolynomial (Fin n) k, rename Sum.inl P ∈ I → P = 0
  integral : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) k), χ.Monic ∧
    χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j)) ∈ I
  F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  pole : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : Fin n ⊕ Fin M → Ω) (O : ValuationSubring Ω), Over k O →
    I ≤ w001567 k y → max 1 (w874281 O fun i => aeval y (F (.inl i))) = max 1 (w874281 O fun i => y (.inl i)) ^ d

namespace w593071
variable {k : Type} [Field k] (S : w593071 k) {Ω : Type} [Field Ω] [Algebra k Ω]

abbrev ι : Type := Fin S.n ⊕ Fin S.M
abbrev R : Type := MvPolynomial S.ι k
def w662836 (y : S.ι → Ω) : Prop := S.I ≤ w001567 k y
def v893965 (y : S.ι → Ω) : Prop := w001567 k y = S.I
def v987712 (y : S.ι → Ω) : S.ι → Ω := fun i => aeval y (S.F i)
def w397363 (y : S.ι → Ω) : IntermediateField k Ω := adjoin k (Set.range y)
def push (D : Ideal S.R) : Ideal S.R := D.comap (bind₁ S.F)
def v445937 (D : Ideal S.R) : Prop := D.IsPrime ∧ S.I ≤ D ∧ Algebra.trdeg k (S.R ⧸ D) + 1 = S.n
def v810589 (C : Set (Ideal S.R)) (D : Ideal S.R) : Prop := ∀ j, ∀ c ∈ C, S.push^[j] c ≠ D
def w767836 (D : Ideal S.R) : Prop := {D' | S.v445937 D' ∧ ∃ j, S.push^[j] D' = D}.Finite
def w733139 : Prop := ∀ (p : ℕ), p.Prime → (p : k) = 0 → ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω), S.v893965 y →
  (adjoin k (Set.range fun i => y (.inl i))).relfinrank (S.w397363 y) * S.d ^ S.n < p
def w305471 (O : ValuationSubring Ω) (l : ℕ) (y : S.ι → Ω) : Set (S.ι → Ω) :=
  {y' | S.w662836 y' ∧ S.v987712^[l] y' = S.v987712^[l] y ∧ ∀ i, O.valuation (y' i - y i) < 1}
def Loc (l : ℕ) (D : Ideal S.R) (e : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (y : S.ι → Ω) (O : ValuationSubring Ω), S.v893965 y → w082618 O y D → (S.w305471 O l y).ncard = e
def w103285 (D : Ideal S.R) : Prop := ¬ S.Loc 1 D 1
def w323147 (y : ℤ → S.ι → Ω) : Prop := (∀ b, S.v893965 (y b)) ∧ ∀ b, S.v987712 (y (b + 1)) = y b
def w384491 (C : Set (Ideal S.R)) (y y' : ℤ → S.ι → Ω) : Prop := ∀ b (O : ValuationSubring Ω) D D', S.v445937 D →
  w082618 O (y b) D → w082618 O (y' b) D' → S.v810589 C D → S.v810589 C D' →
    w972657 O (S.w397363 (y' b)) (S.w397363 (y b)) ∧ w972657 O (S.w397363 (y b)) (S.w397363 (y' b))
def w960669 (y y' : ℤ → S.ι → Ω) : Prop := ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ b (O : ValuationSubring Ω) D D', S.v445937 D →
  w082618 O (y b) D → w082618 O (y' b) D' → S.v810589 C D → S.v810589 C D' → w972657 O (S.w397363 (y' b)) (S.w397363 (y b))
structure v307400 (y y' : ℤ → S.ι → Ω) : Prop where
  w403974 : S.w323147 y
  w798946 : S.w323147 y'
  meet : ∃ a, y a = y' a
  exact : ∃ C : Set (Ideal S.R), C.Finite ∧ S.w384491 C y y'
def w641392 (z : S.ι → k) : Prop := ∀ P ∉ S.I, ∃ (j : ℕ) (z' : S.ι → k), S.w662836 z' ∧ S.v987712^[j] z' = z ∧ eval z' P ≠ 0
end w593071

def Hom {k ι : Type} [Field k] (I : Ideal (MvPolynomial ι k)) : Prop := ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I

structure w911996 (k : Type) [Field k] extends w593071 k where
  pos : 0 < n
  hom : Hom I
  w169362 : ∀ i, (F i).IsHomogeneous d

namespace w911996
variable {k : Type} [Field k] (S : w911996 k)
def v527894 (x : S.ι → k) : Prop := S.w662836 x ∧ ∀ (a b m : ℕ) (P : S.R), 0 < b → P.IsHomogeneous m → P ∉ S.I →
  ∃ j, eval (S.v987712^[a + b * j] x) P ≠ 0
def w731249 : Prop := ∀ x, S.v527894 x → ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → P ∉ S.I →
  {n | eval (S.v987712^[n] x) P = 0}.Finite
end w911996

structure Quot {k : Type} [Field k] (S : w911996 k) where
  T : w911996 k
  b : ℕ
  m : ℕ
  b_pos : 0 < b
  deg : T.d = S.d ^ b
  dim : T.n + m = S.n
  D : Ideal (MvPolynomial (S.ι ⊕ T.ι) k)
  prime : D.IsPrime
  left : D.comap (rename Sum.inl) = S.I
  right : D.comap (rename Sum.inr) = T.I
  scale : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω) (c c' : Ω),
    D ≤ w001567 k (Sum.elim y q) → D ≤ w001567 k (Sum.elim (c • y) (c' • q))
  trdeg : Algebra.trdeg k (MvPolynomial (S.ι ⊕ T.ι) k ⧸ D) = S.n + 1
  step : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω), w001567 k (Sum.elim y q) = D →
    w001567 k (Sum.elim (S.v987712^[b] y) (T.v987712 q)) = D ∧ v343061 q ⊆ adjoin k (v343061 y ∪ v343061 (T.v987712 q))
  w069986 : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (q : T.ι → Ω), S.w662836 y →
    D ≤ w001567 k (Sum.elim (S.v987712^[b] y) q) → ∃ q', D ≤ w001567 k (Sum.elim y q') ∧ T.v987712 q' = q
  fibre : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω), D ≤ w001567 k (Sum.elim y q) → q ≠ 0 →
    v159054 (adjoin k (v343061 q)) (v343061 y) ≤ m

end
end w955610
