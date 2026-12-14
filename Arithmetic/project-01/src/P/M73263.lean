import P.M13254
import P.M39456
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open MvPolynomial IntermediateField E291425 Matrix
open w955610 (v343061 v159054)
open w901613.w885523 (w231743 w366016 w219229 Lift w703009 w277387 w854589 w938007 w453472 w028416)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]

def w949109 (f : v838904 κ 2) (q : w704041 κ 2) : Prop := Prime q ∧ w042895 q ∧ ∃ l, 0 < l ∧ q ∣ (f.pow l).pull q
def w440473 (f : v838904 κ 2) (A : w704041 κ 2) : Prop := w042895 A ∧ ∀ E, Prime E → E ∣ A → ∃ q m, w949109 f q ∧ E ∣ (f.pow m).pull q
def w329431 (f : v838904 κ 2) : Prop := ∀ G : w704041 κ 2, G ≠ 0 → ∃ E, Prime E ∧ w440473 f E ∧ ¬ E ∣ G
def w050903 (f : v838904 κ 2) : Prop := ∃ (l m : ℕ) (A : Fin 2 → w704041 κ 2) (ψ : v838904 κ 1), 0 < l ∧ 2 ≤ ψ.d ∧
  (∀ i, (A i).IsHomogeneous m) ∧ LinearIndependent κ A ∧ ∀ i, (f.pow l).pull (A i) = bind₁ A (ψ.F i)
structure v568754 (f : v838904 κ 2) (x : Fin 3 → Ω) (φ : Ω →ₐ[κ] Ω) (u : Ω) : Prop where
  lift : Lift f.F x φ
  alg : IsAlgebraic (adjoin κ (v343061 x)) u
  w568142 : Transcendental κ u
  keep : IsAlgebraic κ⟮u⟯ (φ u)
def up (Ω : Type) [Field Ω] [Algebra κ Ω] (f : v838904 κ 2) : w704041 Ω 2 →ₐ[Ω] w704041 Ω 2 := bind₁ fun i => map (algebraMap κ Ω) (f.F i)
def v251885 (f : v838904 κ 2) (b : ℕ) (q : w704041 Ω 2) : Prop :=
  Prime q ∧ w042895 q ∧ ∀ i, ∃ r, w042895 r ∧ r.totalDegree ≤ b ∧ q ∣ up Ω (f.pow i) r
def v325187 (q : w704041 Ω 2) : Set Ω := {c | ∃ α β, c = q.coeff α / q.coeff β}
def Base (x : Fin 3 → Ω) (u : Ω) (y : Fin 3 → κ) : Prop := ∀ P : MvPolynomial (Option (Fin 3)) κ,
  aeval (fun o => o.elim u x) P = 0 → aeval (fun o => o.elim u fun i => algebraMap κ Ω (y i)) P = 0
structure w682678 (m : ℕ) (ι : Fin 3 → w704041 κ 1) (q : w704041 κ 2) : Prop where
  hom : (∀ i, (ι i).IsHomogeneous m) ∧ q.IsHomogeneous m
  nz : ∀ t, (∀ i, eval t (ι i) = 0) → t = 0
  prime : Prime q
  on : bind₁ ι q = 0
def v749107 (ι : Fin 3 → w704041 κ 1) (t : Fin 2 → Ω) : Fin 3 → Ω := fun i => aeval t (ι i)
abbrev w248617 : Type := Fin 3 ⊕ Fin 2
def w888657 (P : MvPolynomial w248617 κ) (e : ℕ × ℕ) : Prop :=
  P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1)) e
def w430761 (R : Finset (MvPolynomial w248617 κ)) (y : Fin 3 → Ω) (s : Fin 2 → Ω) : Prop := ∀ P ∈ R, aeval (Sum.elim y s) P = 0
structure w129986 (f : v838904 κ 2) (l : ℕ) (ψ : v838904 κ 1) (R : Finset (MvPolynomial w248617 κ)) : Prop where
  pos : 0 < l ∧ 2 ≤ ψ.d
  w921870 : ∀ P ∈ R, ∃ e, w888657 P e
  fwd : ∀ (y : Fin 3 → κ) s, w430761 R y s → w430761 R ((f.pow l).v987712 y) (ψ.v987712 s)
  base : ∀ y : Fin 3 → κ, (∀ s, w430761 R ((f.pow l).v987712 y) s) → ∀ s, w430761 R y s
def w693383 (f : v838904 κ 2) (Y : Set (w248617 → κ)) : Prop := ∀ l ψ R (A : Fin 2 → MvPolynomial w248617 κ) e, w129986 f l ψ R →
  (∀ i, w888657 (A i) e) → (∀ z ∈ Y, w430761 R (z ∘ .inl) fun i => eval z (A i)) →
  (∀ z ∈ Y, ∀ s, w430761 R (z ∘ .inl) s) ∨ ∃ c : Fin 2 → κ, c ≠ 0 ∧ ∀ z ∈ Y, ∑ i, c i * eval z (A i) = 0
def w007618 (Y : Set (w248617 → κ)) : Prop := ∀ G : w704041 κ 2, w042895 G → ∃ z ∈ Y, eval (z ∘ .inl) G ≠ 0
def w355979 (f : v838904 κ 2) (kt : Subfield κ) (Y : Set (w248617 → κ)) : Prop := ∀ A B, w440473 f A → w440473 f B →
  A.totalDegree = B.totalDegree → ∀ z ∈ Y, ∀ z' ∈ Y,
    eval (z ∘ .inl) A * eval (z' ∘ .inl) B / (eval (z ∘ .inl) B * eval (z' ∘ .inl) A) ∈ kt

structure w044580 (f : v838904 κ 2) {P : Type} (p : ℤ → P → Fin 3 → Ω) (φ : ℤ → P → P) (e : ℤ → ℕ) (N : ℤ → Set P → Prop)
    (Z₂ : ℤ → w704041 κ 2 → Set P) : Prop where
  ne : ∀ j a, p j a ≠ 0
  app : ∀ j a, ∃ c : Ω, p (j + 1) (φ j a) = c • f.v987712 (p j a)
  deg : (∀ j, 0 < e j ∧ e j ≤ f.d ^ 2) ∧ ∀ i : ℕ, f.d ^ i ≤ f.d * ∏ l ∈ Finset.range i, e l
  mono : ∀ j s s', s ⊆ s' → N j s' → N j s
  union : ∀ j s s', N j s → N j s' → N j (s ∪ s')
  pre : ∀ j s, N (j + 1) s ↔ N j (φ j ⁻¹' s)
  w373349 : ∀ j s, N j s → N (j + 1) (φ j '' s)
  card : ∀ j, N (j + 1) {a | (φ j ⁻¹' {a}).ncard ≠ e j}
  inj : ∀ j a a', φ j a = φ j a' → (∃ c : Ω, p j a' = c • p j a) → aeval (p j a) f.v511422 ≠ 0 → a = a'
  sub : ∀ j A, ∀ a ∈ Z₂ j A, aeval (p j a) A = 0
  mul : ∀ j A B a, w042895 A → w042895 B →
    (a ∈ Z₂ j (A * B) ↔ a ∈ Z₂ j A ∨ a ∈ Z₂ j B ∨ aeval (p j a) A = 0 ∧ aeval (p j a) B = 0)
  pull : ∀ j, ∃ s, N j s ∧ ∀ A, w042895 A → ∀ a ∉ s, (a ∈ Z₂ j (f.pull A) ↔ φ j a ∈ Z₂ (j + 1) A)
  w073250 : ∀ j (A B : w704041 κ 2), w042895 A → w042895 B → IsRelPrime A B → N j {a | aeval (p j a) A = 0 ∧ aeval (p j a) B = 0}
  sq : ∀ j H, w042895 H → (∀ u, Squarefree ((f.pow u).pull H)) → N j (Z₂ j H)
abbrev w196953 (κ : Type) [Field κ] : Type := FractionRing (w704041 κ 2)
def v099498 (A B : w704041 κ 2) : w196953 κ := algebraMap _ _ A / algebraMap _ _ B
def w669257 (κ : Type) [Field κ] : IntermediateField κ (w196953 κ) := adjoin κ (Set.range fun i : Fin 3 × Fin 3 => v099498 (X i.1) (X i.2))
structure w179820 (f : v838904 κ 2) (T : Set (w704041 κ 2)) (O : IntermediateField κ (w196953 κ)) : Prop where
  lt : O < w669257 κ
  w884758 : ∀ a ∈ w669257 κ, IsAlgebraic O a → a ∈ O
  pull : ∀ A B, v099498 A B ∈ O → v099498 (f.pull A) (f.pull B) ∈ O
  w221899 : ∀ (r m : ℕ) (A : Fin (r + 1) → w704041 κ 2), (∀ i, A i ∈ T ∧ A i ≠ 0 ∧ (A i).IsHomogeneous m) → ∑ i, A i = 0 →
    LinearIndependent κ (fun i : Fin r => A i.succ) → ∀ i, v099498 (A i) (A 0) ∈ O

structure w947295 (f : v838904 κ 2) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → w704041 Ω 1) (q : ℕ → w704041 Ω 2) (φ : ℕ → v838904 Ω 1) : Prop where
  pr : ∀ j, m j ≤ b ∧ w682678 (m j) (ι j) (q j)
  step : ∀ j, ∃ c : Ω, ∀ i, (φ j).pull (ι (j + 1) i) = C c * bind₁ (ι j) (map (algebraMap κ Ω) (f.F i))
def One (f : v838904 κ 2) (ι : Fin 3 → w704041 Ω 1) : Prop := ∀ (l : ℕ) (Z : Finset (w704041 κ 2)), 0 < l → Z.Nonempty →
  (∀ G ∈ Z, w042895 G) → (∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).v987712 y) G = 0) →
  ∀ t t' : Fin 2 → Ω, t ≠ 0 → (∀ G ∈ Z, aeval (v749107 ι t) G = 0 ∧ aeval (v749107 ι t') G = 0) → ∃ c : Ω, t' = c • t
structure w083006 (f : v838904 κ 2) (kt : Subfield κ) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → w704041 κ 1) (q : ℕ → w704041 κ 2)
    (φ : ℕ → v838904 κ 1) (Y : ℕ → Set (w248617 → κ)) : Prop where
  w102136 : w947295 f b m ι q φ
  w350050 : ∀ j i, w231743 kt ((φ j).F i)
  ne : ∀ i j, q i ∣ q j → i = j
  one : ∀ j, One f (ι j)
  w978293 : ∀ j, (∀ z ∈ Y j, z ∘ .inl = v749107 (ι j) (z ∘ .inr)) ∧ ∀ G : w704041 κ 1, w042895 G → ∃ z ∈ Y j, eval (z ∘ .inr) G ≠ 0
  fx : ∀ j, w693383 f (Y j)
structure w892023 (f : v838904 κ 2) (kt : Subfield κ) (w453836 : Subfield Ω) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → w704041 Ω 1)
    (q : ℕ → w704041 Ω 2) (φ : ℕ → v838904 Ω 1) : Prop where
  w102136 : w947295 f b m ι q φ
  w884758 : w366016 w453836
  w350050 : ∀ j i, w231743 w453836 ((φ j).F i)
  w715738 : w703009 kt (Subtype.val : w453836 → Ω)
  gen : ∀ G : w704041 κ 2, q 0 ∣ map (algebraMap κ Ω) G → G = 0
  one : One f (ι 0)
  fx : ∀ l ψ R (M : Matrix (Fin 2) (Fin 2) Ω), w129986 f l ψ R → M.det ≠ 0 → (∀ t, w430761 R (v749107 (ι 0) t) (M *ᵥ t)) → ∀ P ∈ R, P = 0
def comp (φ : ℕ → v838904 Ω 1) : ℕ → v838904 Ω 1
  | 0 => v838904.v122109 Ω 1
  | n + 1 => (comp φ n).v115946 (φ n)
def v599322 (Φ : v838904 Ω 1) : Prop := ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧
  ∀ t ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → Ω)), eval (M *ᵥ t) Φ.v511422 = 0

def v191352 (P : ∀ (κ : Type) [Field κ], v838904 κ 2 → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] (f : v838904 κ 2), 2 ≤ f.d → P κ f
def v011509 (P : ∀ (κ Ω : Type) [Field κ] [Field Ω] [Algebra κ Ω], v838904 κ 2 → Prop) : Prop :=
  ∀ (κ Ω : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω] (f : v838904 κ 2), 2 ≤ f.d → P κ Ω f

def w811773 : Prop := (∀ (κ : Type) [Field κ] [IsAlgClosed κ] (N : ℕ) (f : v838904 κ N), (∀ p, Prime p → ∃ q, Prime q ∧
    (w042895 p → w042895 q) ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a) ∧ ∀ a b, IsRelPrime a b → IsRelPrime (f.pull a) (f.pull b)) ∧
  v011509 fun κ Ω _ _ _ f => ∀ x : Fin 3 → Ω, AlgebraicIndependent κ x → (∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a) →
    ∃ φ : Ω →ₐ[κ] Ω, Function.Bijective φ ∧ ∀ l, Lift (f.pow l).F x (φ ^ l)
def w157879 : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] m (ι : Fin 3 → w704041 κ 1) q, w682678 m ι q →
  (∀ G, w042895 G → (bind₁ ι G = 0 ↔ q ∣ G)) ∧
  (∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (t : Fin 2 → Ω), Transcendental κ (t 0 / t 1) → t 0 / t 1 ∈ adjoin κ (v343061 (v749107 ι t))) ∧
  (∀ ι', w682678 m ι' q → ∃ M : Matrix (Fin 2) (Fin 2) κ, M.det ≠ 0 ∧ ∀ t : Fin 2 → κ, v749107 ι' t = v749107 ι (M *ᵥ t)) ∧
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω], w682678 m (fun i => map (algebraMap κ Ω) (ι i)) (map (algebraMap κ Ω) q)) ∧
  ∀ (f : v838904 κ 2) (φ : v838904 κ 1) (ι' : Fin 3 → w704041 κ 1) m' (c : κ), (∀ i, (ι' i).IsHomogeneous m') → c ≠ 0 →
    (∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i)) → ∀ (t t' : Fin 2 → κ) (a a' : κ), φ.v987712 t' = a • φ.v987712 t →
      v749107 ι t' = a' • v749107 ι t → eval (v749107 ι t) f.v511422 ≠ 0 → ∃ a'' : κ, t' = a'' • t
def w326087 : Prop := v191352 fun _ _ f => ∀ q c, Prime q → q.IsHomogeneous 3 → f.pull q ≠ C c * q ^ f.d
def w378844 : Prop := v191352 fun _ _ f => w440473 f f.v511422 → w329431 f ∨ w050903 f
def w838171 : Prop := v011509 fun κ Ω _ _ _ f => ∀ l (x : Fin 3 → Ω) φ u, 0 < l → v568754 (f.pow l) x φ u → u ∈ adjoin κ (v343061 x) → w050903 f
def w584338 : Prop := v011509 fun κ Ω _ _ _ f => ∀ b (x : Fin 3 → Ω), AlgebraicIndependent κ x →
  ∃ G : w704041 Ω 2, G ≠ 0 ∧ ∀ q, v251885 f b q → eval x q = 0 → q ∣ G
def w158966 : Prop := v011509 fun κ Ω _ _ _ f => ∀ b (x : Fin 3 → Ω), AlgebraicIndependent κ x →
  (∀ q, v251885 f b q → eval x q = 0 → (∀ c ∈ v325187 q, IsAlgebraic (adjoin κ (v343061 x)) c) ∧ v159054 κ (v325187 q) = 1) ∧
  ∀ φ : Ω →ₐ[κ] Ω, (∀ i, φ (x i) = f.v987712 x i) → Function.Bijective φ → ∃ l, 0 < l ∧ ∀ q, v251885 f b q → eval x q = 0 →
    q ∣ up Ω (f.pow l) (map ((φ ^ l : Ω →ₐ[κ] Ω) : Ω →+* Ω) q) ∧ ∀ c ∈ v325187 q, (φ ^ l) c ∈ adjoin κ (v325187 q)
def w116636 : Prop := v011509 fun κ Ω _ _ _ f => ∀ (x : Fin 3 → Ω) φ (q : w704041 Ω 2), Lift f.F x φ → Prime q → w042895 q → eval x q = 0 →
  v159054 κ (v325187 q) = 1 → q ∣ up Ω f (map (φ : Ω →+* Ω) q) → ∀ x', f.v987712 x' = f.v987712 x →
    ∃ σ : Ω ≃ₐ[κ] Ω, σ ∘ x = x' ∧ ∀ c ∈ v325187 q, σ (φ c) = φ c
def w006228 : Prop := v011509 fun κ Ω _ _ _ f => ∀ (x : Fin 3 → Ω) φ u, v568754 f x φ u → ∀ y : Fin 3 → κ, Base x u (f.v987712 y) → Base x u y
def w408497 : Prop := v011509 fun _ Ω _ _ _ f => ∀ l (x : Fin 3 → Ω) φ u, 0 < l → v568754 (f.pow l) x φ u → w329431 f
def w626104 : Prop := v191352 fun κ _ f => ∀ b (E : w704041 κ 2), v251885 f b E → w440473 f E ∨ w329431 f
def w369376 : Prop := v191352 fun κ _ f => ∀ (T : Set (w704041 κ 2)) O E, w179820 f T O → Prime E → w042895 E → ¬ w440473 f E →
  (∀ A n u, A ∣ (∏ i ∈ Finset.range u, (f.pow i).pull E) ^ n → A ∈ T) → w050903 f
def w599536 : Prop := v011509 fun _ Ω _ _ _ f => ∀ (P : Type) (p : ℤ → P → Fin 3 → Ω) φ e N Z₂ E j, w044580 f p φ e N Z₂ → Prime E →
  E ∣ f.v511422 → ¬ w440473 f E → ¬ N j {a | aeval (p j a) E = 0} → ∃ b, v251885 f b E
def w670633 : Prop := v191352 fun _ _ f => ∀ kt Y, w366016 kt → w329431 f → w007618 Y → w355979 f kt Y → w219229 kt f.d f.F ∨ w050903 f
def w649498 : Prop := v011509 fun _ Ω _ _ _ f => ∀ (P : Type) (p : ℤ → P → Fin 3 → Ω) φ e N Z₂ O kt Y, w044580 f p φ e N Z₂ →
  w179820 f {A | ∀ j, N j {a | aeval (p j a) A = 0}} O → w366016 kt → w007618 Y → w355979 f kt Y → w693383 f Y → w219229 kt f.d f.F
def w802107 : Prop := v191352 fun κ _ f => ∀ kt b m ι q φ Y, w366016 kt → w083006 f kt b m ι q φ Y → ∃ (Ω : Type) (_ : Field Ω)
  (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (w453836 : Subfield Ω), ∃ m ι q φ, w892023 f kt w453836 b m ι q φ
def w896348 : Prop := v011509 fun _ Ω _ _ _ f => ∀ kt (w453836 : Subfield Ω) b m ι q φ, w892023 f kt w453836 b m ι q φ → ∃ n, v599322 (comp φ n)
def w259598 : Prop := v011509 fun _ Ω _ _ _ f => ∀ kt (w453836 : Subfield Ω) b m ι q φ n, w366016 kt → w892023 f kt w453836 b m ι q φ →
  v599322 (comp φ n) → w219229 kt f.d f.F

def w140627 : Prop := w811773 → w326087 → w378844
def w439448 : Prop := w811773 → w838171
def w682359 : Prop := w811773 → w584338
def w141020 : Prop := w811773 → w584338 → w158966
def w033876 : Prop := w811773 → w116636 → w006228
def w657582 : Prop := w811773 → w277387 → w006228 → w408497
def w513079 : Prop := w811773 → w158966 → w408497 → w626104
def w001494 : Prop := w811773 → w838171 → w369376
def w757805 : Prop := w811773 → w599536
def w627638 : Prop := w811773 → w938007 → w838171 → w670633
def w335358 : Prop := w378844 → w626104 → w369376 → w599536 → w670633 → w649498
def w240160 : Prop := w157879 → w802107
def w608803 : Prop := w811773 → w157879 → w158966 → w116636 → w896348
def w779884 : Prop := w811773 → w157879 → w158966 → w006228 → w854589 → w028416 → w259598

end
end w901613.w546555
