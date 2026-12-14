import P.M38038

noncomputable section

namespace w439130.w618655

open MvPolynomial V.w052580 w824234 Encodable
open scoped Classical

def v706319 : Prop := ∀ E : ℕ → List v107705, (∀ N, ∃ x, ∀ i ≤ N, v922859 (E i) x) → ∃ x, ∀ i, v922859 (E i) x

structure w799279 : Prop where
  embed (ι k : Type) [Countable ι] [Field k] [CharZero k] (x : ι → k) : ∃ x' : ι → ℂ, w694117 x x'
  shadow (E : List v107705) (x x' : ℕ → ℂ) : w694117 x x' → v922859 E x → v922859 E x'
  witness (E : List v107705) (x : ℕ → ℂ) : v922859 E x → ∃ y, (∀ c ∈ E, c.val (w392675 x y) = 0) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i)
  free (x x' : ℕ → ℂ) (t t' : ℂ) : w694117 x x' → Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t →
    Transcendental (IntermediateField.adjoin ℚ (Set.range x')) t' → w694117 (v189870 t x) (v189870 t' x')
  relation (x : ℕ → ℂ) (t : ℂ) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t ↔
    ∃ p : v107705, p.val (v189870 t x) = 0 ∧ ∃ t', p.val (v189870 t' x) ≠ 0
  avoid (ι : Type) [Countable ι] (x : ι → ℂ) (Z : Set ℂ) : Z.Countable →
    ∃ t ∉ Z, Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t

def w707785 : Prop := ∀ (E : List v107705) (x : ℕ → ℂ), ¬v922859 E x → ∃ (A : List v107705) (d : v107705),
  (∀ c ∈ A, c.val x = 0) ∧ d.val x ≠ 0 ∧ ∀ x', (∀ c ∈ A, c.val x' = 0) → d.val x' ≠ 0 → ¬v922859 E x'

def w333016 : Prop := ∀ (E : List v107705) (x : ℕ → ℂ), v922859 E x → ∃ (A w r : List v107705) (d : v107705) (n : ℕ),
  (∀ c ∈ A, c.val x = 0) ∧ d.val x ≠ 0 ∧ ∀ x' : ℕ → ℂ, (∀ c ∈ A, c.val x' = 0) → d.val x' ≠ 0 → ∀ θ : ℂ,
    d.val x' * θ ^ (n + 1) + ((List.range (n + 1)).map fun i => (w.getD i []).val x' * θ ^ i).sum = 0 →
      ∀ c ∈ E, c.val (w392675 x' fun i => (r.getD i []).val (v189870 θ x') / d.val x') = 0

def v794786 : Prop := ∀ (α : Type) [Primcodable α] (R : α → (ℕ → ℂ) → Prop), v750849 R →
  v750849 fun a x => ¬R a x

def v587365 : Prop := ∀ (α : Type) [Primcodable α] (S : α × ℕ → (ℕ → ℂ) → Prop), v750849 S →
  (∀ a x, ∃ c, S (a, c) x) → ∃ N : α → ℕ, Computable N ∧ ∀ a x, ∃ c ≤ N a, S (a, c) x

def v084879 : Prop := ∃ W : ℕ → ℕ, w733139 W ∧ ∀ (E : List v107705) (x : ℕ → ℂ), ∃ p : v107705, encode p ≤ W (encode E) ∧
  (∃ t, p.val (v189870 t x) ≠ 0) ∧ ((∀ t, v922859 E (v189870 t x) → p.val (v189870 t x) = 0) ∨
    ∀ t, ¬v922859 E (v189870 t x) → p.val (v189870 t x) = 0)

structure w064238 : Prop where
  w223371 (E : List v107705) : E.length ≤ encode E ∧ ∀ c ∈ E, encode c ≤ encode E
  code (c : v107705) : c.length ≤ encode c ∧ ∀ m ∈ c, m.2.length ≤ encode c ∧ ∀ i ∈ m.2, i < encode c
  list : ∃ G : ℕ → ℕ, w733139 G ∧ ∀ (β : Type) [Primcodable β] (l : List β) (b : ℕ), l.length ≤ b →
    (∀ a ∈ l, encode a ≤ b) → encode l ≤ G b
  prog (α β : Type) [Primcodable α] [Primcodable β] (f : α → β) : Computable f →
    ∃ G : ℕ → ℕ, w733139 G ∧ ∀ a b, encode a ≤ b → encode (f a) ≤ G b
  w305471 (E : List v107705) (x x' : ℕ → ℂ) : (∀ i < encode E, x i = x' i) → v922859 E x → v922859 E x'
  w467944 (V : Type) (c : v107705) (v : ℕ → Option V) : w467944 (c.val fun i => (v i).elim 0 (X : V → MvPolynomial V ℤ)) ≤
    2 * encode c

structure w088453 (G : ℕ → ℕ) : Prop where
  pure (V : Type) (p : Prop) (b : ℕ) : w027625 (G b) fun _ : V → ℂ => p
  zero (V : Type) (p : MvPolynomial V ℤ) (b : ℕ) : w467944 p ≤ b → w027625 (G b) fun y : V → ℂ => aeval y p = 0
  not (V : Type) (R : (V → ℂ) → Prop) (b : ℕ) : w027625 b R → w027625 (G b) fun y => ¬R y
  all (V J : Type) [Finite J] (R : J → (V → ℂ) → Prop) (b : ℕ) : Nat.card J ≤ b → (∀ j, w027625 b (R j)) →
    w027625 (G b) fun y => ∀ j, R j y
  ex (V W : Type) (R : (V ⊕ W → ℂ) → Prop) (b : ℕ) : w027625 b R → w027625 (G b) fun y => ∃ a, R (Sum.elim y a)
  order (V : Type) (R : (V → ℂ) → Prop) (e : V → ℕ) (b : ℕ) : w027625 b R → (∀ v, e v ≤ b) →
    ∃ E : List v107705, encode E ≤ G b ∧ ∀ x : ℕ → ℂ, R (x ∘ e) ↔ v922859 E x

def w959077 : Prop := ∃ G : ℕ → ℕ, w733139 G ∧ w088453 G

structure w081967 : Prop where
  pure {Γ : w289150} (p : Γ.P → Prop) : v282432 Γ fun π _ => p π
  not {Γ R} : v282432 Γ R → v282432 Γ fun π x => ¬R π x
  and {Γ R S} : v282432 Γ R → v282432 Γ S → v282432 Γ fun π x => R π x ∧ S π x
  or {Γ R S} : v282432 Γ R → v282432 Γ S → v282432 Γ fun π x => R π x ∨ S π x
  imp {Γ R S} : v282432 Γ R → v282432 Γ S → v282432 Γ fun π x => R π x → S π x
  iff {Γ R S} : v282432 Γ R → v282432 Γ S → v282432 Γ fun π x => R π x ↔ S π x
  w342952 {Γ : w289150} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop} : w133511 J → (∀ (Γ' : w289150) (ρ : Hom Γ' Γ)
    (j : ∀ π, J (ρ.par π)), v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → v282432 Γ fun π x => ∀ j, R π x j
  w568832 {Γ : w289150} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop} : w133511 J → (∀ (Γ' : w289150) (ρ : Hom Γ' Γ)
    (j : ∀ π, J (ρ.par π)), v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → v282432 Γ fun π x => ∃ j, R π x j
  w316352 {Γ : w289150} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} : w733139 n → (∀ (Γ' : w289150) (ρ : Hom Γ' Γ)
    (j : Γ'.P → ℕ), w733139 j → v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → v282432 Γ fun π x => ∀ j ≤ n π, R π x j
  w605090 {Γ : w289150} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} : w733139 n → (∀ (Γ' : w289150) (ρ : Hom Γ' Γ)
    (j : Γ'.P → ℕ), w733139 j → v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → v282432 Γ fun π x => ∃ j ≤ n π, R π x j
  w691976 {Γ : w289150} {Y W r h} {R : ∀ π x, Y π x → Prop} : (v282432 (Γ.v952775 W) fun π x => ∃ a, r π x.1 a x.2) →
    (v282432 (Γ.ext Y W r h) fun π x => R π x.1 x.2) → v282432 Γ fun π x => ∃ a, R π x a
  w620906 {Γ : w289150} {Y W r h} {R : ∀ π x, Y π x → Prop} {R' : ∀ π, Γ.X π → (W π → ℂ) → Prop} :
    (v282432 (Γ.v952775 W) fun π x => R' π x.1 x.2) → (∀ π x a y, r π x a y → (R π x a ↔ R' π x y)) →
      v282432 (Γ.ext Y W r h) fun π x => R π x.1 x.2
  w922488 {Γ : w289150} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} : (∀ (Γ' : w289150) (ρ : Hom Γ' Γ)
    (a : ∀ π, Γ'.X π → W (ρ.par π) → ℂ), w431947 Γ' (fun π => W (ρ.par π)) a →
      v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → v282432 Γ fun π x => ∃ a, R π x a
  w416830 {Γ : w289150} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} : (∀ (Γ' : w289150) (ρ : Hom Γ' Γ)
    (a : ∀ π, Γ'.X π → W (ρ.par π) → ℂ), w431947 Γ' (fun π => W (ρ.par π)) a →
      v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → v282432 Γ fun π x => ∀ a, R π x a
  w194671 {Γ : w289150} {R : ∀ π, Γ.X π → ℂ → Prop} : (∀ (Γ' : w289150) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), w537421 Γ' a →
    v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → v282432 Γ fun π x => ∃ a, R π x a
  w846684 {Γ : w289150} {R : ∀ π, Γ.X π → ℂ → Prop} : (∀ (Γ' : w289150) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), w537421 Γ' a →
    v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → v282432 Γ fun π x => ∀ a, R π x a
  given {Γ : w289150} {R} {S : ∀ π x, R π x → Prop} : v282432 Γ R → (∀ (Γ' : w289150) (ρ : Hom Γ' Γ)
    (h : ∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)), v282432 Γ' fun π x => S (ρ.par π) (ρ.pt x) (h π x)) →
      v282432 Γ fun π x => ∃ h, S π x h
  w007362 {Γ : w289150} {R S : ∀ π, Γ.X π → Prop} : v282432 Γ R → (∀ (Γ' : w289150) (ρ : Hom Γ' Γ),
    (∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)) → v282432 Γ' fun π x => S (ρ.par π) (ρ.pt x)) → v282432 Γ fun π x => R π x ∧ S π x
  var {Γ : w289150} (W : Γ.P → Type) : w431947 (Γ.v952775 W) W fun _ x => x.2
  zero {Γ : w289150} {W : Γ.P → Type} (p : ∀ π, MvPolynomial (W π) ℤ) : (w733139 fun π => w467944 (p π)) →
    v282432 (Γ.v952775 W) fun π x => aeval x.2 (p π) = 0
  subst {Γ : w289150} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} {a} :
    (v282432 (Γ.v952775 W) fun π x => R π x.1 x.2) → w431947 Γ W a → v282432 Γ fun π x => R π x (a π x)
  w118672 {P : Type} [v074912 P] {V : P → Type} {R} : w065599 V R → ∀ π y y', w694117 y y' → R π y → R π y'

structure w285275 : Prop where
  graph {Γ : w289150} {φ : ∀ π, Γ.X π → ℂ} : (∀ (Γ' : w289150) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), w537421 Γ' a →
    v282432 Γ' fun π x => a π x = φ (ρ.par π) (ρ.pt x)) → w537421 Γ φ
  eq {Γ φ ψ} : w537421 Γ φ → w537421 Γ ψ → v282432 Γ fun π x => φ π x = ψ π x
  ne {Γ φ ψ} : w537421 Γ φ → w537421 Γ ψ → v282432 Γ fun π x => φ π x ≠ ψ π x
  zero {Γ} : w537421 Γ fun _ _ => 0
  one {Γ} : w537421 Γ fun _ _ => 1
  nat {Γ : w289150} {n : Γ.P → ℕ} : w733139 n → w537421 Γ fun π _ => n π
  int {Γ : w289150} {n : Γ.P → ℤ} : w733139 n → w537421 Γ fun π _ => n π
  add {Γ φ ψ} : w537421 Γ φ → w537421 Γ ψ → w537421 Γ fun π x => φ π x + ψ π x
  sub {Γ φ ψ} : w537421 Γ φ → w537421 Γ ψ → w537421 Γ fun π x => φ π x - ψ π x
  neg {Γ φ} : w537421 Γ φ → w537421 Γ fun π x => -φ π x
  mul {Γ φ ψ} : w537421 Γ φ → w537421 Γ ψ → w537421 Γ fun π x => φ π x * ψ π x
  inv {Γ φ} : w537421 Γ φ → w537421 Γ fun π x => (φ π x)⁻¹
  div {Γ φ ψ} : w537421 Γ φ → w537421 Γ ψ → w537421 Γ fun π x => φ π x / ψ π x
  pow {Γ : w289150} {φ} {n : Γ.P → ℕ} : w537421 Γ φ → w733139 n → w537421 Γ fun π x => φ π x ^ n π
  ite {Γ R φ ψ} [∀ π x, Decidable (R π x)] : v282432 Γ R → w537421 Γ φ → w537421 Γ ψ →
    w537421 Γ fun π x => if R π x then φ π x else ψ π x
  sum {Γ : w289150} {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} : (w733139 fun π => (s π).card) →
    (∀ (Γ' : w289150) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      w537421 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) → w537421 Γ fun π x => ∑ j ∈ s π, φ π x j
  prod {Γ : w289150} {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} : (w733139 fun π => (s π).card) →
    (∀ (Γ' : w289150) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      w537421 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) → w537421 Γ fun π x => ∏ j ∈ s π, φ π x j
  det {Γ : w289150} {n : Γ.P → ℕ} {M : ∀ π, Γ.X π → Matrix (Fin (n π)) (Fin (n π)) ℂ} : w733139 n →
    (w431947 Γ (fun π => Fin (n π) × Fin (n π)) fun π x j => M π x j.1 j.2) → w537421 Γ fun π x => (M π x).det
  aeval {Γ : w289150} {W : Γ.P → Type} {a} (p : ∀ π, MvPolynomial (W π) ℤ) : (w733139 fun π => w467944 (p π)) → w431947 Γ W a →
    w537421 Γ fun π x => aeval (a π x) (p π)
  elim {Γ : w289150} {W W' : Γ.P → Type} {a a'} : w431947 Γ W a → w431947 Γ W' a' →
    w431947 Γ (fun π => W π ⊕ W' π) fun π x => Sum.elim (a π x) (a' π x)
  indep {Γ : w289150} {I J : Γ.P → Type} {a : ∀ π, Γ.X π → I π → J π → ℂ} : w133511 I → w133511 J →
    (w431947 Γ (fun π => I π × J π) fun π x j => a π x j.1 j.2) → v282432 Γ fun π x => LinearIndependent ℂ (a π x)

def w975250 : Prop := ∀ (Γ : w289150) (R : ∀ π, Γ.X π → ℂ → Prop), (∀ (Γ' : w289150) (ρ : Hom Γ' Γ)
  (a : ∀ π, Γ'.X π → ℂ), w537421 Γ' a → v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → ∃ c : Γ.P → ℕ, w733139 c ∧
    ∀ π x, {t | R π x t}.Countable → {t | R π x t}.Finite ∧ {t | R π x t}.ncard ≤ c π

def v352400 : Prop := ∀ (P : Type) [v074912 P] (V κ : P → Type) (a : ∀ π, κ π → V π) (R : ∀ π, (V π → ℂ) → Prop), w133511 κ →
  w065599 V R → ∃ c : P → ℕ, w733139 c ∧ ∀ π (y : V π → ℂ) (v : V π), R π y →
    {t | ∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t}.Countable → ∃ p : MvPolynomial (Option (κ π)) ℤ, w467944 p ≤ c π ∧
      aeval (fun o : Option (κ π) => o.elim (y v) (y ∘ a π)) p = 0 ∧
        ∃ t, aeval (fun o : Option (κ π) => o.elim t (y ∘ a π)) p ≠ 0

def w665828 : Prop := v483322 → w799279 → v706319
def w914970 : Prop := v483322 → w799279
def w319587 : Prop := v483322 → w799279 → v706319 → w707785
def w868326 : Prop := v483322 → w799279 → w707785 → w333016
def w201844 : Prop := v483322 → v706319 → w707785 → w333016 → v794786
def w277477 : Prop := v483322 → v706319 → v794786 → v587365
def w482730 : Prop := v483322 → w064238
def w445758 : Prop := v483322 → w799279 → w064238 → v706319 → v794786 → v587365 → v084879
def w409251 : Prop := v483322 → w064238 → v794786 → w959077
def w333553 : Prop := w799279 → w064238 → w959077 → w081967
def w252993 : Prop := v483322 → w081967 → w285275
def w251623 : Prop := v483322 → w064238 → v084879 → w959077 → w081967 → w975250
def w468617 : Prop := v483322 → w064238 → v084879 → w959077 → w081967 → w285275 → v352400

end w439130.w618655
