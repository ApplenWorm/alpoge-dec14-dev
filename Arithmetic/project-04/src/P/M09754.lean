import P.M67032
import P.M51105

noncomputable section

namespace w439130.w824234

open MvPolynomial V.w052580 V.w618655

variable {α β : Type} [Primcodable α] [Primcodable β]

def w557926 (p : α → MvPolynomial ℕ ℤ) : Prop := ∃ c : α → v107705, Computable c ∧ ∀ a, (c a).val X = p a

def w392675 (x y : ℕ → ℂ) (i : ℕ) : ℂ := if i % 2 = 0 then x (i / 2) else y (i / 2)

def v922859 (E : List v107705) (x : ℕ → ℂ) : Prop := ∃ y, ∀ c ∈ E, c.val (w392675 x y) = 0

def v750849 (R : α → (ℕ → ℂ) → Prop) : Prop := ∃ E : α → List v107705, Computable E ∧ ∀ a x, R a x ↔ v922859 (E a) x

def v310521 (R : α → (ℕ → ℂ) → Prop) : Prop := v750849 R ∧ v750849 fun a x => ¬ R a x

def v425721 (φ : α → (ℕ → ℂ) → ℂ) : Prop := v750849 fun a x => x 0 = φ a fun i => x (i + 1)

def w026761 {ι : α → Type} [∀ a, Fintype (ι a)] (enc : ∀ a, ι a → β) : Prop :=
  ∃ l : α → List β, Computable l ∧ ∀ a, (l a : Multiset β) = Finset.univ.val.map (enc a)

def size (c : v107705) : ℕ := (c.map fun m => m.2.length + 1).sum

def v189870 {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : R := i.casesOn a x

def v918387 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) (l : ℕ) : R := (T.map x).getD l 0

def w597018 (T : List ℕ) (x : ℕ → ℂ) : Prop := AlgebraicIndependent ℚ fun l : Fin T.length => x (T.get l)

structure w323431 : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {p : β → _} {f : α → β} : w557926 p → Computable f → w557926 fun a => p (f a)
  var {α : Type} [Primcodable α] {f : α → ℕ} : Computable f → w557926 fun a => X (f a)
  int {α : Type} [Primcodable α] {f : α → ℤ} : Computable f → w557926 fun a => (f a : MvPolynomial ℕ ℤ)
  add {α : Type} [Primcodable α] {p q : α → _} : w557926 p → w557926 q → w557926 fun a => p a + q a
  sub {α : Type} [Primcodable α] {p q : α → _} : w557926 p → w557926 q → w557926 fun a => p a - q a
  mul {α : Type} [Primcodable α] {p q : α → _} : w557926 p → w557926 q → w557926 fun a => p a * q a
  ite {α : Type} [Primcodable α] {p q : α → _} {b : α → Prop} [DecidablePred b] : ComputablePred b → w557926 p → w557926 q →
    w557926 fun a => if b a then p a else q a
  sum {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → _} : Computable n → w557926 p →
    w557926 fun a => ∑ i ∈ Finset.range (n a), p (a, i)
  prod {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → _} : Computable n → w557926 p →
    w557926 fun a => ∏ i ∈ Finset.range (n a), p (a, i)
  subst {α : Type} [Primcodable α] {p : α → _} {q : α × ℕ → _} : w557926 p → w557926 q →
    w557926 fun a => aeval (fun i => q (a, i)) (p a)
  det {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ × ℕ → _} : Computable n → w557926 p →
    w557926 fun a => (Matrix.of fun i j : Fin (n a) => p (a, i, j)).det
  isZero {α : Type} [Primcodable α] {p : α → _} : w557926 p → ComputablePred fun a => p a = 0
  deriv : Computable₂ v107705.v187407
  size : Computable size
  bounded {τ : Type} (c : v107705) (v : ℕ → MvPolynomial τ ℤ) : (∀ i, v i = 0 ∨ ∃ t, v i = X t) → v992012 (w824234.size c) (c.val v)
  enumerate : ∃ l : ℕ → List v107705, Computable l ∧ ∀ s, ∀ n ≤ s, ∀ H : MvPolynomial (Fin n) ℤ, v992012 s H →
    ∃ c ∈ l s, c.val X = rename Fin.val H

structure w200664 : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {P : β → Prop} {f : α → β} : REPred P → Computable f →
    REPred fun a => P (f a)
  and {α : Type} [Primcodable α] {P Q : α → Prop} : REPred P → REPred Q → REPred fun a => P a ∧ Q a
  or {α : Type} [Primcodable α] {P Q : α → Prop} : REPred P → REPred Q → REPred fun a => P a ∨ Q a
  ex {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → REPred fun a => ∃ b, P (a, b)
  all {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} {l : α → List β} : REPred P → Computable l →
    REPred fun a => ∀ b ∈ l a, P (a, b)
  w453425 {α : Type} [Primcodable α] {P : α × ℕ → Prop} {n : α → ℕ} : REPred P → Computable n →
    REPred fun a => ∀ i < n a, P (a, i)
  choice {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → ∃ f : α →. β, Partrec f ∧
    ∀ a, (∀ b ∈ f a, P (a, b)) ∧ ((∃ b, P (a, b)) → (f a).Dom)
  w935871 {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → (∀ a, ∃ b, P (a, b)) →
    ∃ f : α → β, Computable f ∧ ∀ a, P (a, f a)
  w592268 {β : Type} [Primcodable β] : ∃ t : List β × ℕ → List (List β), Computable t ∧
    ∀ l n w, w ∈ t (l, n) ↔ w.length = n ∧ ∀ b ∈ w, b ∈ l

structure w724813 : Prop where
  fin {α : Type} [Primcodable α] {n : α → ℕ} : Computable n → w026761 fun a (i : Fin (n a)) => (i : ℕ)
  prod {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {ι κ : α → Type} [∀ a, Fintype (ι a)]
    [∀ a, Fintype (κ a)] {e : ∀ a, ι a → β} {e' : ∀ a, κ a → γ} : w026761 e → w026761 e' →
      w026761 fun a (p : ι a × κ a) => (e a p.1, e' a p.2)
  pi {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {n : α → ℕ} :
    Computable n → w026761 e → w026761 fun a (f : Fin (n a) → ι a) => List.ofFn fun i => e a (f i)
  comp {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {f : γ → α} : w026761 e → Computable f → w026761 fun c => e (f c)

structure w717639 : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {R : β → _} {f : α → β} {v : α × ℕ → ℕ} : v750849 R → Computable f →
    Computable v → v750849 fun a x => R (f a) fun i => x (v (a, i))
  pure {α : Type} [Primcodable α] {P : α → Prop} : ComputablePred P → v750849 fun a _ => P a
  zero {α : Type} [Primcodable α] {p : α → _} : w557926 p → v310521 fun a x => aeval x (p a) = 0
  and {α : Type} [Primcodable α] {R S : α → _} : v750849 R → v750849 S → v750849 fun a x => R a x ∧ S a x
  or {α : Type} [Primcodable α] {R S : α → _} : v750849 R → v750849 S → v750849 fun a x => R a x ∨ S a x
  all {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : v750849 R → Computable l →
    v750849 fun a x => ∀ b ∈ l a, R (a, b) x
  any {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : v750849 R → Computable l →
    v750849 fun a x => ∃ b ∈ l a, R (a, b) x
  ex {α : Type} [Primcodable α] {R : α → (ℕ → ℂ) → (ℕ → ℂ) → Prop} :
    (v750849 fun a z => R a (fun i => z (2 * i)) fun i => z (2 * i + 1)) → v750849 fun a x => ∃ y, R a x y
  map {α : Type} [Primcodable α] {R : α → _} : v750849 R → ∀ a x (σ : ℂ →+* ℂ), R a x → R a (σ ∘ x)

structure w032250 : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {φ : β → _} {f : α → β} {v : α × ℕ → ℕ} : v425721 φ → Computable f →
    Computable v → v425721 fun a x => φ (f a) fun i => x (v (a, i))
  var {α : Type} [Primcodable α] {f : α → ℕ} : Computable f → v425721 fun a x => x (f a)
  int {α : Type} [Primcodable α] {f : α → ℤ} : Computable f → v425721 fun a _ => f a
  val {α : Type} [Primcodable α] {c : α → v107705} {φ : α × ℕ → _} : Computable c → v425721 φ →
    v425721 fun a x => (c a).val fun i => φ (a, i) x
  add {α : Type} [Primcodable α] {φ ψ : α → _} : v425721 φ → v425721 ψ → v425721 fun a x => φ a x + ψ a x
  sub {α : Type} [Primcodable α] {φ ψ : α → _} : v425721 φ → v425721 ψ → v425721 fun a x => φ a x - ψ a x
  mul {α : Type} [Primcodable α] {φ ψ : α → _} : v425721 φ → v425721 ψ → v425721 fun a x => φ a x * ψ a x
  div {α : Type} [Primcodable α] {φ ψ : α → _} : v425721 φ → v425721 ψ → v425721 fun a x => φ a x / ψ a x
  pow {α : Type} [Primcodable α] {φ : α → _} {n : α → ℕ} : v425721 φ → Computable n → v425721 fun a x => φ a x ^ n a
  ite {α : Type} [Primcodable α] {φ ψ : α → _} {b : α → Prop} [DecidablePred b] : ComputablePred b → v425721 φ → v425721 ψ →
    v425721 fun a x => if b a then φ a x else ψ a x
  cons {α : Type} [Primcodable α] {φ : α → _} {ψ : α × ℕ → _} : v425721 φ → v425721 ψ →
    v425721 fun (p : α × ℕ) x => v189870 (φ p.1 x) (fun i => ψ (p.1, i) x) p.2
  pick {α : Type} [Primcodable α] {T : α → List ℕ} {ψ : α × ℕ → _} : Computable T → v425721 ψ →
    v425721 fun (p : α × ℕ) x => v918387 (T p.1) (fun i => ψ (p.1, i) x) p.2
  sum {α β : Type} [Primcodable α] [Primcodable β] {φ : α × β → _} {l : α → List β} : v425721 φ → Computable l →
    v425721 fun a x => ((l a).map fun b => φ (a, b) x).sum
  prod {α β : Type} [Primcodable α] [Primcodable β] {φ : α × β → _} {l : α → List β} : v425721 φ → Computable l →
    v425721 fun a x => ((l a).map fun b => φ (a, b) x).prod
  det {α : Type} [Primcodable α] {n : α → ℕ} {φ : α × ℕ × ℕ → _} : Computable n → v425721 φ →
    v425721 fun a x => (Matrix.of fun i j : Fin (n a) => φ (a, i, j) x).det
  w439389 {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {φ : α × β → _} : w026761 e → v425721 φ →
      (v425721 fun a x => ∑ i, φ (a, e a i) x) ∧ v425721 fun a x => ∏ i, φ (a, e a i) x
  eq {α : Type} [Primcodable α] {φ ψ : α → _} : v425721 φ → v425721 ψ → v310521 fun a x => φ a x = ψ a x
  not {α : Type} [Primcodable α] {R : α → _} : v310521 R → v310521 fun a x => ¬ R a x
  and {α : Type} [Primcodable α] {R S : α → _} : v310521 R → v310521 S → v310521 fun a x => R a x ∧ S a x
  or {α : Type} [Primcodable α] {R S : α → _} : v310521 R → v310521 S → v310521 fun a x => R a x ∨ S a x
  w559768 {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : v310521 R → Computable l →
    (v310521 fun a x => ∀ b ∈ l a, R (a, b) x) ∧ v310521 fun a x => ∃ b ∈ l a, R (a, b) x
  below {α : Type} [Primcodable α] {R : α × ℕ → _} {n : α → ℕ} : v310521 R → Computable n →
    (v310521 fun a x => ∀ i < n a, R (a, i) x) ∧ v310521 fun a x => ∃ i < n a, R (a, i) x
  w400123 {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {R : α × β → _} : w026761 e → v750849 R →
      (v750849 fun a x => ∀ i, R (a, e a i) x) ∧ v750849 fun a x => ∃ i, R (a, e a i) x

def v462320 : Prop := ∀ (E : List v107705) (T : List ℕ), (∀ x, v922859 E x → ¬ w597018 T x) →
  ∃ D : v107705, D.val (v918387 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0 ∧ ∀ x, v922859 E x → D.val (v918387 T x) = 0

def w423857 : Prop := ∀ (α : Type) [Primcodable α] (R : α → (ℕ → ℂ) → Prop), v750849 R →
  (REPred fun a => ∀ x, ¬ R a x) ∧ ∀ T : α → List ℕ, Computable T → REPred fun a => ∀ x, R a x → ¬ w597018 (T a) x

def w906534 : Prop := w173926 → w200664 → w323431

def w525255 : Prop := w173926 → w323431 → w717639

def w955207 : Prop := w173926 → w323431 → w717639 → w032250

def w317058 : Prop := w173926 → v462320

def w506876 : Prop := w173926 → w323431 → w200664 → w717639 → w032250 → v462320 → w423857

end w439130.w824234
