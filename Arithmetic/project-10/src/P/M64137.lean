module

public import Mathlib

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators
set_option warn.classDefReducibility false

namespace w357961

class w855532 (N : Type) where
  size : N → ℕ
  two_le : ∀ n, 2 ≤ size n

def w656522 : Type := ℕ
instance : DecidableEq w656522 := inferInstanceAs (DecidableEq ℕ)
instance : w855532 w656522 := ⟨fun _ => 2, fun _ => le_rfl⟩

def v642603 : Type := ℕ × ℕ
instance : DecidableEq v642603 := inferInstanceAs (DecidableEq (ℕ × ℕ))
instance : w855532 v642603 := ⟨fun n => n.1 + 2, fun _ => Nat.le_add_left _ _⟩

variable (N : Type) [w855532 N] [DecidableEq N]

abbrev v257026 : Type := (n : N) → Fin (w855532.size n)

abbrev v973332 : Type := Setoid (v257026 N)

variable {N}

instance (n : N) : NeZero (w855532.size n) := ⟨by have := w855532.two_le n; omega⟩

def w253013 (I : Finset N) : v973332 N := Setoid.ker fun (ω : v257026 N) (n : I) => ω n

def v187697 (I : Finset N) : v973332 N := Setoid.ker fun (ω : v257026 N) (n : {n // n ∉ I}) => ω n

def v973332.w662836 (Y : v973332 N) (I : Finset N) : Prop := w253013 I ≤ Y

def Renaming (g : Equiv.Perm (v257026 N)) (I : Finset N) : Prop :=
  (∀ ω, (v187697 I) (g ω) ω) ∧ ∀ ω ω', (w253013 I) ω ω' → (w253013 I) (g ω) (g ω')

def w663204 (g : Equiv.Perm (v257026 N)) : Prop := ∃ I, Renaming g I

def v973332.move (g : Equiv.Perm (v257026 N)) (Y : v973332 N) : v973332 N := Setoid.comap g.symm Y

def v973109 (I : Finset N) (a : (n : I) → Fin (w855532.size (n : N))) : v257026 N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else 0

open Classical in
noncomputable def w536605 (I : Finset N) (Y : v973332 N) : ℝ :=
  𝔼 a : (n : I) → Fin (w855532.size (n : N)),
    -Real.log (dens (univ.filter fun b : (n : I) → Fin (w855532.size (n : N)) =>
      Y (v973109 I a) (v973109 I b)) : ℝ)

abbrev w142571 (N : Type) [w855532 N] : Type := ℝ → Setoid ((n : N) → Fin (w855532.size n))

namespace w142571

def v377247 (x : w142571 N) (I : Finset N) (t : ℝ) : v973332 N := x t ⊔ w253013 I

structure w892331 (x : w142571 N) (I : Finset N) : Prop where
  mono : Monotone x
  finite : (Set.range x).Finite
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t
  low : ∃ t, x t = ⊥
  high : ∃ t, x t = ⊤
  pos : ∀ t, 0 < t → v973332.w662836 (x t) I
  neg : ∀ t, t ≤ 0 → x t = x.v377247 I t ⊓ v187697 I

def v818032 (x : w142571 N) : Prop := ∃ I, x.w892331 I
def v887503 (x : w142571 N) : Prop := x.v818032 ∧ ∀ t ≤ 0, x t = ⊥

noncomputable def F (Y : v973332 N) : w142571 N := fun t => if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤
noncomputable def w747705 (Y : v973332 N) (I : Finset N) : w142571 N :=
  fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then Y ⊓ v187697 I else ⊤
noncomputable def v665726 : w142571 N := F ⊤
noncomputable def v563462 (ξ : ℝ) (x : w142571 N) : w142571 N := fun t => x (t / ξ)
noncomputable def add (x x' : w142571 N) : w142571 N :=
  fun t => if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t
def move (g : Equiv.Perm (v257026 N)) (x : w142571 N) : w142571 N := fun t => v973332.move g (x t)
noncomputable def lift (ϱ : ℝ) (I : Finset N) (x : w142571 N) : w142571 N :=
  fun t => if t ≤ 0 then x.v377247 I (t - ϱ) ⊓ v187697 I else x.v377247 I (t - ϱ)

def w882850 (I : Finset N) (x x' : w142571 N) : Prop :=
  x.w892331 I ∧ x'.w892331 I ∧ ∀ s t, x.v377247 I s ≤ x'.v377247 I t ∨ x'.v377247 I t ≤ x.v377247 I s

noncomputable def v538031 (x : w142571 N) (I : Finset N) (h : ℝ) : ℝ :=
  sSup {t | h ≤ w536605 I (x.v377247 I t)}

noncomputable def w401833 (I : Finset N) (x x' : w142571 N) : ℝ :=
  ∫ h in (0 : ℝ)..w536605 I (w253013 I), x.v538031 I h * x'.v538031 I h

noncomputable def w368385 (I : Finset N) (x x' : w142571 N) : ℝ :=
  √(∫ h in (0 : ℝ)..w536605 I (w253013 I), (x.v538031 I h - x'.v538031 I h) ^ 2)

end w142571

structure w911996 (N : Type) [w855532 N] (ρ κ : Type) where
  v : Matrix ρ κ ℤ
  x : κ → w142571 N
  β : κ → ℝ

namespace w911996
variable {ρ κ ρ' κ' : Type}

def v225906 [DecidableEq ρ] (Q : w142571 N → Prop) (s : w911996 N ρ κ) : Prop :=
  (∀ i, Q (s.x i)) ∧ ∀ j, ∃ i, ∀ j', s.v j' i = if j' = j then 1 else 0

def w662836 (s : w911996 N ρ κ) (I : Finset N) : Prop := ∀ i, (s.x i).w892331 I

def v108763 (s : w911996 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : w911996 N ρ' κ') : w911996 N (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks s.v u 0 s'.v, Sum.elim s.x s'.x, Sum.elim s.β s'.β⟩

def v078602 (s : w911996 N ρ κ) (s' : w911996 N ρ' κ') : w911996 N (ρ ⊕ ρ') (κ ⊕ κ') := s.v108763 0 s'

def v930599 [DecidableEq ρ] (x : ρ → w142571 N) (β : ρ → ℝ) : w911996 N ρ ρ := ⟨1, x, β⟩

def w809305 (f : w142571 N → w142571 N) (s : w911996 N ρ κ) : w911996 N ρ κ := ⟨s.v, fun i => f (s.x i), s.β⟩

def w232864 (s : w911996 N ρ κ) (β : κ → ℝ) : w911996 N ρ κ := ⟨s.v, s.x, β⟩

noncomputable def v563462 (ξ : ℝ) (s : w911996 N ρ κ) : w911996 N ρ κ :=
  ⟨s.v, fun i => (s.x i).v563462 ξ, fun i => ξ * s.β i⟩

def w680292 [DecidableEq κ] (s : w911996 N ρ κ) (i : κ) (q : ℤ) (c : ℝ) : w911996 N ρ κ :=
  ⟨fun j i' => if i' = i then q * s.v j i' else s.v j i', s.x,
    fun i' => if i' = i then s.β i' + c else s.β i'⟩

def v908891 (x x' : w142571 N) (ϑ : ℝ) : w911996 N Unit Bool :=
  ⟨fun _ _ => 1, fun b => if b then x' else x, fun b => if b then ϑ else 0⟩

end w911996

abbrev w473935 (N : Type) [w855532 N] : Type 1 := ∀ {ρ κ : Type}, w911996 N ρ κ → ℝ

structure w492976 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ)
    (w : Matrix ρ κ ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

noncomputable def w082968 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (w : Matrix ρ κ ℝ) : ℝ :=
  ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))

def w049128 {ρ κ : Type} [Fintype κ] (J : w473935 N) (s : w911996 N ρ κ) (sh : κ → ℝ) : Prop :=
  ∀ β, J s + ∑ i, sh i * (β i - s.β i) ≤ J (s.w232864 β)

structure v602443 (Q : w142571 N → Prop) (f : w473935 N) : Prop where
  add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : w911996 N ρ κ) (s' : w911996 N ρ' κ'), s.v225906 Q → s'.v225906 Q →
    f (s.v078602 s') = f s + f s'
  diag : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → w142571 N) (β : ρ → ℝ), (∀ j, Q (x j)) →
    f (w911996.v930599 x β) = ∑ j, β j
  mono : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : w911996 N ρ κ) (s' : w911996 N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
    (q : Matrix κ κ' ℤ), s.v225906 Q → s'.v225906 Q → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
    (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s
  w881442 : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : w911996 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : w911996 N ρ' κ'), s.v225906 Q → s'.v225906 Q →
    (s.v108763 u s').v225906 Q → f (s.v078602 s') ≤ f (s.v108763 u s')
  move : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ)
    (g : Equiv.Perm (v257026 N)), s.v225906 Q → w663204 g → f (s.w809305 (w142571.move g)) = f s
  context : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ) (I I' : Finset N)
    (x' : w142571 N), s.v225906 Q → s.w662836 I → Q x' → x'.w892331 I' → Disjoint I I' →
    f (s.w809305 fun x => x.add x') = f s
  raise : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ) (c : ℝ),
    s.v225906 Q → f (s.w232864 fun i => s.β i + c) = f s + Fintype.card ρ * c

structure w988133 (Q : w142571 N → Prop) (J : w473935 N) (Δ : ℕ → w473935 N) : Prop where
  w727006 : ∀ ℓ, ℓ.Prime → v602443 Q (Δ ℓ)
  prime : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    (s : w911996 N ρ κ) (i : κ), s.v225906 Q → (s.w680292 i ℓ 1).v225906 Q → Δ ℓ (s.w680292 i ℓ 1) = Δ ℓ s
  le : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ),
    s.v225906 Q → Δ ℓ s ≤ J s
  star : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ), s.v225906 Q →
    ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∀ ε > 0, ∃ sh w, w049128 J s sh ∧ w492976 s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ w082968 s.v w + ε

noncomputable def w480239 (d ϑ : ℝ) : ℝ :=
  ∫ z, max (d * z - ϑ) 0 ∂ProbabilityTheory.gaussianReal 0 1

structure w887255 (Q : w142571 N → Prop) (J : w473935 N) (Δ : ℕ → w473935 N) : Prop where
  w727006 : v602443 Q J
  w071617 : w988133 Q J Δ
  unit : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : w911996 N ρ κ)
    (i : κ) (q : ℤ), q ≠ 0 → s.v225906 Q → (s.w680292 i q 0).v225906 Q → J (s.w680292 i q 0) = J s
  scale : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ) (ξ : ℝ), 0 < ξ →
    s.v225906 Q → J (s.v563462 ξ) = ξ * J s
  convex : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ), s.v225906 Q →
    ConvexOn ℝ Set.univ fun β => J (s.w232864 β)
  pair : ∀ (I : Finset N) (x x' : w142571 N) (ϑ : ℝ), Q x → Q x' → w142571.w882850 I x x' →
    J (w911996.v908891 x x' ϑ) = ϑ + w480239 (w142571.w368385 I x x') ϑ

noncomputable def w585380 (p q r a b : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
    {z | a ≤ p * z.1 ∧ b ≤ q * z.1 + r * z.2}

end w357961
