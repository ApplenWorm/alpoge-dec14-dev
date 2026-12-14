import P.M40020

noncomputable section

open Set Filter Equiv

namespace w439130.w705092.v256363
open Order

variable {d : ℕ} {V : Type} [DecidableEq V]

def v388146 (e : Sym2 V) : Perm V := Sym2.lift ⟨fun p q => swap p q, swap_comm⟩ e

def w649264 (ε : Fin d → Sym2 V) : V → List (Fin d) → V × List (Fin d)
  | v, [] => (v, [])
  | v, i :: l => if v ∈ ε i then ((w649264 ε (v388146 (ε i) v) l).1, i :: (w649264 ε (v388146 (ε i) v) l).2) else w649264 ε v l

def w086941 (g : Order.v895175 d) : List (Fin d) := Classical.epsilon fun l => v035323 l ∧ v333374 l = g

def v380217 (ε : Fin d → Sym2 V) (v : V) (g : Order.v895175 d) : V := (w649264 ε v (w086941 g)).1

def v809484 (ε : Fin d → Sym2 V) (v : V) (g : Order.v895175 d) : Order.v895175 d := v333374 (w649264 ε v (w086941 g)).2

def v121055 (S : Finset (Fin d)) : Subgroup (Order.v895175 d) := Subgroup.closure (gen '' S)

def w932892 (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) (g : Order.v895175 d) : Prop :=
  ∀ n : ℤ, v809484 ε v g ≠ v809484 ε v (v394181 S ^ n)

def v556251 (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) : Prop := ∃ n : ℕ, 0 < n ∧ v809484 ε v (v394181 S ^ n) = 1

def w639045 (ε : Fin d → Sym2 V) (S : Finset (Fin d)) : ℕ := Nat.card (Quot fun v w => v380217 ε v (v394181 S) = w)

def w891620 (φ : MulAut (Order.v895175 d)) (ε ε' : Fin d → Sym2 V) : Prop := φ (v394181 .univ) = v394181 .univ ∧ ∀ v g,
  v380217 ε' v (φ g) = v380217 ε v g ∧ (v809484 ε' v (φ g) = 1 ↔ v809484 ε v g = 1) ∧
    ∀ h, w939607 w077945 (v809484 ε' v (φ g)) (v809484 ε' v (φ h)) = w939607 w077945 (v809484 ε v g) (v809484 ε v h)

def w847327 (φ : MulAut (Order.v895175 d)) (ε : Fin d → Sym2 V) : Prop := ∀ v g, v809484 ε v (φ g) = v809484 ε v g

def v108763 (col : Fin d → ℕ) (i : Fin d) : Finset (Fin d) := {j | col j = col i}

def w670651 (col : Fin d → ℕ) (m : ℕ) (φ : MulAut (Order.v895175 d)) : Prop :=
  ∀ i, φ (gen i) = (v394181 (v108763 col i) ^ m)⁻¹ * gen i * v394181 (v108763 col i) ^ m

def w141930 (ε : Fin d → Sym2 V) : Prop := (∀ i, ¬(ε i).IsDiag) ∧ ∀ v w, ∃ n : ℕ, v380217 ε v (v394181 .univ ^ n) = w

def v783589 (P : ∀ {d : ℕ} {V : Type} [DecidableEq V] [Fintype V], (Fin (d + 2) → Sym2 V) → Prop) : Prop :=
  ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V), P ε

def w014962 : Prop := v783589 fun {_ V} _ _ ε => ∀ v,
  (∀ l, v380217 ε v (v333374 l) = (w649264 ε v l).1 ∧ v809484 ε v (v333374 l) = v333374 (w649264 ε v l).2) ∧
  v380217 ε v 1 = v ∧ v809484 ε v 1 = 1 ∧
  (∀ i, v380217 ε v (gen i) = v388146 (ε i) v ∧ v809484 ε v (gen i) = if v ∈ ε i then gen i else 1) ∧ ∀ g,
    (∀ h, v380217 ε v (g * h) = v380217 ε (v380217 ε v g) h ∧ v809484 ε v (g * h) = v809484 ε v g * v809484 ε (v380217 ε v g) h) ∧
    v380217 ε v (v809484 ε v g) = v380217 ε v g ∧ v809484 ε v (v809484 ε v g) = v809484 ε v g ∧
    (w649264 ε v (w086941 (v809484 ε v g))).2 = w086941 (v809484 ε v g) ∧ v380217 ε v (g ^ (Fintype.card V).factorial) = v ∧
    ∀ S, g ∈ v121055 S → v809484 ε v g ∈ v121055 S ∧ ∀ i ∈ w086941 g, i ∈ S

def w108579 : Prop := v783589 fun ε => w891620 1 ε ε ∧
  (∀ φ ε', w891620 φ ε ε' → w891620 φ⁻¹ ε' ε ∧ (∀ ψ ε'', w891620 ψ ε' ε'' → w891620 (ψ * φ) ε ε'') ∧
    ∀ v g, (∀ h, v809484 ε' v (φ g) = v809484 ε' v (φ h) ↔ v809484 ε v g = v809484 ε v h) ∧ (w932892 ε' .univ v (φ g) ↔ w932892 ε .univ v g)) ∧
  ∀ ε', (∀ i, ¬(ε i).IsDiag) → (∀ i, v388146 (ε' i) = v388146 (ε i)) → ε' = ε

def w155833 : Prop := v783589 fun ε => ∀ a b φ ε', w151472 a b φ → ε' b = ε a → ε' a = (ε b).map (v388146 (ε a)) →
  ∃ u : _ → ℤ, ∀ v, ∀ g ∈ v121055 {a, b}, v380217 ε' v (φ g) = v380217 ε v g ∧ (v809484 ε' v (φ g) = 1 ↔ v809484 ε v g = 1) ∧
    w077945 (v809484 ε' v (φ g)) = w077945 (v809484 ε v g) + u (v380217 ε v g) - u v

def w375672 : Prop := v783589 fun ε => ∀ a b φ ε', w151472 a b φ → ε' b = ε a → ε' a = (ε b).map (v388146 (ε a)) →
  (∀ i, i ≠ a → i ≠ b → ε' i = ε i) → w891620 φ ε ε'

def w407257 : Prop := v783589 fun ε => ∀ π φ ε', w076961 π φ → (∀ i, ¬(ε i).IsDiag) →
  (∀ v i, v380217 ε' v (φ (gen i)) = v388146 (ε i) v) → w891620 φ ε ε'

def w533583 : Prop := v783589 fun ε => ∀ S v, ∀ h ∈ v121055 S, v809484 ε v h ≠ 1 → v809484 ε v h ≠ v809484 ε v (v394181 S) →
  w939607 w077945 (v809484 ε v (v394181 S)) (v809484 ε v h) = 1

def v887503 : Prop := v783589 fun ε => ∀ S v,
  (¬v556251 ε S v → (Function.Injective fun n : ℤ => v809484 ε v (v394181 S ^ n)) ∧ ∀ m n : ℤ, m < n → 0 < m ∨ n < 0 →
    w939607 w077945 (v809484 ε v (v394181 S ^ m)) (v809484 ε v (v394181 S ^ n)) = 1) ∧
  ∀ h ∈ v121055 S, w932892 ε S v h → ¬v556251 ε S v ∧ ¬v556251 ε S (v380217 ε v h) ∧
    (∀ n : ℕ, 0 < n → w939607 w077945 (v809484 ε v (v394181 S ^ n)) (v809484 ε v h) = 1 ∧
      w939607 w077945 (v809484 ε v h) (v809484 ε v (h * v394181 S ^ n)) = 1) ∧
    (∀ g, ∀ᶠ n : ℕ in atTop, w939607 w077945 (v809484 ε v (v394181 S ^ n * g)) (v809484 ε v h) = 1) ∧
    ∀ g ∈ v121055 S, w932892 ε S v g → ∀ (n : ℤ) w, v380217 ε w (v394181 S ^ n) = v →
      w939607 w077945 (v809484 ε w (v394181 S ^ n * g)) (v809484 ε w (v394181 S ^ n * h)) = w939607 w077945 (v809484 ε v g) (v809484 ε v h)

def w049929 : Prop := v783589 fun ε => ∀ S v, ∀ h ∈ v121055 S, w932892 ε S v h → ∀ r r' : ℕ, 0 < r → v380217 ε v (v394181 S ^ r) = v →
  v809484 ε v (v394181 S ^ r * h) ≠ v809484 ε v (h * v394181 S ^ r')

def w031371 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V)
  (S : Finset (Fin (d + 2))), (∀ i, ¬(ε i).IsDiag) → (S.card + w639045 ε S = Fintype.card V ↔ ∀ v, v556251 ε S v)

def w518063 : Prop := v783589 fun ε => ∀ φ col, w891620 φ ε ε →
  (∀ i, φ (v394181 (v108763 col i)) = v394181 (v108763 col i) ∧ ∀ v, v556251 ε (v108763 col i) v) → w847327 φ ε

def w808590 : Prop := v783589 fun ε => ∀ S, (∀ v (n : ℕ), (∀ j ∈ Icc 1 (n + 1), v809484 ε v (v394181 S ^ j) ≠ 1) →
    w077945 (v809484 ε v (v394181 S ^ (n + 1))) = ∑ j ∈ Finset.range (n + 1),
      ((w086941 (v809484 ε (v380217 ε v (v394181 S ^ j)) (v394181 S))).length : ℤ) - 2 * n - 1) ∧
  ((∀ i, ¬(ε i).IsDiag) → ∀ A : Finset _, (∀ i ∈ S, ∀ v ∈ A, v388146 (ε i) v ∈ A) →
    ∑ v ∈ A, (w086941 (v809484 ε v (v394181 S))).length = 2 * Finset.card {i ∈ S | ∃ v ∈ A, v ∈ ε i})

def v050344 : Prop := v783589 fun {d _} _ _ ε => ∀ col v, w141930 ε → Monotone col → ¬v556251 ε .univ v →
  (∃ n t : ℕ, w932892 ε .univ v (v394181 .univ ^ n * v394181 {j | col j ≤ t})) ∨ ∃ i,
    (∀ j, col j ≠ col i → ∀ w, v556251 ε (v108763 col j) w) ∧ (v108763 col i).card + w639045 ε (v108763 col i) = d + 3 ∧
      ∀ w, ∀ g ∈ v121055 (v108763 col i), ∃ n : ℕ, v380217 ε w g = v380217 ε w (v394181 (v108763 col i) ^ n)

def w930164 : Prop := v783589 fun ε => ∀ S v, (∀ i, ¬(ε i).IsDiag) → ¬v556251 ε S v → ∃ g ∈ v121055 S, w932892 ε S v g

def w885487 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.v895175 (d + 2))), (Fintype.card V).factorial ∣ m → Monotone col →
  w670651 col m φ → ∀ v g, (v809484 ε v (φ g) = 1 ↔ v809484 ε v g = 1) ∧
    (v809484 ε v (φ g) = v809484 ε v g ∨ w939607 w077945 (v809484 ε v g) (v809484 ε v (φ g)) = 1)

def v001272 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.v895175 (d + 2))) (l : List (MulAut (Order.v895175 (d + 2)))), (∀ i, ¬(ε i).IsDiag) →
  0 < m → (Fintype.card V).factorial ∣ m → Monotone col → w670651 col m φ →
  (∀ ψ ∈ l, ∃ col', Monotone col' ∧ w670651 col' m ψ) → w847327 (l.prod * φ) ε → ∀ i v, v556251 ε (v108763 col i) v

structure w145324 [Fintype V] (ε₀ : Fin d → Sym2 V) (v : V) : Type 1 where
  G : Type
  [grp : Group G]
  N : ℕ → Subgroup G
  residual : w772103 N
  anti : Antitone N
  free : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
  T : Type
  [act : MulAction G T]
  c : T → T → ℝ
  w292255 : w604492 c
  w475532 : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  κ : (Fin d → Sym2 V) → MulAut (Order.v895175 d) → (Fin d → Sym2 V) → G
  pt : (Fin d → Sym2 V) → Order.v895175 d → T
  w727006 : ∀ ε, (∃ β, w891620 β ε ε₀) →
    (∀ φ ε', w891620 φ ε ε' → (∀ ψ ε'', w891620 ψ ε' ε'' → κ ε (ψ * φ) ε'' = κ ε' ψ ε'' * κ ε φ ε') ∧
      ∀ g, w932892 ε .univ v g → κ ε φ ε' • pt ε g = pt ε' (φ g)) ∧
    (∀ φ, w891620 φ ε ε → (κ ε φ ε = 1 ↔ w847327 φ ε)) ∧ ∀ g, w932892 ε .univ v g → ∀ (n : ℤ) s,
      c s (pt ε ((v394181 .univ ^ (Fintype.card V * n))⁻¹ * g * v394181 .univ ^ (Fintype.card V * n))) = c s (pt ε g) + n

attribute [instance] w145324.grp w145324.act

def w015003 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  w141930 ε → ∃ c : {t // v809484 ε v t = t ∧ w932892 ε .univ v t} → {t // v809484 ε v t = t ∧ w932892 ε .univ v t} → ℝ, w604492 c ∧
    (∀ s t t', t'.1 = v809484 ε v ((v394181 .univ ^ Fintype.card V)⁻¹ * t.1 * v394181 .univ ^ Fintype.card V) →
      c s t' = c s t + 1) ∧
    ∀ φ, w891620 φ ε ε → ∀ s t s' t', s'.1 = v809484 ε v (φ s.1) → t'.1 = v809484 ε v (φ t.1) → c s' t' = c s t

def w620994 : Prop := v783589 fun {d _} _ _ ε => ∀ H : Subgroup (MulAut (Order.v895175 (d + 2))), (∀ φ ∈ H, w891620 φ ε ε) →
  ∃ N : ℕ → Subgroup H, Antitone N ∧ (∀ j, (N j).Normal ∧ (N j).FiniteIndex) ∧ ∀ φ : H, w847327 φ.1 ε ↔ ∀ j, φ ∈ N j

def w621758 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  w141930 ε → ¬v556251 ε .univ v → Nonempty (w145324 ε v)

end w439130.w705092.v256363
