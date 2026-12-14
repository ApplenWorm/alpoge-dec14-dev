import P.M72197

noncomputable section

open Set Filter Equiv

namespace w439130.w705092.w494574
open Order v256363

section
variable {d D : ℕ} {V : Type} [DecidableEq V]

def w447035 (ε : Fin d → Sym2 V) : Prop := ∀ v w, ∃ n : ℕ, v380217 ε v (v394181 .univ ^ n) = w

def w024565 (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V) : Prop :=
  (∀ i, ε' (j i) = ε i ∧ ¬(ε i).IsDiag) ∧ ∀ p ∉ range j, (ε' p).IsDiag

end

def w313642 (P : ∀ {d D : ℕ} {V : Type} [DecidableEq V],
    (Fin (d + 2) ↪o Fin (D + 2)) → (Fin (d + 2) → Sym2 V) → (Fin (D + 2) → Sym2 V) → Prop) : Prop :=
  ∀ (d D : ℕ) (V : Type) [DecidableEq V] [Fintype V] (j : Fin (d + 2) ↪o Fin (D + 2)) (ε : Fin (d + 2) → Sym2 V) ε',
    w024565 j ε ε' → P j ε ε'

def v859096 : Prop := w313642 fun {d D _} _ j ε ε' => ∃ (π : Order.v895175 (D + 2) →* Order.v895175 (d + 2))
  (σ : Order.v895175 (d + 2) →* Order.v895175 (D + 2)), (∀ i, π (gen (j i)) = gen i ∧ σ (gen i) = gen (j i)) ∧
  (∀ p ∉ range j, π (gen p) = 1) ∧ (∀ S, π (v394181 S) = v394181 {i | j i ∈ S}) ∧ ∀ v,
    (∀ g, v380217 ε v (π g) = v380217 ε' v g ∧ v809484 ε v (π g) = π (v809484 ε' v g)) ∧
    ∀ g, v380217 ε' v (σ g) = v380217 ε v g ∧ v809484 ε' v (σ g) = σ (v809484 ε v g)

def w256095 : Prop := v783589 fun ε => ∀ S v, (∀ i, ¬(ε i).IsDiag) → v556251 ε S v → ∀ g ∈ v121055 S, v380217 ε v g = v → v809484 ε v g = 1

def w060294 : Prop := w313642 fun j ε ε' => ∀ S, (∀ v, v556251 ε {i | j i ∈ S} v) →
  (∀ p ∈ S, ∀ q ∈ S, p ∉ range j → q ∉ range j → ∀ v ∈ ε' p, ∀ g ∈ v121055 S, v380217 ε' v g ∈ ε' q → p = q) → ∀ v, v556251 ε' S v

def w766860 : Prop := v783589 fun ε => ∀ S v, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ε p = s(v, v) → ε q = s(v, v) → ¬v556251 ε S v

def w413809 : Prop := w313642 fun j ε ε' => ∀ (col : _ → ℕ) v, w447035 ε → ¬v556251 ε .univ v → Monotone col →
  (∀ n t : ℕ, ¬w932892 ε' .univ v (v394181 .univ ^ n * v394181 {p | col p ≤ t})) →
    (∀ n t : ℕ, ¬w932892 ε .univ v (v394181 .univ ^ n * v394181 {i | col (j i) ≤ t})) ∧
      ∀ p ∉ range j, ∃ w, ¬v556251 ε {i | col (j i) = col p} w

def w703390 : Prop := v783589 fun ε => ∀ S v, ¬v556251 ε S v → ∃ g ∈ v121055 S, w932892 ε S v g

def w743160 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.v895175 (d + 2))) (l : List (MulAut (Order.v895175 (d + 2)))), 0 < m →
  (Fintype.card V).factorial ∣ m → Monotone col → w670651 col m φ → (∀ ψ ∈ l, ∃ col', Monotone col' ∧ w670651 col' m ψ) →
    w847327 (l.prod * φ) ε → ∀ i v, v556251 ε (v108763 col i) v

def w782546 : Prop := v783589 fun ε => ∀ π φ ε', w076961 π φ → (∀ v i, v380217 ε' v (φ (gen i)) = v388146 (ε i) v) →
  (∀ i, (ε i).IsDiag → ∀ v ∈ ε i, v809484 ε' v (φ (gen i)) ≠ 1) → w891620 φ ε ε'

def w601246 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  w447035 ε → ∃ c : {t // v809484 ε v t = t ∧ w932892 ε .univ v t} → {t // v809484 ε v t = t ∧ w932892 ε .univ v t} → ℝ, w604492 c ∧
    (∀ s t t', t'.1 = v809484 ε v ((v394181 .univ ^ Fintype.card V)⁻¹ * t.1 * v394181 .univ ^ Fintype.card V) →
      c s t' = c s t + 1) ∧
    ∀ φ, w891620 φ ε ε → ∀ s t s' t', s'.1 = v809484 ε v (φ s.1) → t'.1 = v809484 ε v (φ t.1) → c s' t' = c s t

def w464678 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  w447035 ε → ¬v556251 ε .univ v → Nonempty (w145324 ε v)

end w439130.w705092.w494574
