import Mathlib

noncomputable section

open Set Filter Topology Equiv

namespace w439130.w705092.Order

def w938861 {T : Type} (c : T → T → ℝ) (r s t : T) : ℝ := c r s + c s t + c t r

def w595562 {T : Type} (c : T → T → ℝ) : Prop := ∀ (k : ℕ) (x : Fin k → T) (v : Fin k → ℂ), ∑ i, v i = 0 →
  4 * Real.pi * |∑ i, ∑ j, c (x i) (x j) * (v i).re * (v j).im| ≤ (∑ i, ‖v i‖) ^ 2

structure w604492 {T : Type} (c : T → T → ℝ) : Prop where
  anti : ∀ s t, c s t = -c t s
  bound : ∀ r s t, |w938861 c r s t| ≤ 1 / 2
  w787435 : w595562 c

def v601317 : Prop := ∀ (k : ℕ) (v : Fin k → ℂ), ∑ i, v i = 0 →
  2 * Real.pi * |∑ j, ∑ i with i < j, (star (v i) * v j).im| ≤ (∑ i, ‖v i‖) ^ 2

def w435850 : Prop := ∀ (T : Type) [LinearOrder T] (z : T ≃o T), (∀ s t, ∃ n : ℕ, t < z^[n] s) →
  ∃ c : T → T → ℝ, w604492 c ∧ (∀ s t, c s (z t) = c s t + 1) ∧
    ∀ g : T → T, StrictMono g → (∀ t, g (z t) = z (g t)) → ∀ s t, c (g s) (g t) = c s t

def w939607 {Γ : Type} [Group Γ] (W : Γ → ℤ) (g h : Γ) : ℤ := W g + W (g⁻¹ * h) - W h

structure w984691 {Γ : Type} [Group Γ] (W : Γ → ℤ) (δ : Γ) : Prop where
  inv : ∀ g, W g⁻¹ = -W g
  unit : ∀ g h, g ≠ 1 → h ≠ 1 → g ≠ h → w939607 W g h = 1 ∨ w939607 W g h = -1
  least : ∀ g, g ≠ 1 → g ≠ δ → w939607 W δ g = 1
  w850812 : ∀ g ∉ Subgroup.zpowers δ, ∀ h ∉ Subgroup.zpowers δ, ∃ n : ℕ, w939607 W (δ ^ n * g) h = 1

def w255191 : Prop := ∀ (Γ : Type) [Group Γ] (W : Γ → ℤ) (δ : Γ), w984691 W δ →
  ∃ c : {g // g ∉ Subgroup.zpowers δ} → {g // g ∉ Subgroup.zpowers δ} → ℝ, w604492 c ∧
    (∀ s t t', t'.1 = δ⁻¹ * t.1 * δ → c s t' = c s t + 1) ∧ ∀ φ : MulAut Γ, φ δ = δ → (∀ g, W (φ g) = W g) →
      ∀ s t s' t', s'.1 = φ s.1 → t'.1 = φ t.1 → c s' t' = c s t

abbrev v895175 (d : ℕ) : Type := PresentedGroup (range fun i : Fin d => FreeGroup.of i * FreeGroup.of i)

variable {d : ℕ}

def gen (i : Fin d) : v895175 d := PresentedGroup.of i

def v333374 (l : List (Fin d)) : v895175 d := (l.map gen).prod

def v035323 (l : List (Fin d)) : Prop := l.IsChain (· ≠ ·)

def v791119 : Option (Fin d) → Option (Fin d) → ℤ
  | some a, some b => Int.sign (((b : ℕ) : ℤ) - (a : ℕ))
  | _, _ => 0

def w694462 : List (Fin d) → ℤ
  | a :: b :: l => v791119 (some a) (some b) + w694462 (b :: l)
  | _ => 0

def w077945 (g : v895175 d) : ℤ := w694462 (Classical.epsilon fun l => v035323 l ∧ v333374 l = g)

def v394181 (P : Finset (Fin d)) : v895175 d := v333374 ((List.finRange d).filter (· ∈ P))

def v092584 : Prop := ∀ (d : ℕ) (g : v895175 d), ∃! l, v035323 l ∧ v333374 l = g

def v782116 : Prop := ∀ d : ℕ, (∀ l : List (Fin d), v035323 l → w077945 (v333374 l) = w694462 l) ∧
  (∀ u v : List (Fin d), w694462 (u ++ v) = w694462 u + v791119 u.getLast? v.head? + w694462 v) ∧
  (∀ g : v895175 d, w077945 g⁻¹ = -w077945 g) ∧
  (∀ l l' : List (Fin d), ∃ u v w, l = u ++ v ∧ l' = u ++ w ∧ ∀ a, v.head? = some a → w.head? ≠ some a) ∧
  ∀ u v w : List (Fin d), v035323 (u ++ v) → v035323 (u ++ w) → (∀ a, v.head? = some a → w.head? ≠ some a) →
    w939607 w077945 (v333374 (u ++ v)) (v333374 (u ++ w)) =
      v791119 u.getLast? v.head? + v791119 v.head? w.head? - v791119 u.getLast? w.head?

def v113746 : Prop := ∀ (d : ℕ) (g : v895175 (d + 2)), ∀ h ∉ Subgroup.zpowers (v394181 (d := d + 2) Finset.univ),
  ∃ n : ℕ, w939607 w077945 (v394181 Finset.univ ^ n * g) h = 1

def v635669 : Prop := ∀ d : ℕ, w984691 (w077945 (d := d + 2)) (v394181 Finset.univ)

def w550809 : Prop := ∀ (d : ℕ) (P : Finset (Fin d)),
  (P.Nonempty → P ≠ Finset.univ → v394181 P ∉ Subgroup.zpowers (v394181 (d := d) Finset.univ)) ∧
  ((∀ p ∈ P, ∀ q ∉ P, p < q) → v394181 Finset.univ = v394181 P * v394181 Pᶜ)

def w151472 (a b : Fin d) (φ : MulAut (v895175 d)) : Prop := (b : ℕ) = a + 1 ∧ φ (gen a) = gen b ∧
  φ (gen b) = gen b * gen a * gen b ∧ ∀ i, i ≠ a → i ≠ b → φ (gen i) = gen i

def w076961 (π : Perm (Fin d)) (φ : MulAut (v895175 d)) : Prop := ∀ p, φ (gen p) =
  (v394181 {q | π p < q ∧ π⁻¹ q < p})⁻¹ * gen (π p) * v394181 {q | π p < q ∧ π⁻¹ q < p}

def w627488 : Prop := ∀ (d : ℕ) (a b : Fin d), ((b : ℕ) = a + 1 → ∃ φ, w151472 a b φ) ∧ ∀ φ, w151472 a b φ →
  (∀ P : Finset (Fin d), (b ∈ P → a ∈ P) → φ (v394181 P) = v394181 (P.map (swap a b).toEmbedding)) ∧
  ∀ π ψ, π⁻¹ a < π⁻¹ b → w076961 π ψ → w076961 (swap a b * π) (φ * ψ)

def w653837 : Prop := ∀ (d : ℕ) (a b : Fin d) (φ : MulAut (v895175 d)), w151472 a b φ → ∀ g, w077945 (φ g) = w077945 g

def w931446 : Prop := ∀ (d : ℕ) (P : Perm (Fin d) → Prop), P 1 →
  (∀ (π : Perm (Fin d)) (a b : Fin d), (b : ℕ) = a + 1 → π⁻¹ a < π⁻¹ b → P π → P (swap a b * π)) → ∀ π, P π

def w557707 (π π' : Perm (Fin d)) : Prop := ∀ p q, p < q → π q < π p → π' (π q) < π' (π p)

def w737130 : Prop := ∀ d : ℕ, ∃ lift : Perm (Fin d) → MulAut (v895175 d),
  (∀ π π', w557707 π π' → lift (π' * π) = lift π' * lift π) ∧ (∀ π g, w077945 (lift π g) = w077945 g) ∧
  ∀ (π : Perm (Fin d)) (P : Finset (Fin d)), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
    lift π (v394181 P) = v394181 (P.map π.toEmbedding)

def w772103 {G : Type} [Group G] (N : ℕ → Subgroup G) : Prop :=
  (∀ j, (N j).Normal ∧ (N j).FiniteIndex) ∧ ∀ g ≠ (1 : G), ∀ᶠ j in atTop, g ∉ N j

def v765658 : Prop := ∀ d : ℕ, ∃ N : ℕ → Subgroup (MulAut (v895175 d)), w772103 N

structure v219230 (d : ℕ) : Type 1 where
  G : Type
  [grp : Group G]
  N : ℕ → Subgroup G
  residual : w772103 N
  T : Type
  [act : MulAction G T]
  c : T → T → ℝ
  w292255 : w604492 c
  w475532 : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  z : Perm T
  w165163 : ∀ (g : G) t, z (g • t) = g • z t
  w095699 : ∀ s t, c s (z t) = c s t + 1
  lift : Perm (Fin d) → G
  lift_mul : ∀ π π', w557707 π π' → lift (π' * π) = lift π' * lift π
  low : Finset (Fin d) → T
  high : Finset (Fin d) → T
  w948472 : ∀ P : Finset (Fin d), P.Nonempty → P ≠ Finset.univ →
    (∀ π : Perm (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) → lift π • low P = low (P.map π.toEmbedding)) ∧
    (∀ π : Perm (Fin d), (∀ p ∈ P, ∀ q ∉ P, p < q → π p < π q) → lift π • high P = high (P.map π.toEmbedding)) ∧
    ((∀ p ∈ P, ∀ q ∉ P, q < p) → high P = low P) ∧ ((∀ p ∈ P, ∀ q ∉ P, p < q) → high P = z (low P))

attribute [instance] v219230.grp v219230.act

def w317916 : Prop := ∀ d : ℕ, Nonempty (v219230 (d + 2))

def w538774 {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G) : Prop :=
  (∀ x, K x x = 1) ∧ ∀ x, ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x', K x x'' = K x' x'' * K x x'

def w290987 : Prop := ∀ (B G F : Type) [TopologicalSpace B] [Group G] [MulAction G F] [Nonempty F]
  (K : B → B → G), w538774 K → ∃ t : TopologicalSpace (B × F), @IsCoveringMap (B × F) B t _ Prod.fst ∧
    ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x)

end w439130.w705092.Order
