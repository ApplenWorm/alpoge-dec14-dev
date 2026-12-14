module
public import P.M78463
public import P.M53298

@[expose] public section

noncomputable section
namespace w439130.V.v878938
open w313156 w351061 NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [w285934 : Fintype σ]
  [w451581 : DecidableEq σ]
  [w299964 : Fintype ν]
  [w811347 : DecidableEq ν]
  [w487938 : Fintype B]
  [w762532 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.w285934 System.w451581 System.w299964 System.w811347 System.w487938 System.w762532

namespace System
variable (S : System)

def v724991 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) : Prop :=
  (∀ i, aeval x (S.ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (S.ρ i)) = 0

def w349835 {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) :
    {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} → F :=
  fun I => (Matrix.of fun s t => v s (I.1 t)).det

def rhs {F : Type} [Field F] [NumberField F] (ε : ℝ) (C : ℕ → ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, w485692 S.β x (S.β (.inl s)) + ε * ∑ b, w485692 S.β x b +
    C (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w536890 {F : Type} [Field F] (e : ℕ) (x : S.σ ⊕ S.ν → F) : Prop :=
  ∃ H : MvPolynomial S.σ ℤ, H ≠ 0 ∧ v721114 (S.β ∘ Sum.inl) e H ∧ aeval (x ∘ Sum.inl) H = 0

def v475981 (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.v724991 x v →
    S.w536890 e x ∨ logHeight (S.w349835 v) ≤ S.rhs ε C x

def w892719 (lead : S.B → S.σ) : Prop := ∀ s, S.β (.inl (lead (S.β (.inl s)))) = S.β (.inl s)

def w192684 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) : Prop :=
  (∀ s, x (.inl s) ≠ 0) ∧ ∀ s, x (.inl (lead (S.β (.inl s)))) = 1

def w074647 (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.v724991 x v →
    S.w192684 lead x → S.w536890 e x ∨ logHeight (S.w349835 v) ≤ S.rhs ε C x

abbrev v810589 (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

abbrev Frame : Type := (S.B → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) × (S.σ → Fin 3)

def w794167 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (k : S.Frame) (t : S.v810589 lead) : F :=
  x (k.2.1 t) / x (k.1 (S.β (.inl t))) + ((k.2.2 t : ℕ) : F)

def w105166 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (k : S.Frame) : F :=
  (Matrix.of fun s t : S.v810589 lead =>
    (v s.1 (k.2.1 t) * x (k.1 (S.β (.inl t.1))) - x (k.2.1 t) * v s.1 (k.1 (S.β (.inl t.1)))) /
      x (k.1 (S.β (.inl t.1))) ^ 2 / S.w794167 lead x k t).det

structure v827334 (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  w867146 : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  w734224 : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.v810589 lead
  dual : ∀ j s, P.w107538 j (X (.inl s)) = if (free j).1 = s then 1 else 0

def v827334.gen {S : System} {lead : S.B → S.σ} (M : S.v827334 lead) (l : S.σ ⊕ S.ν) : Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

def v290240 (lead : S.B → S.σ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → S.v827334 lead), ∀ G : (j : Fin k) → Finset (M j).P.K, ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ),
    H ≠ 0 ∧ v721114 (S.β ∘ Sum.inl) e H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
      (v : S.σ → S.σ ⊕ S.ν → F), S.v724991 x v → S.w192684 lead x → aeval (x ∘ Sum.inl) H ≠ 0 →
      ∃ (j : Fin k) (z : v294081 (M j).P.K F), (∀ g ∈ G j, g ∈ z.A) ∧ (∀ q : ℚ, (q : (M j).P.K) ∈ z.A) ∧
        ∀ l, ∃ h : (M j).X l ∈ z.A, z.φ ⟨_, h⟩ = x l

end System

open System

def w049159 : Prop :=
  (∀ S : System, ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ), S.v475981 ε e C) → v878938

def w661221 : Prop := ∀ (S : System) (ε : ℝ), 0 < ε →
  (∀ lead, S.w892719 lead → ∃ (e : ℕ) (C : ℕ → ℝ), S.w074647 lead ε e C) → ∃ (e : ℕ) (C : ℕ → ℝ), S.v475981 ε e C

def w449102 : Prop := ∀ (S : System) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
  S.v724991 x v → ∀ l, (∀ s, S.β (.inl s) ≠ S.β l) → x l = 0

def w657308 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.w892719 lead →
  ∃ (k : ℕ) (M : Fin k → S.v827334 lead), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.v724991 x v → S.w192684 lead x →
    ∃ (j : Fin k) (φ : Algebra.adjoin ℚ (Set.range (M j).X) →ₐ[ℚ] F), ∀ l, φ ((M j).gen l) = x l

def w069332 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.w892719 lead → ∀ (M : S.v827334 lead) (G : Finset M.P.K),
  ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ v721114 (S.β ∘ Sum.inl) e H ∧
    ∀ (F : Type) [Field F] [NumberField F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F),
      aeval (fun s => φ (M.gen (.inl s))) H ≠ 0 → ∃ z : v294081 M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧
        (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧ ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.gen l)

def w140625 : Prop := w657308 → w069332 → ∀ (S : System) (lead : S.B → S.σ), S.w892719 lead → S.v290240 lead

def w699226 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.w892719 lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.v724991 x v →
    S.w192684 lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.w105166 lead x v (a w) ≠ 0 ∧ ∀ t, S.w794167 lead x (a w) t ≠ 0) ∧
      (∀ w, S.w105166 lead x v (b w) ≠ 0 ∧ ∀ t, S.w794167 lead x (b w) t ≠ 0) ∧
      logHeight (S.w349835 v) ≤ w449595 (S.w105166 lead x v) (S.w794167 lead x) a b +
        ∑ s, w485692 S.β x (S.β (.inl s)) + c * finrank ℚ F

def w247603 : Prop := ∀ (S : System) (lead : S.B → S.σ) (M : S.v827334 lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : v294081 M.P.K F), S.v724991 x v → S.w192684 lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.w105166 lead x v (a w) ≠ 0 ∧ ∀ t, S.w794167 lead x (a w) t ≠ 0) →
        (∀ w, S.w105166 lead x v (b w) ≠ 0 ∧ ∀ t, S.w794167 lead x (b w) t ≠ 0) →
        w449595 (S.w105166 lead x v) (S.w794167 lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + C * (1 + Real.log |(discr F : ℝ)|)

def w064094 : Prop := w389554 Set.univ (fun C L => C * (1 + L)) → w247603

def w872462 : Prop := ∀ (ι B F : Type) [Fintype ι] [Fintype B] [DecidableEq B] [Field F] [NumberField F]
  (β : ι → B) (x : ι → F) (m : ℕ) (y : Fin (m + 1) → F), y 0 = 1 → (∀ j, y j = 1 ∨ ∃ l, y j = x l) →
    (∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) → logHeight y ≤ ∑ b, w485692 β x b

def w370997 : Prop := (∀ (S : System) (lead : S.B → S.σ), S.w892719 lead → S.v290240 lead) → w699226 →
  w247603 → w872462 → w449102 →
    ∀ (S : System) (lead : S.B → S.σ), S.w892719 lead → ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ),
      S.w074647 lead ε e C

theorem w324983 (w166170 : w922935) (dual : w866641) (contraction : v910554) (gate : w386459)
    (w691511 : w631774) (w671104 : w049159) (normal : w661221) (euler : w449102)
    (components : w657308) (exit : w069332) (covering : w140625) (w683356 : w699226)
    (frames : w064094) (w580392 : w872462) (bound : w370997) : v878938 :=
  w671104 fun S ε hε => normal S ε hε fun lead hl =>
    bound (covering components exit) w683356 (frames (w691511 dual contraction _ (gate w166170))) w580392 euler
      S lead hl ε hε

end w439130.V.v878938
