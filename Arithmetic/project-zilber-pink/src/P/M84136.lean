module

public import P.M84332

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

structure w141786 (C R : Type) [Preorder C] [Preorder R] where
  N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → R) → (ι → C) → Matrix κ ι ℚ → ℝ≥0
  zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C), N b a 0 = 0
  col : ∀ {ι ι' κ} [Fintype ι] [Fintype ι'] [Fintype κ] (b : κ → R) (a : ι → C) (a' : ι' → C)
    (t : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ), (∀ i i', q i i' ≠ 0 → a' i' ≤ a i) →
      N b a' (t * q) ≤ N b a t
  row : ∀ {ι κ κ'} [Fintype ι] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R) (a : ι → C)
    (t : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ), (∀ k' k, p k' k ≠ 0 → b k ≤ b' k') →
      N b' a (p * t) ≤ N b a t
  block : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R)
    (a : ι → C) (a' : ι' → C) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ),
    N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = N b a t + N b' a' t' ∧
    N b a t + N b' a' t' ≤ N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')

@[ext] structure Tag (C : Type) where
  c : C
  h : ℝ

instance (C : Type) : Preorder (Tag C) where
  le a b := a.c = b.c ∧ a.h ≤ b.h
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

def Tag.up {C : Type} (c : ℝ) (a : Tag C) : Tag C := ⟨a.c, a.h + c⟩
def Tag.v480196 {C : Type} (a : Tag C) : Tag C := ⟨a.c, -a.h⟩
def Tag.map {C C' : Type} (f : C → C') (a : Tag C) : Tag C' := ⟨f a.c, a.h⟩
def Tag.mul {C C' : Type} (a : Tag C) (a' : Tag C') : Tag (C × C') := ⟨(a.c, a'.c), a.h + a'.h⟩

abbrev w879198 (C R : Type) : Type 1 := w141786 (Tag C) (Tag R)

namespace w141786
variable {C R C' R' : Type}

def pull [Preorder C] [Preorder R] [Preorder C'] [Preorder R'] (r : w141786 C R)
    (f : C' →o C) (g : R' →o R) :
    w141786 C' R' where
  N b a := r.N (g ∘ b) (f ∘ a)
  zero _ _ := r.zero _ _
  col _ _ _ t q h := r.col _ _ _ t q fun i i' e => f.mono (h i i' e)
  row _ _ _ t p h := r.row _ _ _ t p fun k k' e => g.mono (h k k' e)
  block b b' a a' t t' w := by
    rw [Sum.comp_elim, Sum.comp_elim]; exact r.block _ _ _ _ t t' w

def v122109 [Preorder C] [Preorder R] (r : w141786 C R) (b : R) (a : C) : ℝ :=
  r.N (fun _ : Unit => b) (fun _ : Unit => a) 1

def v832052 [Preorder C] [Preorder R] (r : w141786 C R) {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → R) (a : ι → C) : ℝ := r.N b a fun _ _ => 1

private theorem v127563 [Preorder C] [Preorder R] (r : w141786 C R) {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R) (a : ι → C)
    (a' : ι' → C) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) (w : Matrix κ' ι ℚ) :
    r.N (Sum.elim b' b) (Sum.elim a' a) (Matrix.fromBlocks t' w 0 t) ≤
      r.N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 w t') := by
  classical
  have e : Matrix.fromBlocks t' w 0 t =
      (Matrix.fromBlocks 0 1 1 0 : Matrix (κ' ⊕ κ) (κ ⊕ κ') ℚ) *
        (Matrix.fromBlocks t 0 w t' *
          (Matrix.fromBlocks 0 1 1 0 : Matrix (ι ⊕ ι') (ι' ⊕ ι) ℚ)) := by
    simp [Matrix.fromBlocks_multiply]
  rw [e]
  refine (r.row _ _ _ _ _ ?_).trans (r.col _ _ _ _ _ ?_)
  · rintro (k | k) (k' | k') h <;> simp_all [Matrix.one_apply]
  · rintro (i | i) (i' | i') h <;> simp_all [Matrix.one_apply]

private theorem v985684 {a b : Tag C} (h : a ≤ b) : b.v480196 ≤ a.v480196 :=
  ⟨h.1.symm, _root_.neg_le_neg h.2⟩

theorem w222370 (r : w879198 C R) : ∃ r' : w879198 R C, ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag C) (a : ι → Tag R) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose :=
  ⟨{ N b a m := r.N (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose
     zero b a := by simp [r.zero]
     col b a a' t q h := by
       rw [Matrix.transpose_mul]
       exact r.row _ _ _ _ _ fun k k' e => v985684 (h k' k e)
     row b b' a t p h := by
       rw [Matrix.transpose_mul]
       exact r.col _ _ _ _ _ fun i i' e => v985684 (h i' i e)
     block b b' a a' t t' w := by
       simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Sum.comp_elim]
       refine ⟨(r.block _ _ _ _ _ _ 0).1, ?_⟩
       rw [add_comm]
       exact (r.block _ _ _ _ _ _ w.transpose).2.trans (v127563 r _ _ _ _ _ _ _) },
    fun _ _ _ => rfl⟩

def v388146 (r : w879198 C R) : w879198 R C := r.w222370.choose

theorem w703749 (r : w879198 C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag C) (a : ι → Tag R)
    (m : Matrix κ ι ℚ) : r.v388146.N b a m = r.N (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose :=
  r.w222370.choose_spec b a m

structure w633124 (r : w879198 C R) : Prop where
  col : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ),
    (r.N b (Tag.up c ∘ a) m : ℝ) = Real.exp c * r.N b a m
  row : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ),
    (r.N (Tag.up c ∘ b) a m : ℝ) = Real.exp (-c) * r.N b a m

def w170130 (r : w879198 C R) (u u₀ : C) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ (Option ι) ℚ) (h : ℝ),
    r.N b (fun o => o.elim ⟨u, h⟩ a) m ≤ r.N b (fun o => o.elim ⟨u₀, h⟩ a) m

def w173425 (r : w879198 C R) (τ t₀ : R) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix (Option κ) ι ℚ) (h : ℝ),
    r.N (fun o => o.elim ⟨τ, h⟩ b) a m ≤ r.N (fun o => o.elim ⟨t₀, h⟩ b) a m

end w141786

section w087910
variable {M : v747052.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
def w270753 (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : M.Sub μ :=
  univ.sup fun i => v747052.Sub.v345744 (fun m => q m i) (U i)
def w581994 (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : M.Sub μ :=
  univ.inf fun k => (K k).v663963 fun _ m => p k m
end w087910

structure w256928 {C R : Type} [Preorder C] [Preorder R] (r : w141786 C R) where
  M : w961244.{0} ℚ
  U : C → M.tov747052.Sub Unit
  K : R → M.tov747052.Sub Unit
  w994005 : Monotone U
  w438100 : Monotone K
  rel_eq : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
    (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), M.rel (w270753 q (U ∘ a)) (w581994 p (K ∘ b)) = r.N b a (p * q)

namespace w256928
variable {C R C' R' : Type} [Preorder C] [Preorder R] [Preorder C'] [Preorder R']
  {r r' : w141786 C R}

abbrev Sub (ρ : w256928 r) (ι : Type) := ρ.M.tov747052.Sub ι

def pull (ρ : w256928 r) (f : C' →o C) (g : R' →o R) : w256928 (r.pull f g) where
  M := ρ.M
  U := ρ.U ∘ f
  K := ρ.K ∘ g
  w994005 := ρ.w994005.comp f.mono
  w438100 := ρ.w438100.comp g.mono
  rel_eq a b p q := ρ.rel_eq (f ∘ a) (g ∘ b) p q

def low (ρ : w256928 r) {κ : Type} [Fintype κ] (b : κ → R) : ρ.Sub Unit := univ.inf (ρ.K ∘ b)
def high (ρ : w256928 r) {ι : Type} [Fintype ι] (a : ι → C) : ρ.Sub Unit := univ.sup (ρ.U ∘ a)

inductive w003027 (ρ : w256928 r) (ρ' : w256928 r') {w568087 : Type} [Fintype w568087] (b₀ : w568087 → R) :
    ∀ (ι : Type) [Fintype ι], ρ.Sub ι → ρ'.Sub ι → Prop
  | basic {ι κ ν μ : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ] (a : ι → C) (b : κ → R)
      (q : Matrix ν ι ℚ) (p : Matrix κ ν ℚ) (m : Matrix μ ν ℚ) :
      w003027 ρ ρ' b₀ μ ((w270753 q (ρ.U ∘ a) ⊓ w581994 p (ρ.K ∘ b)).map m ⊔ (ρ.low b₀).pow μ)
        ((w270753 q (ρ'.U ∘ a) ⊓ w581994 p (ρ'.K ∘ b)).map m ⊔ (ρ'.low b₀).pow μ)
  | sup {ι : Type} [Fintype ι] {A B A' B'} : w003027 ρ ρ' b₀ ι A A' → w003027 ρ ρ' b₀ ι B B' →
      w003027 ρ ρ' b₀ ι (A ⊔ B) (A' ⊔ B')
  | inf {ι : Type} [Fintype ι] {A B A' B'} : w003027 ρ ρ' b₀ ι A A' → w003027 ρ ρ' b₀ ι B B' →
      w003027 ρ ρ' b₀ ι (A ⊓ B) (A' ⊓ B')
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A A'} : w003027 ρ ρ' b₀ ι A A' →
      w003027 ρ ρ' b₀ κ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ)
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A A' B B'} :
      w003027 ρ ρ' b₀ ι A A' →
      w003027 ρ ρ' b₀ κ B B' → w003027 ρ ρ' b₀ ι (A ⊓ B.v663963 t) (A' ⊓ B'.v663963 t)
  | lim {ι : Type} [Fintype ι] {A : ℕ → ρ.Sub ι} {A' : ℕ → ρ'.Sub ι} {B B'} :
      (∀ n, w003027 ρ ρ' b₀ ι (A n) (A' n)) →
      Tendsto (fun n => ρ.M.rel (A n) B + ρ.M.rel B (A n)) atTop (𝓝 0) →
      Tendsto (fun n => ρ'.M.rel (A' n) B' + ρ'.M.rel B' (A' n)) atTop (𝓝 0) → w003027 ρ ρ' b₀ ι B B'

open Classical in
def v036057 {C R : Type} {r : w879198 C R} (ρ : w256928 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) : ρ.Sub Unit :=
  if h : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G then h.choose else ⊤

end w256928
end w357961.v174784
