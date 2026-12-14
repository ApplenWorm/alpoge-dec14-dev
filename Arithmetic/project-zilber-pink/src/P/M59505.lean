module

public import P.M81685
import P.M39137
import P.M92571

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]

theorem w121640 (c : ℝ) : w023178 (L := L) fun a => if a ≤ c then ⊤ else ⊥ :=
  w658596.w121640 c
def const (c : ℝ) : w560912 L := v376620 (fun a => if a ≤ c then ⊤ else ⊥) (w121640 c)
theorem w839220 (S : L) : w023178 fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  w658596.w839220 S
def v777704 (S : L) : w560912 L := v376620 (fun a => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (w839220 S)
theorem w395264 (x : w560912 L) (c : ℝ) : w023178 fun a => x.step (a - c) :=
  w658596.w395264 x c
def v933416 (x : w560912 L) (c : ℝ) : w560912 L := v376620 (fun a => x.step (a - c)) (w395264 x c)
theorem w778089 (t : ℝ≥0) (x : w560912 L) :
    w023178 fun a => if t = 0 then (const 0 : w560912 L).step a else x.step (a / t) := by
  by_cases h : t = 0
  · simpa only [if_pos h] using (const 0 : w560912 L).w567275
  · simpa only [if_neg h] using
      w658596.w191469 x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h))
def v563462 (t : ℝ≥0) (x : w560912 L) : w560912 L :=
  v376620 (fun a => if t = 0 then (const 0 : w560912 L).step a else x.step (a / t)) (w778089 t x)
theorem w023732 (A : ℝ≥0) (x : w560912 L) :
    w023178 fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ :=
  w658596.w023732 A x
def v311397 (A : ℝ≥0) (x : w560912 L) : w560912 L :=
  v376620 (fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (w023732 A x)
theorem w938322 (δ θ : ℝ) (hδ : 0 < δ) (x : w560912 L) :
    w023178 fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  w658596.w938322 θ hδ x
def v189190 (δ θ : ℝ) (hδ : 0 < δ) (x : w560912 L) : w560912 L :=
  v376620 (fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉)) (w938322 δ θ hδ x)
private theorem w415637 {L' : Type*} [w694147 L'] {f : L →o L'} (w573381 : ∀ a, val (f a) = val a) :
    f ⊥ = ⊥ :=
  w694147.w974805 ((w573381 ⊥).trans_le w694147.val_bot.le)
theorem w146323 {L' : Type*} [w694147 L'] (f : L →o L') (w573381 : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (x : w560912 L) : w023178 fun a => f (x.step a) :=
  w658596.w932897 f.monotone (C := 1) (fun a b _ => by simp [w573381]) ht
    (w415637 w573381) x
def v470658 {L' : Type*} [w694147 L'] (f : L →o L') (w573381 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : w560912 L) : w560912 L' := v376620 (fun a => f (x.step a)) (w146323 f w573381 ht x)
theorem w932897 {L' : Type*} [w694147 L'] (f : L →o L') (C : ℝ)
    (w573381 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (x : w560912 L) :
    w023178 fun a => f (x.step a) :=
  w658596.w932897 f.monotone w573381 ht hb x
def w134097 {L' : Type*} [w694147 L'] (f : L →o L') (C : ℝ)
    (w573381 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (x : w560912 L) :
    w560912 L' := v376620 (fun a => f (x.step a)) (w932897 f C w573381 ht hb x)
theorem w773254 (x y : w560912 L) :
    w023178 fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) :=
  w658596.w773254 x y
def v078602 (x y : w560912 L) : w560912 L :=
  v376620 (fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (w773254 x y)
structure w143928 (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  w127987 : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem w811403 {φ : ℝ → ℝ} (h : w143928 φ) (x : w560912 L) :
    w023178 fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.w127987.elim fun _ hC => w658596.w811403 h.mono hC x
def comp (φ : ℝ → ℝ) (h : w143928 φ) (x : w560912 L) : w560912 L :=
  v376620 (fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b) (w811403 h x)
theorem w792011 {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    w023178 fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i :=
  w658596.w792011 s S β h
def v769418 {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : w560912 L :=
  v376620 (fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (w792011 s S β h)
theorem w139707 (x y : w560912 L) : w023178 fun a => x.step a ⊔ y.step a :=
  w658596.w139707 x y
theorem w283133 (x y : w560912 L) : w023178 fun a => x.step a ⊓ y.step a :=
  w658596.w283133 x y
instance : Lattice (w560912 L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := w560912.ext (funext fun a => (h a).antisymm (h' a))
  sup x y := v376620 _ (w139707 x y)
  inf x y := v376620 _ (w283133 x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
def w255355 (b a : L) [h : Fact (b ≤ a)] : L →o Set.Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem w027109 (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (w255355 b a S) - val (w255355 b a T) ≤ 1 * (val S - val T) := by
  have := (w919496.w886451 (T ⊓ a) (S ⊓ a) b).trans (w919496.w899867 T S a)
  rw [w919496.w217093 (sup_le_sup_right (inf_le_inf_right a h) b), w919496.w217093 h] at this
  simp only [w694147.w044361]
  exact (sub_sub_sub_cancel_right _ _ _).trans_le (this.trans (one_mul _).symm.le)
def v163401 (b a : L) [h : Fact (b ≤ a)] (x : w560912 L) : w560912 (Set.Icc b a) :=
  w134097 (w255355 b a) 1 (w027109 b a) 
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x

theorem w683294 (c a : ℝ) : (const c : w560912 L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem w340612 (S : L) (a : ℝ) :
    (v777704 S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem w328518 (x : w560912 L) (c a : ℝ) : (x.v933416 c).step a = x.step (a - c) := rfl
theorem w994537 (t : ℝ≥0) (x : w560912 L) (a : ℝ) :
    (v563462 t x).step a = if t = 0 then (const 0 : w560912 L).step a else x.step (a / t) := rfl
theorem w803702 {t : ℝ≥0} (ht : t ≠ 0) (x : w560912 L) (a : ℝ) :
    (v563462 t x).step a = x.step (a / t) :=
  if_neg ht
theorem w664324 (A : ℝ≥0) (x : w560912 L) (a : ℝ) :
    (v311397 A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem w722726 (δ θ : ℝ) (hδ : 0 < δ) (x : w560912 L) (a : ℝ) :
    (v189190 δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem w040377 {L' : Type*} [w694147 L'] (f : L →o L') (w573381) (ht) (x : w560912 L) (a : ℝ) :
    (v470658 f w573381 ht x).step a = f (x.step a) := rfl
theorem w747297 {c a : ℝ} (h : a ≤ c) : (const c : w560912 L).step a = ⊤ :=
  if_pos h
theorem w185575 {c a : ℝ} (h : c < a) : (const c : w560912 L).step a = ⊥ :=
  if_neg h.not_ge
theorem w810909 (S : L) {a : ℝ} (h : a ≤ 0) : (v777704 S).step a = ⊤ :=
  if_pos h
theorem w429276 (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (v777704 S).step a = S :=
  (if_neg h₀.not_ge).trans (if_pos h₁)
theorem w768250 (S : L) {a : ℝ} (h : 1 < a) : (v777704 S).step a = ⊥ :=
  (if_neg (one_pos.trans h).not_ge).trans (if_neg h.not_ge)
@[simp] theorem w352774 (x : w560912 L) : x.v933416 0 = x := by
  ext; simp
theorem w028171 (x : w560912 L) (c d : ℝ) :
    (x.v933416 c).v933416 d = x.v933416 (c + d) := by
  ext; simp [sub_sub, add_comm]
@[simp] theorem w375665 {L' : Type*} [w694147 L'] (f : L →o L') (C w573381 ht hb) (x : w560912 L) (a : ℝ) :
    (w134097 f C w573381 ht hb x).step a = f (x.step a) := rfl
theorem w358225 (x y : w560912 L) (c : ℝ) :
    (v078602 x y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem w900059 (φ : ℝ → ℝ) (h : w143928 φ) (x : w560912 L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem w795048 {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (v769418 s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem w028727 (x y : w560912 L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem w342281 (x y : w560912 L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem w408202 (b a : L) [Fact (b ≤ a)] (x : w560912 L) (c : ℝ) :
    ((v163401 b a x).step c).1 = x.step c ⊓ a ⊔ b := rfl
theorem w014939 {x y : w560912 L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) :
    x = y :=
  le_antisymm (w658596.w333990 hD fun b hb => (h b hb).le)
    (w658596.w333990 hD fun b hb => (h b hb).ge)
theorem w454414 {x y : w560912 L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) :
    x ≤ y :=
  w658596.w333990 hD h
theorem w761673 {x : w560912 L} (hx : (Set.range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) :=
  w658596.w761673 hx
section w554195
variable {L' : Type*} [w694147 L'] (f : L →o L') (w573381 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include w573381 in
theorem w309117 : f ⊥ = ⊥ :=
  w415637 w573381
theorem w509320 (c : ℝ) : v470658 f w573381 ht (const c) = const c := by
  ext; simp [w683294, apply_ite f, ht, w415637 w573381]
theorem w051598 (S : L) : v470658 f w573381 ht (v777704 S) = v777704 (f S) := by
  ext; simp [w340612, apply_ite f, ht, w415637 w573381]
theorem w188656 (t : ℝ≥0) (x : w560912 L) :
    v470658 f w573381 ht (v563462 t x) = v563462 t (v470658 f w573381 ht x) := by
  ext; simp [w994537, w683294, apply_ite f, ht, w415637 w573381]
theorem w444383 (A : ℝ≥0) (x : w560912 L) :
    v470658 f w573381 ht (v311397 A x) = v311397 A (v470658 f w573381 ht x) := by
  ext; simp [w664324, apply_ite f, ht, w415637 w573381]
end w554195
end w560912

end w357961
