module

public import P.M84332
import P.M47759

@[expose] public section

open Matrix
noncomputable section
namespace w357961.w545443
open v747052 v747052.Sub
universe u

structure w294455 (R A ι : Type) : Type 1 where
  {ν μ : Type}
  [w427197 : Fintype ν]
  [w225647 : Fintype μ]
  a : ν → A
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] w294455.w427197 w294455.w225647

namespace w294455
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ] {M : v747052.{u} R}

def eval (d : w294455 R A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  ((Sub.v361912 fun j => U (d.a j)).v663963 (w996693 R Prod.snd) ⊓ v663963 d.k ⊥).map d.p

def w446596 (d : w294455 R A ι) : Prop := ∀ y z, ∃ x, v089970 R d.k x = y ∧ v089970 R d.p x = z

def gen (a : A) : w294455 R A Unit := ⟨fun _ : Unit => a, (0 : Matrix Empty Unit R), 1⟩
def v906890 (ι : Type) : w294455 R A ι := ⟨(Empty.elim : Empty → A), (0 : Matrix Empty Empty R), 0⟩
open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : w294455 R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : w294455 R A ι) : w294455 R A κ := ⟨d.a, d.k, t * d.p⟩
def v479243 (d d' : w294455 R A ι) : w294455 R A ι := ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromCols d.p d'.p⟩
def w530411 (d : w294455 R A ι) (d' : w294455 R A κ) : w294455 R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
def w636857 (t : Matrix κ ι R) (d : w294455 R A ι) (d' : w294455 R A κ) : w294455 R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
variable (U : A → M.Sub Unit)

theorem w071318 {d : w294455 R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ v089970 M.W d.k x = 0 ∧ v089970 M.W d.p x = y := by
  simp only [eval, v501117, v695908, v089462, v205885, w491894, v860310, and_assoc]
  rfl

private theorem w049889 {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]

theorem w241943 (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  simp only [w071318, gen, w237600, v834731]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx (), fun hy => ⟨y, fun _ => hy, trivial, rfl⟩⟩

theorem w072148 : (v906890 ι).eval U = ⊥ := w679744 _

theorem v313462 (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  simp only [w071318, pow, w237600, v834731, v998217]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx, fun hy => ⟨y, hy, trivial, rfl⟩⟩

theorem v803917 (t : Matrix κ ι R) (d : w294455 R A ι) : (d.map t).eval U = (d.eval U).map t :=
  (Sub.v708928 ..).symm

theorem w325544 (d d' : w294455 R A ι) : (d.v479243 d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [v041526, w071318, v479243, w458368, w015096, w237600, zero_add, add_zero, w049889]
  constructor
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩

theorem w571995 (d : w294455 R A ι) (d' : w294455 R A κ) : (d.w530411 d').eval U = (d.eval U).w530411 (d'.eval U) :=
  Sub.ext fun y => by
    simp only [w509559, w071318, w530411, w458368, w237600, zero_add, add_zero, w049889]
    constructor
    · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
      exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', rfl⟩
    · rintro ⟨⟨x, hx, hk, e⟩, x', hx', hk', e'⟩
      exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, funext (Sum.forall.2 ⟨congrFun e, congrFun e'⟩)⟩

theorem w912192 (t : Matrix κ ι R) (d : w294455 R A ι) (d' : w294455 R A κ) :
    (d.w636857 t d').eval U = d.eval U ⊓ (d'.eval U).v663963 t := Sub.ext fun y => by
  simp only [v695908, v205885, w071318, w636857, w668979, w458368, w015096, w237600, w680580,
    w963817, zero_add, add_zero, w049889, add_neg_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section w446596
theorem w542183 (a : A) : (gen a : w294455 R A Unit).w446596 := fun _ z => ⟨z, funext Empty.rec, v834731 z⟩

omit [Fintype κ] in
theorem w446596.map {t : Matrix κ ι R} (ht : Function.Surjective (v089970 R t)) {d : w294455 R A ι} (h : d.w446596) :
    (d.map t).w446596 := fun y z => by
  obtain ⟨z, rfl⟩ := ht z
  obtain ⟨x, hk, rfl⟩ := h y z
  exact ⟨x, hk, w963817 ..⟩

omit [Fintype ι] [Fintype κ] in
theorem w446596.w530411 {d : w294455 R A ι} {d' : w294455 R A κ} (h : d.w446596) (h' : d'.w446596) : (d.w530411 d').w446596 := by
  change ∀ y z, ∃ x, v089970 R (fromBlocks d.k 0 0 d'.k) x = y ∧ v089970 R (fromBlocks d.p 0 0 d'.p) x = z
  simp only [w458368, w237600, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h (y ∘ .inl) (z ∘ .inl)
  obtain ⟨x', hk', hp'⟩ := h' (y ∘ .inr) (z ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', Sum.elim_comp_inl_inr, and_self]

theorem w446596.w636857 (t : Matrix κ ι R) {d : w294455 R A ι} {d' : w294455 R A κ} (h : d.w446596) (h' : d'.w446596) :
    (d.w636857 t d').w446596 := by
  change ∀ y z, ∃ x, v089970 R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p))) x = y ∧
    v089970 R (fromCols d.p (0 : Matrix ι d'.ν R)) x = z
  simp only [w668979, w458368, w015096, w237600, w680580, w963817, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ .inl) z
  obtain ⟨x', hk', hp'⟩ := h' ((y ∘ .inl) ∘ .inr) (v089970 R t z - y ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', neg_sub, add_sub_cancel, Sum.elim_comp_inl_inr, and_self]
end w446596

theorem v145570 (d : w294455 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.w446596 → Function.Surjective (v089970 R (fromRows k p))) ∧ ∀ (M : v747052.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.v361912 (fun j => U (a j)) ⊓ v663963 k ⊥).map p := by
  let a := (Fintype.equivFin d.ν).symm
  let b := (Fintype.equivFin d.μ).symm
  let e : Unit × Fin (Fintype.card d.ν) ≃ d.ν := (Equiv.uniqueProd _ _).trans a
  have back : ∀ {W : Type _} (x : d.ν → W), (x ∘ e) ∘ e.symm = x := fun x =>
    funext fun j => congrArg x (e.apply_symm_apply j)
  refine ⟨_, _, d.a ∘ a, d.k.submatrix b e, d.p.submatrix id e, fun h y => ?_, fun M U => Sub.ext fun y => ?_⟩
  · obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ b.symm) (y ∘ .inr)
    refine ⟨x ∘ e, ?_⟩
    simp only [w668979, w041254, Function.comp_assoc, e.self_comp_symm, b.symm_comp_self, hk, hp,
      Function.comp_id, Sum.elim_comp_inl_inr]
  · have kernel : ∀ z : d.μ → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
      ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
    simp only [w071318, v501117, v695908, v089462, v205885, w041254, v860310, kernel, Function.comp_id]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)
end w294455

theorem w658716 {R : Type} [CommRing R] (N : w738040.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.tov747052.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.w907786 ((S ⊓ v663963 k ⊥).map p) = N.w907786 (S.map (fromRows k p)) - N.w907786 (S.map k) := by
  classical
  have split := w738040.w852024 (μ := ι) (κ := κ) (fromRows 0 1) (fromCols 1 0) (fromCols 0 1) (fromRows 1 0)
    (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols]; simp [fromBlocks_add])
    (by simp [fromCols_mul_fromRows]) h
  have sub : (S.map (fromRows k p)).v663963 (fromRows 0 1) = (S ⊓ v663963 k ⊥).map p := Sub.ext fun y => by
    simp only [v205885, v501117, v695908, v860310, w668979, w237600, v834731, Sum.elim_eq_iff, and_assoc]
  rw [split, sub, Sub.v708928, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, add_sub_cancel_right]

theorem w409253 {R : Type} [CommRing R] {M : w322504.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    w322504.w553964 ((S ⊓ v663963 k ⊥).map p : M.Sub ι) =
      w322504.w553964 (S.map (fromRows k p) : M.Sub _) - w322504.w553964 (S.map k : M.Sub κ) := by
  have kernel : v663963 (fromRows k p) (⊥ : M.Sub _) = v663963 k ⊥ ⊓ v663963 p ⊥ := Sub.ext fun x => by
    simp [w668979, funext_iff]
  have h₁ := w322504.w361357 k S
  have h₂ := w322504.w361357 (fromRows k p) S
  have h₃ := w322504.w361357 p (S ⊓ v663963 k ⊥)
  rw [kernel, ← inf_assoc] at h₂
  linarith

end w357961.w545443
