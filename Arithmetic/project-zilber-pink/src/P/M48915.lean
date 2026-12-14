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
private theorem w049889 {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => funext fun i => by cases i <;> simp [hf, hg]⟩

variable (U : A → M.Sub Unit)

theorem w071318 {d : w294455 R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ v089970 M.W d.k x = 0 ∧ v089970 M.W d.p x = y := by
  constructor
  · rintro ⟨x, ⟨hU, hk⟩, rfl⟩
    exact ⟨x, Sub.v089462.1 (Sub.w336600.1 hU), Sub.v860310.1 hk, rfl⟩
  · rintro ⟨x, hU, hk, rfl⟩
    exact ⟨x, ⟨Sub.w336600.2 (Sub.v089462.2 hU), Sub.v860310.2 hk⟩, rfl⟩

theorem w241943 (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  rw [w071318]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, fun _ => hy, w237600 y, v834731 y⟩⟩
  have one : v089970 M.W (gen a).p x = x := v834731 (ι := Unit) x
  rw [← e, one]
  exact hx ()

theorem w072148 : (v906890 ι).eval U = ⊥ := Sub.ext fun y => by
  rw [w071318, Sub.v860310]
  exact ⟨fun ⟨x, _, _, e⟩ => e ▸ w237600 x, fun e => ⟨0, nofun, w237600 _, e ▸ w237600 _⟩⟩

theorem v313462 (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  classical
  rw [w071318, Sub.v998217]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, hy, w237600 y, v834731 y⟩⟩
  rw [← e, show v089970 M.W (pow a ι).p x = x from v834731 x]; exact hx

theorem v803917 (t : Matrix κ ι R) (d : w294455 R A ι) : (d.map t).eval U = (d.eval U).map t := (Sub.v708928 t d.p _).symm

theorem w325544 (d d' : w294455 R A ι) : (d.v479243 d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [w071318, Sub.v041526, w294455.v479243, w458368, w015096, w237600, add_zero, zero_add,
    w049889]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk.1, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, rfl⟩

theorem w571995 (d : w294455 R A ι) (d' : w294455 R A κ) : (d.w530411 d').eval U = (d.eval U).w530411 (d'.eval U) := Sub.ext fun y => by
  simp only [w071318, Sub.w509559, w294455.w530411, w458368, w237600, add_zero, zero_add, w049889]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk.1, rfl⟩, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩⟩
  · rintro ⟨⟨x, hx, hk, e⟩, ⟨x', hx', hk', e'⟩⟩
    refine ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, funext fun i => ?_⟩
    cases i
    exacts [congrFun e _, congrFun e' _]

theorem w912192 (t : Matrix κ ι R) (d : w294455 R A ι) (d' : w294455 R A κ) :
    (d.w636857 t d').eval U = d.eval U ⊓ (d'.eval U).v663963 t := Sub.ext fun y => by
  simp only [Sub.v695908, Sub.v205885, w071318, w294455.w636857, w668979, w458368, w015096,
    w237600, add_zero, zero_add, w049889, w680580, w963817, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, ⟨_, fun j => hx (.inr j), hk', e.symm⟩⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, ⟨x', hx', hk', e⟩⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section w446596
theorem w542183 (a : A) : (gen a : w294455 R A Unit).w446596 := fun _ z => ⟨z, funext nofun, v834731 z⟩

omit [Fintype κ] in
theorem w446596.map {t : Matrix κ ι R} (ht : Function.Surjective (v089970 R t)) {d : w294455 R A ι} (h : d.w446596) :
    (d.map t).w446596 := fun y z => by
  obtain ⟨w, rfl⟩ := ht z
  obtain ⟨x, hx, e⟩ := h y w
  exact ⟨x, hx, (w963817 t d.p x).trans (congrArg _ e)⟩

omit [Fintype ι] [Fintype κ] in
theorem w446596.w530411 {d : w294455 R A ι} {d' : w294455 R A κ} (h : d.w446596) (h' : d'.w446596) : (d.w530411 d').w446596 := by
  unfold w294455.w446596 w294455.w530411
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl i)) (fun i => z (.inl i))
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inr i)) (fun i => z (.inr i))
  refine ⟨Sum.elim x x', ?_, ?_⟩ <;> funext i <;> cases i <;> simp [w458368, hx, hx', e, e']

theorem w446596.w636857 (t : Matrix κ ι R) {d : w294455 R A ι} {d' : w294455 R A κ} (h : d.w446596) (h' : d'.w446596) :
    (d.w636857 t d').w446596 := by
  unfold w294455.w446596 w294455.w636857
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl (.inl i))) z
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inl (.inr i))) (v089970 R t z - fun i => y (.inr i))
  refine ⟨Sum.elim x x', funext fun i => ?_, ?_⟩
  · rcases i with (i | i) | i <;> simp [w668979, w458368, w015096, w680580, w963817, hx, hx', e, e']
  · simp [w015096, e]
end w446596

theorem v145570 (d : w294455 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.w446596 → Function.Surjective (v089970 R (fromRows k p))) ∧ ∀ (M : v747052.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.v361912 (fun j => U (a j)) ⊓ v663963 k ⊥).map p := by
  let e := Fintype.equivFin d.ν
  let f := Fintype.equivFin d.μ
  let E : Unit × Fin _ ≃ d.ν := (Equiv.punitProd _).trans e.symm
  refine ⟨_, _, d.a ∘ e.symm, d.k.submatrix f.symm E, d.p.submatrix id E, fun h w => ?_, fun M U => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := h (fun i => w (.inl (f i))) (fun i => w (.inr i))
    refine ⟨x ∘ E, funext fun i => ?_⟩
    rcases i with i | i <;> simp [w668979, w041254, Function.comp_def, hx, hx']
  · refine Sub.ext fun y => ?_
    rw [w071318, Sub.v501117]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      refine ⟨x ∘ E, ⟨Sub.v089462.2 fun j => hx _, Sub.v860310.2 ?_⟩, ?_⟩
      · ext i
        simp [w041254, Function.comp_def, hk]
      · simp [w041254, Function.comp_def]
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ E.symm, fun j => ?_, funext fun i => ?_, (w041254 d.p id E x).symm⟩
      · have := Sub.v089462.1 hx (e j)
        rw [Function.comp_apply, e.symm_apply_apply] at this
        exact this
      · simpa [w041254] using congrFun (Sub.v860310.1 (Sub.v205885.1 hk)) (f i)
end w294455

theorem w658716 {R : Type} [CommRing R] (N : w738040.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.tov747052.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.w907786 ((S ⊓ v663963 k ⊥).map p) = N.w907786 (S.map (fromRows k p)) - N.w907786 (S.map k) := by
  classical
  have e : (S.map (fromRows k p)).v663963 (fromRows (0 : Matrix κ ι R) 1) = (S ⊓ v663963 k ⊥).map p := by
    refine Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨x, ⟨hx, hk⟩, e⟩ => ⟨x, hx, ?_⟩⟩
    · rw [w668979, w668979, w237600, v834731] at e
      exact ⟨x, ⟨hx, Sub.v860310.2 (funext fun i => congrFun e (.inl i))⟩, funext fun i => congrFun e (.inr i)⟩
    · rw [w668979, w668979, w237600, v834731, ← e, Sub.v860310.1 (Sub.v205885.1 hk)]
  have key := N.w852024 (fromRows (0 : Matrix κ ι R) 1) (fromCols (1 : Matrix κ κ R) 0) (fromCols (0 : Matrix ι κ R) 1)
    (fromRows (1 : Matrix κ κ R) 0) (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]; simp [fromBlocks_one])
    (by simp [fromCols_mul_fromRows]) h
  rw [e, Sub.v708928, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero] at key
  linarith

theorem w409253 {R : Type} [CommRing R] {M : w322504.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    w322504.w553964 ((S ⊓ v663963 k ⊥).map p : M.Sub ι) =
      w322504.w553964 (S.map (fromRows k p) : M.Sub _) - w322504.w553964 (S.map k : M.Sub κ) := by
  have e₁ := w322504.w361357 k S
  have e₂ := w322504.w361357 (fromRows k p) S
  have e₃ := w322504.w361357 p (S ⊓ v663963 k ⊥)
  have : S ⊓ v663963 k ⊥ ⊓ v663963 p ⊥ = S ⊓ v663963 (fromRows k p) ⊥ := Sub.ext fun x => by
    simp only [Sub.v695908, Sub.v205885, Sub.v860310, w668979, w294455.w049889, and_assoc]
  rw [this] at e₃
  linarith

end w357961.w545443
