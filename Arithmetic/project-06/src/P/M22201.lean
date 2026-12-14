module

public import P.M22871
public import P.M38461
import P.M03059

@[expose] public section

open Finset Filter Topology

namespace w357961

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem w356815.v163401 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : w356815 S T) : v949032 S T :=
  let ⟨_, hA⟩ := h; ⟨_, hA⟩

protected theorem w356815.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : w356815 S T)
    (h' : w356815 T U) : w356815 S U :=
  w702957.2 ((w702957.1 h).trans (w702957.1 h'))

protected theorem w356815.v121055 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℤ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * T fun v => g v (x v)) : w356815 S T :=
  w702957.2 (w716417.v121055 _ (fun _ _ => intCast_mem _ _) g h)

theorem w356815.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : w356815 S T :=
  w702957.2 (w716417.sub' g h)

theorem w356815.v973109 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : w356815 S T :=
  w702957.2 (w716417.v973109 e he h h0)

protected theorem w356815.v419109 (S : (∀ v, X v) → ℚ) : w356815 S S := w356815.sub' (fun _ x => x) fun _ => rfl

protected theorem w356815.w595371 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : w356815 S T) (h' : w356815 S' T') :
    w356815 (w595371 S S') (w595371 T T') :=
  w702957.2 ((w702957.1 h).w595371 (w702957.1 h'))

protected theorem w356815.w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, w356815 (S i) (T i)) :
    w356815 (w127807 S) (w127807 T) :=
  w702957.2 (w716417.w127807 fun i => w702957.1 (h i))

protected theorem w356815.w857491 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : w356815 S T) (n : ℕ) : w356815 (w857491 n S) (w857491 n T) :=
  w356815.w127807 (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem w356815.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : w356815 S T)
    (f : V → V') : w356815 (push f S) (push f T) :=
  w702957.2 ((w702957.1 h).push f)

theorem w356815.v950772 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : w356815 S T) (hT : Integral T) :
    Integral S :=
  w055783.2 ((w702957.1 h).v509008 (w055783.1 hT))

protected theorem w356815.v078602 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, w356815 (S i) T) :
    w356815 (∑ i, S i) (w357961.w595371 (w472680 (A := ι) univ) T) :=
  w702957.2 (w716417.v078602 fun i => w702957.1 (h i))

theorem w356815.w216074 {A : Type} [Fintype A] (u : V) (a : X u → A → ℤ) (G : A → (∀ v, X v) → ℚ) :
    w356815 (fun z => ∑ t, (a (z u) t : ℚ) * G t z) (w795022 u G) :=
  w702957.2 (w716417.w216074 u (fun x t => (a x t : ℚ)) (fun _ _ => intCast_mem _ _) G)

private theorem w440555 {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, (q : ℚ) * f i ∈ (⊥ : Subring ℚ) := by
  refine ⟨∏ i, (f i).den, prod_pos fun i _ => (f i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
  rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
  exact mul_mem (intCast_mem _ _) (natCast_mem _ _)

protected theorem v949032.trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : v949032 S T)
    (h' : v949032 T U) : v949032 S U :=
  w535219.2 ((w535219.1 h).trans (w535219.1 h'))

protected theorem v949032.v121055 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : v949032 S T :=
  w535219.2 (w716417.v121055 a (fun _ _ => Subring.mem_top _) g h)

theorem v949032.sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : v949032 S T := (w356815.sub' g h).v163401

protected theorem v949032.v419109 (S : (∀ v, X v) → ℚ) : v949032 S S := (w356815.v419109 S).v163401

protected theorem v949032.w595371 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : v949032 S T) (h' : v949032 S' T') : v949032 (w595371 S S') (w595371 T T') :=
  w535219.2 ((w535219.1 h).w595371 (w535219.1 h'))

protected theorem v949032.w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, v949032 (S i) (T i)) :
    v949032 (w127807 S) (w127807 T) :=
  w535219.2 (w716417.w127807 fun i => w535219.1 (h i))

protected theorem v949032.w857491 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : v949032 S T) (n : ℕ) : v949032 (w857491 n S) (w857491 n T) :=
  v949032.w127807 (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h

protected theorem v949032.push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : v949032 S T)
    (f : V → V') : v949032 (push f S) (push f T) :=
  w535219.2 ((w535219.1 h).push f)

protected theorem v949032.v078602 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, v949032 (S i) T) :
    v949032 (∑ i, S i) (w357961.w595371 (w472680 (A := ι) univ) T) :=
  w535219.2 (w716417.v078602 fun i => w535219.1 (h i))

theorem v949032.w216074 {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (G : A → (∀ v, X v) → ℚ) :
    v949032 (fun z => ∑ t, a (z u) t * G t z) (w795022 u G) :=
  w535219.2 (w716417.w216074 u a (fun _ _ => Subring.mem_top _) G)

protected theorem v949032.smul [Nonempty V] (c : ℚ) (T : (∀ v, X v) → ℚ) : v949032 (c • T) T := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact v949032.v121055 (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by simp

theorem v949032.v915263 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : v949032 S T) (hS : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain ⟨A, hA⟩ := h
  exact hS ((funext hA).trans (w684097 A))

theorem v949032.v376523 [Nonempty V] (a : ∀ v, X v → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    v949032 (fun x : ∀ v, X v => ∏ v, a v (x v)) T := by
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hT
  have h : v949032 (fun x : ∀ v, X v => ∏ v, a v (x v)) ((T y₀)⁻¹ • T) :=
    v949032.v121055 a (fun v _ => y₀ v) fun x => by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy₀, mul_one]
  exact h.trans (v949032.smul _ T)

protected theorem v949032.v791575 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (T : (∀ v, X v) → ℚ) (e : A → ∀ v, X v)
    (h : ∀ x, T x ≠ 0 → x ∈ Set.range e) : v949032 T (w472680 (A := A) (univ : Finset V)) := by
  classical
  let one : (V → Unit) → ℚ := fun _ => 1
  let c : A → ℚ := fun a => T (e a) / #{b | e b = e a}
  let S : A → (∀ v, X v) → ℚ := fun a => c a • fun x => ∏ v, if x v = e a v then 1 else 0
  have hS : ∀ a, v949032 (S a) one := fun a =>
    (v949032.smul _ _).trans (v949032.v376523 (fun v x => if x = e a v then 1 else 0) one_ne_zero)
  have hT : T = ∑ a, S a := funext fun x => by
    have w220495 : ∀ a, S a x = if e a = x then T x / #{b | e b = x} else 0 := fun a => by
      by_cases ha : e a = x
      · simp [S, c, ha]
      · obtain ⟨v, w573381⟩ := Function.ne_iff.1 ha
        simp only [S, Pi.smul_apply, smul_eq_mul, ha, ite_false]
        rw [prod_eq_zero (mem_univ v) (ite_eq_right w573381.symm), mul_zero]
    rw [Finset.sum_apply, sum_congr rfl fun a _ => w220495 a, ← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hx : T x = 0
    · simp [hx]
    obtain ⟨a, ha⟩ := h x hx
    have hcard : (#{b | e b = x} : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simpa using ha⟩)
    field_simp
  rw [hT]
  exact (v949032.v078602 hS).trans (v949032.sub' (fun _ z => z.1) fun z => mul_one _)

theorem v949032.w008011 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : v949032 S T) :
    ∃ q : ℕ, 0 < q ∧ w356815 ((q : ℚ) ^ Fintype.card V • S) T := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨q, hq, w512847⟩ := w440555 fun i : Σ v, X v × Y v => A i.1 i.2.1 i.2.2
  refine ⟨q, hq, w702957.2 ⟨fun v x y => q * A v x y, fun v x y => w512847 ⟨v, x, y⟩, funext fun x => ?_⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul, hA, w488702, prod_mul_distrib, prod_const, card_univ, mul_sum, mul_assoc]

private theorem w268995 {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ∀ u ∈ S, ∀ v ∈ S, z u = z v) : w472680 S z = 1 :=
  ite_eq_left h

private theorem w425864 {A : Type} [DecidableEq A] {S : Finset V} {z : V → A}
    (h : ¬∀ u ∈ S, ∀ v ∈ S, z u = z v) : w472680 S z = 0 :=
  ite_eq_right h

theorem w085598 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : w595371 S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, y v), mul_ne_zero hx hy⟩

theorem w388647 {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, T i ≠ 0) :
    w127807 T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (h i)
  exact Function.ne_iff.2 ⟨fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem w825182 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (n : ℕ) : w857491 n T ≠ 0 :=
  w388647 (X := fun _ : Fin n => X) fun _ => hT

theorem w081962 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (f : V → V') : push f T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun _ => x, hx⟩

theorem w842208 {A : Type} [DecidableEq A] [Nonempty A] (S : Finset V) : w472680 (A := A) S ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ => Classical.arbitrary A, by simp [w472680]⟩

protected theorem Integral.w595371 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : Integral S) (hT : Integral T) :
    Integral (w595371 S T) :=
  w055783.2 fun _ => mul_mem (w055783.1 hS _) (w055783.1 hT _)

protected theorem Integral.w127807 {ι : Type} [Fintype ι] {X : ι → V → Type} {T : ∀ i, (∀ v, X i v) → ℚ}
    (h : ∀ i, Integral (T i)) : Integral (w127807 T) :=
  w055783.2 fun _ => prod_mem fun i _ => w055783.1 (h i) _

protected theorem Integral.w857491 {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) : Integral (w857491 n T) :=
  Integral.w127807 (X := fun _ : Fin n => X) fun _ => hT

protected theorem Integral.push {T : (∀ v, X v) → ℚ} (hT : Integral T) (f : V → V') : Integral (push f T) :=
  fun _ => hT _

theorem w376850 {A : Type} [DecidableEq A] (S : Finset V) : Integral (w472680 (A := A) S) := by
  refine w055783.2 fun z => ?_
  unfold w472680
  split_ifs
  exacts [one_mem _, zero_mem _]

theorem w078311 (T : (∀ v, X v) → ℚ) : ∃ q : ℕ, 0 < q ∧ Integral ((q : ℚ) • T) :=
  let ⟨q, hq, w512847⟩ := w440555 T
  ⟨q, hq, w055783.2 w512847⟩

def w280625 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop := w356815 S T ∧ w356815 T S

theorem w280625.v230986 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, X v ≃ Y v)
    (h : ∀ x, S x = T fun v => e v (x v)) : w280625 S T :=
  ⟨w356815.sub' (fun v => e v) h, w356815.sub' (fun v => (e v).symm) fun y => by simp only [h, Equiv.apply_symm_apply]⟩

theorem w641607 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : w280625 (w595371 S T) (w595371 T S) :=
  w280625.v230986 (fun _ => Equiv.prodComm _ _) fun _ => mul_comm _ _

theorem w235153 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (U : (∀ v, Z v) → ℚ) :
    w280625 (w595371 (w595371 S T) U) (w595371 S (w595371 T U)) :=
  w280625.v230986 (fun _ => Equiv.prodAssoc _ _ _) fun _ => mul_assoc _ _ _

theorem w571527 (T : (∀ v, X v) → ℚ) (m n : ℕ) : w280625 (w857491 (m + n) T) (w595371 (w857491 m T) (w857491 n T)) :=
  w280625.v230986 (fun _ => (Fin.appendEquiv m n).symm) fun _ => Fin.prod_univ_add _

theorem w019502 (T : (∀ v, X v) → ℚ) (m n : ℕ) : w280625 (w857491 (m * n) T) (w857491 m (w857491 n T)) := by
  refine w280625.v230986
    (fun _ => (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)) fun z => ?_
  rw [w857491, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  rfl

theorem w880083 (T : (∀ v, X v) → ℚ) : w280625 (w857491 1 T) T :=
  w280625.v230986 (fun _ => Equiv.funUnique _ _) fun _ => Fin.prod_univ_one _

theorem w186045 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n : ℕ) :
    w280625 (w857491 n (w595371 S T)) (w595371 (w857491 n S) (w857491 n T)) :=
  w280625.v230986 (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) fun _ => prod_mul_distrib

theorem w314150 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B] (S : Finset V)
    (h : Fintype.card A ≤ Fintype.card B) : w356815 (w472680 (A := A) S) (w472680 (A := B) S) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine w356815.sub' (fun _ => e) fun z => ?_
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [w268995 hz, w268995 fun u hu v w573381 => congrArg e (hz u hu v w573381)]
  · rw [w425864 hz, w425864 fun h => hz fun u hu v w573381 => e.injective (h u hu v w573381)]

theorem w665476 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (S : Finset V) :
    w280625 (w595371 (w472680 (A := A) S) (w472680 (A := B) S)) (w472680 (A := A × B) S) :=
  w280625.v230986 (fun _ => Equiv.refl _) fun z => by
    simp only [w595371, w472680, Equiv.refl_apply, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one]

theorem w708650 {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (n : ℕ) :
    w280625 (w857491 n (w472680 (A := A) S)) (w472680 (A := Fin n → A) S) := by
  refine w280625.v230986 (fun _ => Equiv.refl _) fun z => ?_
  change ∏ i, w472680 S (fun v => z v i) = w472680 S z
  by_cases hz : ∀ u ∈ S, ∀ v ∈ S, z u = z v
  · rw [w268995 hz]
    exact prod_eq_one fun i _ => w268995 fun u hu v w573381 => congrFun (hz u hu v w573381) i
  · rw [w425864 hz]
    by_contra w713276
    refine hz fun u hu v w573381 => funext fun i => ?_
    by_contra hi
    exact w713276 (prod_eq_zero (mem_univ i) (w425864 fun h => hi (h u hu v w573381)))

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]

theorem w356815.w189308 [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) : w356815 (T i) (w264436 T) :=
  w356815.sub' (fun _ x => ⟨i, x⟩) fun x => (w492503 T i x).symm

theorem w356815.w482530 {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, w356815 (S i) (T i)) :
    w356815 (∑ i, S i) (w357961.w264436 T) :=
  w702957.2 (w716417.w482530 fun i => w702957.1 (h i))

theorem v949032.w482530 {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, v949032 (S i) (T i)) :
    v949032 (∑ i, S i) (w357961.w264436 T) :=
  w535219.2 (w716417.w482530 fun i => w535219.1 (h i))

protected theorem Integral.w264436 {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, Integral (T i)) : Integral (w264436 T) := by
  refine w055783.2 fun z => sum_mem fun i _ => ?_
  split_ifs
  exacts [w055783.1 (h i) _, zero_mem _]

theorem w397512 (T : ∀ i, (∀ v, W i v) → ℚ) :
    ∃ S : ι → (∀ v, Σ i, W i v) → ℚ, w264436 T = ∑ i, S i ∧ ∀ i, w356815 (S i) (T i) :=
  ⟨w135346 T, w649526 T, fun i => w356815.v973109 (fun v => Sigma.mk (β := fun i => W i v) i)
    (fun _ => sigma_mk_injective) (w312216 T i) fun _ => w514601⟩
end

def w372561 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type) [∀ e, DecidableEq (A e)]
    (z : V → ∀ e, A e) : ℚ :=
  if ∀ e, z (en e false) e = z (en e true) e then 1 else 0

theorem w356815.w386097 {A : Type} [Fintype A] [DecidableEq A] (u q : V) (G : A → (∀ v, X v) → ℚ) :
    w356815 (w795022 q G) (w357961.w595371 (w795022 u G) (w472680 (A := A) {u, q})) := by
  classical
  by_cases h : u = q
  · subst h
    exact w356815.sub' (fun _ x => (x, x.2)) fun z => by simp [w595371, w472680]
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun z => hA.elim (z q).2⟩
  obtain ⟨B, -, hB⟩ := w870678 (X := X) u q h a₀
  exact w702957.2 ⟨_, fun _ _ _ => w021805 (one_mem _) (zero_mem _), hB G⟩

theorem w356815.w415167 [Fintype V'] [DecidableEq V'] (T : (∀ v, X v) → ℚ) (f : V → V') (v : V) (q : V')
    (B : Finset (X v)) (hB : ∀ x, T x ≠ 0 → x v ∈ B) :
    w356815 (w357961.push (Function.update f v q) T)
      (w357961.w595371 (w357961.push f T) (w472680 (A := Fin B.card) {f v, q})) := by
  classical
  let e : Fin B.card → X v := fun t => B.equivFin.symm t
  let G : Fin B.card → (V' → ∀ w, X w) → ℚ := fun t z => T (Function.update (fun w => z (f w) w) v (e t))
  have w561876 : w356815 (w357961.push (Function.update f v q) T) (w795022 q G) := by
    have hsum : w357961.push (Function.update f v q) T =
        fun z => ∑ t, ((if e t = z q v then 1 else 0 : ℤ) : ℚ) * G t z := funext fun z => by
      have hz : w357961.push (Function.update f v q) T z = T (Function.update (fun w => z (f w) w) v (z q v)) := by
        refine congrArg T (funext fun w => ?_)
        by_cases hw : w = v
        · subst hw
          simp
        · simp [hw]
      rw [hz]
      by_cases hm : z q v ∈ B
      · rw [Fintype.sum_eq_single (B.equivFin ⟨_, hm⟩)]
        · simp [G, e]
        · intro t ht
          have : e t ≠ z q v := fun h => ht (B.equivFin.symm_apply_eq.1 (Subtype.ext h))
          simp [this]
      · have w713276 : ∀ t, e t ≠ z q v := fun t h => hm (h ▸ (B.equivFin.symm t).2)
        simp only [w713276, ite_false, Int.cast_zero, zero_mul, sum_const_zero]
        by_contra hT
        exact hm (by simpa using hB _ hT)
    rw [hsum]
    exact w356815.w216074 (X := fun _ : V' => ∀ w, X w) q (fun x t => if e t = x v then 1 else 0) G
  have w139991 : w356815 (w795022 (f v) G) (w357961.push f T) := by
    refine w356815.sub' (fun _ z => Function.update z.1 v (e z.2)) fun z => congrArg T (funext fun w => ?_)
    by_cases hw : w = v
    · subst hw
      simp
    · simp [hw]
  exact w561876.trans ((w356815.w386097 (f v) q G).trans (w139991.w595371 (w356815.v419109 _)))

section
variable {P : Type}

theorem w048932.w099673 (x : w048932 P) : x.w185712 x.v818434 :=
  ⟨fun _ => univ, fun _ _ _ => mem_univ _, le_rfl⟩

theorem w048932.w185712.v479103 {x : w048932 P} {N : ℝ} (h : x.w185712 N) : 0 ≤ N :=
  let ⟨_, _, hA⟩ := h
  (sum_nonneg fun _ _ => Real.log_natCast_nonneg _).trans hA

theorem w048932.w185712.mono {x : w048932 P} {N N' : ℝ} (h : x.w185712 N) (hN : N ≤ N') : x.w185712 N' :=
  let ⟨A, hs, hA⟩ := h
  ⟨A, hs, hA.trans hN⟩

theorem w048932.w185712.v720589 {T : (∀ v, X v) → ℚ} {y : V → P} {N : ℝ} (h : (w156992 T y).w185712 N) :
    ∃ A : ∀ v, Finset (X v), ∑ v, Real.log (A v).card ≤ N ∧ (∀ z, T z ≠ 0 → ∀ v, z v ∈ A v) ∧
      w280625 T fun z : ∀ v, A v => T fun v => z v := by
  obtain ⟨A, hA, hN⟩ := h
  refine ⟨A, hN, hA, w356815.v973109 (fun _ => Subtype.val) (fun _ => Subtype.val_injective) (fun _ => rfl) ?_,
    w356815.sub' (fun _ => Subtype.val) fun _ => rfl⟩
  exact fun x hx v => ⟨⟨x v, hA x hx v⟩, rfl⟩
end

end w357961
