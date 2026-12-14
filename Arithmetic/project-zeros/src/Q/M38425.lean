module
public import Q.M15940
public import Q.M19235

@[expose] public section

namespace w552359
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z]

omit [Fintype X] in
lemma v949032.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : v949032 S T) (h' : v949032 T R) : v949032 S R := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp_rw [hA, hB, Finset.mul_sum, Fintype.prod_sum, Finset.sum_mul, Finset.prod_mul_distrib,
    mul_assoc]
  exact Finset.sum_comm

omit [Fintype X] in
lemma v949032.v121055 {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : v949032 S T := by
  classical
  exact ⟨fun v x y => if y = g v x then a v x else 0, fun x => by
    simp [h, Finset.prod_ite_zero, ← funext_iff]⟩

omit [Fintype X] in
lemma v949032.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : v949032 S T := by
  exact v949032.v121055 (fun _ _ => 1) g fun x => by simp [h]

lemma v949032.v419109 (S : (V → X) → K) : v949032 S S := by
  exact v949032.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma v949032.v807956 {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : v949032 S T := by
  exact v949032.v121055 (fun v x => if v = o then a x else 1) g fun x => by simp [h]

def w595371 (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma v949032.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : v949032 S T) (h' : v949032 S' T') : v949032 (w595371 S S') (w595371 T T') := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v p q => A v p.1 q.1 * B v p.2 q.2, fun z => ?_⟩
  rw [w595371, hA, hB, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => X) fun _ => Y).symm
    _ _ fun p => ?_
  simp [w595371, Equiv.arrowProdEquivProdArrow, Finset.prod_mul_distrib] <;> ring

def w795022 (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma v949032.w216074 (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    v949032 (fun z : V → Y => ∑ t, a (z o) t * G t z) (w795022 o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · have : Nonempty V := ⟨o⟩
    exact ⟨0, fun z => by simp⟩
  refine ⟨fun v y p => if p = (if v = o then p.1 else t0, y) then
    (if v = o then a y p.1 else 1) else 0, fun z => ?_⟩
  refine Fintype.sum_of_injective (fun t v => (if v = o then t else t0, z v))
    (fun t1 t2 h => by simpa using congrFun h o) _ _ (fun w hw => ?_) fun t => ?_
  · by_contra w713276
    refine hw ⟨(w o).1, funext fun v => ?_⟩
    have w573381 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul w713276) v (Finset.mem_univ v)
    dsimp only at w573381 ⊢
    have hv' : w v = (if v = o then (w v).1 else t0, z v) :=
      Classical.byContradiction fun hc => w573381 (if_neg hc)
    rw [hv']
    by_cases hvo : v = o <;> simp [hvo]
  · dsimp only [w795022]
    rw [Fintype.prod_eq_single o]
    · simp
    intro v w573381
    simp [w573381]

lemma v949032.w585529 (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : v949032 S (w795022 o G) := by
  rw [funext h]
  exact v949032.w216074 o a G

open Classical in
noncomputable def v777704 (p : Prop) : K := if p then 1 else 0
lemma w077934 (p : Prop) [Decidable p] : (v777704 p : K) = if p then 1 else 0 := by
  by_cases hp : p <;> simp [v777704, hp]
@[simp] lemma w841908 : (v777704 True : K) = 1 := by
  simp [v777704]
@[simp] lemma w864118 : (v777704 False : K) = 0 := by
  simp [v777704]
lemma w123454 (p q : Prop) : (v777704 p * v777704 q : K) = v777704 (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [v777704, hp, hq]
lemma w781523 (p : X → Prop) : (∏ i, v777704 (p i) : K) = v777704 (∀ i, p i) := by
  classical
  simp [w077934, Fintype.prod_boole]
@[simp] lemma w963056 (a : X) (f : X → K) : ∑ i, v777704 (a = i) * f i = f a := by
  classical
  simp [w077934]
@[simp] lemma w967944 (a : X) (f : X → K) : ∑ i, v777704 (i = a) * f i = f a := by
  classical
  simp [w077934]

structure w662671 (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] w662671.fin
abbrev w482155 (f : (V → X) → K) : w662671 K V := ⟨X, f⟩
instance : Mul (w662671 K V) := ⟨fun S T => w482155 (w595371 S.f T.f)⟩
instance : One (w662671 K V) := ⟨w482155 fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => v949032 (w662671.f S) (w662671.f T)

private lemma w121695 (S T : w662671 K V) : (S * T).f = w595371 S.f T.f := rfl
private lemma w933276 : (1 : w662671 K V).f = fun _ => 1 := rfl

structure v100803 (ψ : w662671 K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (w482155 (F + G)) ≤ ψ (w482155 F) + ψ (w482155 G)
  zero : ∀ (X : Type) [Fintype X], ψ (w482155 (0 : (V → X) → K)) = 0

variable {ψ φ : w662671 K V → ℝ}

lemma v100803.v163401 (h : v100803 ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : v949032 S T) :
    ψ (w482155 S) ≤ ψ (w482155 T) := by
  exact h.mono (w482155 S) (w482155 T) H
lemma v100803.v121055 (h : v100803 ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (w482155 S) ≤ ψ (w482155 T) := by
  exact h.v163401 (v949032.sub' g H)

lemma v100803.v078602 (h : v100803 ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (w482155 (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (w482155 (F i)) := by
  classical
  refine Finset.induction_on s (by simpa using (h.zero X).le) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sum_insert hi]
  exact (h.add X _ _).trans (add_le_add le_rfl ih)

lemma v100803.v812981 (h : v100803 ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (w482155 (F i)) ≤ b) :
    ψ (w482155 G) ≤ Fintype.card ι * b := by
  obtain rfl : G = ∑ i, F i := funext fun x => by simp [hG]
  exact (h.v078602 _ F).trans ((Finset.sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma v100803.v479103 (h : v100803 ψ) (T) : 0 ≤ ψ T := by
  have := h.mono (w482155 (0 : (V → T.X) → K)) T
    (v949032.v807956 default (fun _ => 0) (fun _ x => x) fun x => by simp)
  rwa [h.zero] at this

open Classical in
lemma w993582 (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    v949032 (fun x => if x = y then F y else 0) T := by
  classical
  exact v949032.v121055 (fun v x => if x = y v then (if v = default then F y / T t else 1) else 0)
    (fun v _ => t v) fun x => by
      by_cases hx : x = y <;> simp [hx, Finset.prod_ite_zero, ← funext_iff, div_mul_cancel₀ _ ht]

lemma v100803.w236842 (h : v100803 ψ) (T : w662671 K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  exact h.v812981 (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y =>
    h.mono _ 1 (w993582 T.f y (fun _ : V → Unit => 1) (fun _ => ()) one_ne_zero)

lemma w222460 : Cone (fun T : w662671 K V => (Fintype.card (V → T.X) : ℝ)) {ψ | v100803 ψ} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun f hf U => ⟨hf.v479103 U, hf.w236842 U⟩⟩
  · have e : {ψ : w662671 K V → ℝ | v100803 ψ} = {ψ | _} ∩ ({ψ | _} ∩ {ψ | _}) :=
      Set.ext fun ψ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [e]
    simp only [Set.ofPred_forall]
    refine .inter ?_ (.inter ?_ ?_) <;> repeat refine isClosed_iInter fun _ => ?_
    exacts [isClosed_le (by fun_prop) (by fun_prop), isClosed_le (by fun_prop) (by fun_prop),
      isClosed_eq (by fun_prop) (by fun_prop)]
  · intro f hf g hg
    refine ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h), ?_, ?_⟩
    · intro X _ F G
      simp only [Pi.add_apply]
      linarith [hf.add X F G, hg.add X F G]
    · intro X _
      simp [hf.zero, hg.zero]
  · intro f hf a ha
    refine ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha, ?_, ?_⟩
    · intro X _ F G
      exact (mul_le_mul_of_nonneg_left (hf.add X F G) ha).trans_eq (mul_add _ _ _)
    · intro X _
      simp [hf.zero]
  · intro f hf S
    refine ⟨fun U U' h => hf.mono _ _ (v949032.mul (v949032.v419109 S.f) h), ?_, ?_⟩
    · intro X _ F G
      exact (hf.add _ (w595371 S.f F) (w595371 S.f G)).trans_eq'
        (congrArg (fun H => f (w482155 H)) (funext fun z => (mul_add _ _ _).symm))
    · intro X _
      exact (congrArg (fun H => f (w482155 H)) (funext fun z => mul_zero _)).trans (hf.zero _)
  · intro f hf S T U
    refine le_antisymm (hf.mono _ _ ?_) (hf.mono _ _ ?_) <;>
      exact v949032.sub' (fun _ p => (p.2.1, p.1, p.2.2)) fun x => by simp only [w121695, w595371]; ring
  · intro f hf S
    exact le_antisymm (hf.mono _ _ (v949032.sub' (fun _ p => p.1) fun x => by simp [w121695, w595371, w933276]))
      (hf.mono _ _ (v949032.sub' (fun _ a => (a, ())) fun x => by simp [w121695, w595371, w933276]))

structure w467740 (φ : w662671 K V → ℝ) : Prop extends v100803 φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem v100803.v657442 (h : v100803 ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × w662671 K V × ℝ × w662671 K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, w467740 φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨φ, ⟨hφ, w078812⟩, w860464, hm⟩ := (w222460.v036057 R).v490912 (f := ψ) ⟨h, hR⟩ h1
  refine ⟨φ, ⟨hφ, w860464, hm⟩, fun r hr => ?_⟩
  simpa [w222460.one φ hφ] using w078812 r hr 1

lemma w467740.mul' (h : w467740 φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (w482155 (w595371 S T)) = φ (w482155 S) * φ (w482155 T) := by
  exact h.mul (w482155 S) (w482155 T)

lemma w467740.v207317 (h : w467740 φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (w482155 T) := by
  rw [← h.one]
  exact h.mono 1 (w482155 T) (v949032.v807956 (S := fun _ : V → Unit => (1 : K)) default (fun _ => (T t)⁻¹)
    (fun v _ => t v) fun x => by simp [ht])

lemma w467740.w033326 (h : w467740 φ) (o : V) (a : X → K) : φ (w482155 fun z : V → X => a (z o)) ≤ 1 := by
  exact (h.mono _ 1 (v949032.v807956 (T := fun _ : V → Unit => (1 : K)) o a (fun _ _ => ())
    fun x => by simp)).trans h.one.le

def w857491 (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma w467740.pow (h : w467740 φ) (T : (V → X) → K) (n : ℕ) : φ (w482155 (w857491 n T)) = φ (w482155 T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm ((h.mono _ 1 (v949032.sub' (T := fun _ : V → Unit => (1 : K)) (fun _ _ => ())
      fun x => by simp [w857491])).trans h.one.le) (h.v207317 _ (fun _ => Fin.elim0) (by simp [w857491]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    exact le_antisymm (h.mono _ _ (v949032.sub' (fun _ z => (z 0, Fin.tail z)) fun z => by
      simp [w857491, w595371, Fin.prod_univ_succ, Fin.tail]))
      (h.mono _ _ (v949032.sub' (fun _ p => Fin.cons p.1 p.2) fun z => by
        simp [w857491, w595371, Fin.prod_univ_succ]))

end w552359
