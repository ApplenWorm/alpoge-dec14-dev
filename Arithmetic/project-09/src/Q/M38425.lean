module
public import Q.M15940
public import Q.M19235

@[expose] public section

namespace w552359
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]

omit [Fintype X] in
lemma v949032.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : v949032 S T) (h' : v949032 T R) : v949032 S R := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp only [hA, hB, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

omit [Fintype X] in
lemma v949032.v121055 {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : v949032 S T := by
  classical
  refine ⟨fun v x y => a v x * if y = g v x then 1 else 0, fun x => ?_⟩
  rw [h, Fintype.sum_eq_single (fun v => g v (x v))]
  · simp
  · intro y hy
    obtain ⟨v, w573381⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ v) (by simp [w573381]), zero_mul]

omit [Fintype X] in
lemma v949032.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : v949032 S T :=
  v949032.v121055 (fun _ _ => 1) g (by simpa using h)

lemma v949032.v419109 (S : (V → X) → K) : v949032 S S := v949032.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma v949032.v807956 {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : v949032 S T :=
  v949032.v121055 (fun v x => if v = o then a x else 1) g (by simpa using h)

def w595371 (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma v949032.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : v949032 S T) (h' : v949032 S' T') : v949032 (w595371 S S') (w595371 T T') := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x y => A v x.1 y.1 * B v x.2 y.2, fun x => ?_⟩
  rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => X) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [w595371, hA, hB, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

def w795022 (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma v949032.w216074 (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    v949032 (fun z : V → Y => ∑ t, a (z o) t * G t z) (w795022 o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => by
      have : IsEmpty (V → X × Y) := ⟨fun f => hX.elim (f o).1⟩
      simp⟩
  refine ⟨fun v s y => (if v = o then a s y.1 else if y.1 = t0 then 1 else 0) *
    if y.2 = s then 1 else 0, fun x => ?_⟩
  symm
  refine (Fintype.sum_of_injective (fun t v => (if v = o then t else t0, x v)) ?_ _ _ ?_ ?_).symm
  · intro t t' h; simpa using congrFun h o
  · intro y hy
    by_contra w713276
    refine hy ⟨(y o).1, funext fun v => ?_⟩
    have := prod_ne_zero_iff.1 (left_ne_zero_of_mul w713276) v (mem_univ v)
    by_cases w573381 : v = o
    · subst w573381; ext <;> simp_all
    · ext <;> simp_all
  · intro t
    rw [prod_eq_single o (fun v _ w573381 => by simp [w573381]) (by simp)]
    simp [w795022]

lemma v949032.w585529 (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : v949032 S (w795022 o G) := by
  rw [funext h]; exact v949032.w216074 o a G

open Classical in
noncomputable def v777704 (p : Prop) : K := if p then 1 else 0
lemma w077934 (p : Prop) [Decidable p] : (v777704 p : K) = if p then 1 else 0 := by
  unfold v777704; congr
@[simp] lemma w841908 : (v777704 True : K) = 1 := by simp [v777704]
@[simp] lemma w864118 : (v777704 False : K) = 0 := by simp [v777704]
lemma w123454 (p q : Prop) : (v777704 p * v777704 q : K) = v777704 (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma w781523 (p : X → Prop) : (∏ i, v777704 (p i) : K) = v777704 (∀ i, p i) := by
  classical
  simp only [w077934, prod_boole]; congr 1; simp
@[simp] lemma w963056 (a : X) (f : X → K) : ∑ i, v777704 (a = i) * f i = f a := by
  classical simp [w077934]
@[simp] lemma w967944 (a : X) (f : X → K) : ∑ i, v777704 (i = a) * f i = f a := by
  classical simp [w077934]

structure w662671 (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] w662671.fin
abbrev w482155 (f : (V → X) → K) : w662671 K V := ⟨X, f⟩
instance : Mul (w662671 K V) := ⟨fun S T => w482155 (w595371 S.f T.f)⟩
instance : One (w662671 K V) := ⟨w482155 fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => v949032 (w662671.f S) (w662671.f T)

structure v100803 (ψ : w662671 K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (w482155 (F + G)) ≤ ψ (w482155 F) + ψ (w482155 G)
  zero : ∀ (X : Type) [Fintype X], ψ (w482155 (0 : (V → X) → K)) = 0

variable {ψ φ : w662671 K V → ℝ}

lemma v100803.v163401 (h : v100803 ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : v949032 S T) :
    ψ (w482155 S) ≤ ψ (w482155 T) := h.mono _ _ H
lemma v100803.v121055 (h : v100803 ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (w482155 S) ≤ ψ (w482155 T) := h.v163401 (v949032.sub' g H)

lemma v100803.v078602 (h : v100803 ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (w482155 (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (w482155 (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; linarith [h.add X (F i) (∑ i ∈ s, F i)]

lemma v100803.v812981 (h : v100803 ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (w482155 (F i)) ≤ b) :
    ψ (w482155 G) ≤ Fintype.card ι * b := by
  have : G = ∑ i, F i := funext fun x => by simp [hG]
  rw [this]
  refine (h.v078602 _ _).trans ((sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma v100803.v479103 (h : v100803 ψ) (T) : 0 ≤ ψ T := by
  rw [← h.zero T.X]
  exact h.mono _ _ (v949032.v807956 default (fun _ => 0) (fun _ x => x) fun x => by simp)

open Classical in
lemma w993582 (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    v949032 (fun x => if x = y then F y else 0) T := by
  refine v949032.v121055 (fun v s => (if v = default then F y * (T t)⁻¹ else 1) * if s = y v then 1 else 0)
    (fun v _ => t v) fun x => ?_
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true, prod_boole, forall_const,
    funext_iff]
  split_ifs <;> simp [ht]

lemma v100803.w236842 (h : v100803 ψ) (T : w662671 K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  refine h.v812981 (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y => ?_
  refine h.mono _ _ ?_
  convert w993582 T.f y (1 : w662671 K V).f (fun _ => ()) one_ne_zero

lemma w222460 : Cone (fun T : w662671 K V => (Fintype.card (V → T.X) : ℝ)) {ψ | v100803 ψ} where
  closed := by
    have : {ψ : w662671 K V → ℝ | v100803 ψ} = (⋂ (S) (T) (_ : S ≼ T), {ψ | ψ S ≤ ψ T}) ∩
        (⋂ (S : w662671 K V) (G), {ψ | ψ (w482155 (S.f + G)) ≤ ψ S + ψ (w482155 G)}) ∩
        ⋂ (S : w662671 K V), {ψ | ψ (w482155 (0 : (V → S.X) → K)) = 0} := by
      ext ψ
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.mono, fun S G => h.add _ S.f G⟩, fun S => h.zero _⟩,
        fun h => ⟨h.1.1, fun X _ F G => h.1.2 (w482155 F) G, fun X _ => h.2 (w482155 (0 : (V → X) → K))⟩⟩
    rw [this]
    refine (IsClosed.inter ?_ ?_).inter ?_
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun X _ F G => by
      have := hf.add X F G; have := hg.add X F G; simp only [Pi.add_apply]; linarith,
    fun X _ => by simp [hf.zero, hg.zero]⟩
  smul f hf a ha := ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun X _ F G => by
      have := mul_le_mul_of_nonneg_left (hf.add X F G) ha
      simp only [Pi.smul_apply, smul_eq_mul]; linarith,
    fun X _ => by simp [hf.zero]⟩
  tr f hf S := ⟨fun A B h => hf.mono _ _ ((v949032.v419109 _).mul h),
    fun X _ F G => by
      have : w595371 S.f (F + G) = w595371 S.f F + w595371 S.f G := funext fun z => by simp [w595371, mul_add]
      show f (w482155 (w595371 S.f (F + G))) ≤ _
      rw [this]; exact hf.add _ _ _,
    fun X _ => by
      have : w595371 S.f (0 : (V → X) → K) = 0 := funext fun z => by simp [w595371]
      show f (w482155 (w595371 S.f (0 : (V → X) → K))) = _
      rw [this]; exact hf.zero _⟩
  comm f hf := by
    have : ∀ S T U, f (S * (T * U)) ≤ f (T * (S * U)) := fun S T U =>
      hf.mono _ _ (v949032.sub' (fun _ z => (z.2.1, z.1, z.2.2)) fun x => mul_left_comm _ _ _)
    exact fun S T U => le_antisymm (this _ _ _) (this _ _ _)
  one f hf S := le_antisymm (hf.mono _ _ (v949032.sub' (fun _ z => z.1) fun x => mul_one _))
    (hf.mono _ _ (v949032.sub' (fun _ z => (z, ())) fun x => (mul_one _).symm))
  w236842 f hf U := ⟨hf.v479103 U, hf.w236842 U⟩

structure w467740 (φ : w662671 K V → ℝ) : Prop extends v100803 φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem v100803.v657442 (h : v100803 ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × w662671 K V × ℝ × w662671 K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, w467740 φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨g, hg, g1, w656176⟩ := (w222460.v036057 R).v490912 (f := ψ) ⟨h, hR⟩ h1
  exact ⟨g, ⟨hg.1, g1, w656176⟩, fun r hr => by simpa [w656176, g1] using hg.2 r hr 1⟩

lemma w467740.mul' (h : w467740 φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (w482155 (w595371 S T)) = φ (w482155 S) * φ (w482155 T) := h.mul (w482155 S) (w482155 T)

lemma w467740.v207317 (h : w467740 φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (w482155 T) := by
  rw [← h.one]
  exact h.mono _ _ (v949032.v807956 default (fun _ => (T t)⁻¹) (fun v _ => t v) fun x =>
    (inv_mul_cancel₀ ht).symm)

lemma w467740.w033326 (h : w467740 φ) (o : V) (a : X → K) : φ (w482155 fun z : V → X => a (z o)) ≤ 1 := by
  rw [← h.one]
  exact h.mono _ _ (v949032.v807956 o a (fun _ _ => ()) fun x => (mul_one _).symm)

def w857491 (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma w467740.pow (h : w467740 φ) (T : (V → X) → K) (n : ℕ) : φ (w482155 (w857491 n T)) = φ (w482155 T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm (h.w033326 default fun _ => 1) (h.v207317 _ default (by simp [w857491]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    refine le_antisymm (h.mono _ _ (v949032.sub' (fun _ z => (z 0, Fin.tail z)) fun x => ?_))
      (h.mono _ _ (v949032.sub' (fun _ z => Fin.cons z.1 z.2) fun x => ?_)) <;>
    simp [w857491, w595371, Fin.prod_univ_succ, Fin.tail]

end w552359
