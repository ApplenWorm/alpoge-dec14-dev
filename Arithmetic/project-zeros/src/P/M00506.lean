module

public import P.M22201
public import Q.M29380
import P.M64093

@[expose] public section

open Finset Filter Topology

namespace w357961

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace v412880
variable {P Q : Type} (F : v412880 P)

@[ext] theorem ext {F G : v412880 P} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr

private theorem v511997 (y : V → P) : F.val (w156992 (v294081.v122109 V) y) = 0 := by
  have h1 : v949032 (w595371 (v294081.v122109 V) (v294081.v122109 V)) (v294081.v122109 V) := v949032.sub' (fun _ _ => ()) fun _ =>
      mul_one 1
  have h2 : v949032 (v294081.v122109 V) (w595371 (v294081.v122109 V) (v294081.v122109 V)) := v949032.sub' (fun _ _ => ((), ())) fun
      _ =>
    (mul_one 1).symm
  have := F.mul _ _ y v294081.one_ne_zero' v294081.one_ne_zero'
  linarith [F.mono _ _ y h1 (w085598 v294081.one_ne_zero' v294081.one_ne_zero'), F.mono _ _ y h2
      v294081.one_ne_zero']

private theorem w918901 [IsEmpty V] (T : (∀ v, X v) → ℚ) (y : V → P) : F.val (w156992 T y) = 0 :=
  F.w995867 T y fun u => isEmptyElim u

theorem v479103 (x : w048932 P) : 0 ≤ F.val x := by
  obtain ⟨V, X, T, y⟩ := x
  by_cases hT : T = 0
  · subst hT; exact (F.zero y).ge
  rcases isEmpty_or_nonempty V with hV | hV
  · exact (w918901 F T y).ge
  have h := v949032.v376523 (fun (_ : V) (_ : Unit) => (1 : ℚ)) hT
  simp only [prod_const_one] at h
  exact (v511997 F y).ge.trans (F.mono _ _ y h v294081.one_ne_zero')

theorem v163401 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : v949032 S T) (y : V → P) :
    F.val (w156992 S y) ≤ F.val (w156992 T y) := by
  by_cases hS : S = 0
  · subst hS; rw [F.zero]; exact F.v479103 _
  exact F.mono S T y h hS

protected theorem congr {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : w280625 S T) (y : V → P) :
    F.val (w156992 S y) = F.val (w156992 T y) :=
  le_antisymm (F.v163401 h.1.v163401 y) (F.v163401 h.2.v163401 y)
protected theorem smul {c : ℚ} (hc : c ≠ 0) (T : (∀ v, X v) → ℚ) (y : V → P) :
    F.val (w156992 (c • T) y) = F.val (w156992 T y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [w918901, w918901]
  exact le_antisymm (F.v163401 (v949032.smul c T) y)
    (by simpa [smul_smul, hc] using F.v163401 (v949032.smul c⁻¹ (c • T)) y)

theorem v904578 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) :
    F.val (w156992 (w595371 S T) y) ≤ F.val (w156992 S y) + F.val (w156992 T y) := by
  by_cases hST : S = 0 ∨ T = 0
  · have : w595371 S T = 0 := by rcases hST with rfl | rfl <;> funext z <;> simp [w595371]
    rw [this, F.zero]; exact      add_nonneg (F.v479103 _) (F.v479103 _)
  push_neg at hST
  exact (F.mul S T y hST.1 hST.2).le

private theorem w958520 {S : (∀ v, X v) → ℚ} (h : ∀ z, S z = 1) (y : V → P) : F.val (w156992 S
    y) = 0 :=
  le_antisymm ((F.v163401 (v949032.sub' (T := v294081.v122109 V) (fun _ _ => ()) fun x => by simp [h, v294081.v122109])
      y).trans
    (v511997 F y).le) (F.v479103 _)

private theorem w852023 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype
    (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) (s : Finset ι) :
    F.val (w156992 (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) y) = ∑ i ∈ s, F.val (w156992 (T
        i) y) := by
  choose w hw using fun i => Function.ne_iff.1 (h i)
  have w713276 (s : Finset ι) : (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) ≠ 0 := fun
      hs => by
    obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 (congrFun hs fun v i => w i v)
    exact hw i hi
  induction s using Finset.induction_on with
  | empty => simpa using w958520 F (fun z => by simp) y
  | insert j s hj ih =>
    rw [sum_insert hj, ← ih, ← F.mul _ _ y (h j) (w713276 s)]
    refine le_antisymm (F.v163401 (v949032.sub' (fun v x => (x j, x)) fun x => ?_) y)
      (F.v163401 (v949032.sub' (fun v x => Function.update x.2 j x.1) fun x => ?_) y)
    · simp [w595371, prod_insert hj]
    · simp only [w595371, prod_insert hj, Function.update_self]
      exact congrArg _ (prod_congr rfl fun i hi => by simp [Function.update_of_ne
          (ne_of_mem_of_not_mem hi hj)])

protected theorem w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X
    i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) :
    F.val (w156992 (w127807 T) y) = ∑ i, F.val (w156992 (T i) y) :=
  w852023 F T h y univ

protected theorem pow (T : (∀ v, X v) → ℚ) (y : V → P) (n : ℕ) : F.val (w156992 (w857491 n T) y) = n * F.val
    (w156992 T y) := by
  by_cases hT : T = 0
  · subst hT
    rw [F.zero, mul_zero]
    rcases n with _ | n
    · exact w958520 F (fun z => by simp [w857491]) y
    · have : w857491 (n + 1) (0 : (∀ v, X v) → ℚ) = 0 := funext fun z => by simp [w857491]
      rw [this, F.zero]
  rw [w591188, F.w127807 _ fun _ => hT]
  simp

theorem push' [Fintype V'] [DecidableEq V'] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    F.val (w156992 (w357961.push h T) y) = F.val (w156992 T (y ∘ h)) := by
  by_cases hT : T = 0
  · subst hT
    rw [show w357961.push h (0 : (∀ v, X v) → ℚ) = 0 from rfl, F.zero, F.zero]
  exact F.push h T y hT

theorem w493881 [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (h : V →
    V')
    (S : (∀ v, X' v) → ℚ) (T : (∀ v, X v) → ℚ) (a : ∀ v', X' v' → ℚ) (r : ∀ v, X' (h v) → X v)
    (hS : ∀ z, S z = (∏ v', a v' (z v')) * T fun v => r v (z (h v))) (y : V' → P) :
    F.val (w156992 S y) ≤ F.val (w156992 T (y ∘ h)) := by
  by_cases hT : T = 0
  · have : S = 0 := funext fun z => by simp [hS, hT]
    rw [this, F.zero]; exact F.v479103 _
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← F.push']
  refine F.v163401 (v949032.v121055 a (fun v' x v => if w573381 : h v = v' then r v (w573381 ▸ x) else t v) fun z => ?_) y
  rw [hS z]; simp [w357961.push]

theorem v542605 [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] {W : V ⊕ V' →
    Type}
    [∀ v, Fintype (W v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (hS : S ≠ 0) (hT : T ≠ 0)
    (l : ∀ v, W (.inl v) ≃ X v) (r : ∀ v, W (.inr v) ≃ X' v) (y : V ⊕ V' → P) :
    F.val (w156992 (fun z : ∀ v, W v => S (fun v => l v (z (.inl v))) * T fun v => r v (z (.inr v)))
        y) =
      F.val (w156992 S (y ∘ .inl)) + F.val (w156992 T (y ∘ .inr)) := by
  apply le_antisymm
  · set S₁ : (∀ w, W w) → ℚ := fun z => S fun v => l v (z (.inl v))
    set T₁ : (∀ w, W w) → ℚ := fun z => T fun v => r v (z (.inr v))
    refine (F.v163401 (v949032.sub' (T := w595371 S₁ T₁) (fun _ x => (x, x)) fun z => rfl) y).trans
      ((F.v904578 _ _ y).trans (add_le_add ?_ ?_))
    · exact F.w493881 Sum.inl _ S (fun _ _ => 1) (fun v => l v) (fun z => by simp [S₁]) y
    · exact F.w493881 Sum.inr _ T (fun _ _ => 1) (fun v => r v) (fun z => by simp [T₁]) y
  · rw [← F.push', ← F.push', ← F.mul _ _ _ (w081962 hS _) (w081962 hT _)]
    refine F.v163401 (v949032.sub' (fun w p => match w with
      | .inl v => (l v).symm (p.1 v)
      | .inr v => (r v).symm (p.2 v)) fun z => ?_) y
    simp [w595371, w357961.push]

private theorem w932562 {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A] (S : Finset V) (c :
    ℝ) (y : V → P) :
    F.val (w156992 (w472680 (A := A) S) y) = c * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · exact w918901 F _ y
  · have : w472680 (A := A) S = 0 := funext fun z => isEmptyElim (z v)
    rw [this, F.zero]

private theorem w525234 (y : V → P) :
    F.val (w156992 (w472680 (A := Bool) (univ : Finset V)) y) = F.g y * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm

private theorem v212005 {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (y : V → P) :
    F.val (w156992 (w472680 (A := Fin n → A) (univ : Finset V)) y) =
      n * F.val (w156992 (w472680 (A := A) (univ : Finset V)) y) := by
  rw [← F.congr (w708650 _ n) y, F.pow]

protected theorem v791575 {A : Type} [Fintype A] [DecidableEq A] (y : V → P) :
    F.val (w156992 (w472680 (A := A) (univ : Finset V)) y) = F.g y * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact w932562 F _ _ y
  have hg : 0 ≤ F.g y := div_nonneg (F.v479103 _) (Real.log_nonneg one_le_two)
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (v294081.w900554 (c := F.g y * Real.log 2) fun
      n => ?_))
  obtain ⟨k, h1, h2⟩ : ∃ k, 2 ^ k ≤ Fintype.card A ^ n ∧ Fintype.card A ^ n < 2 ^ (k + 1) :=
    ⟨_, Nat.pow_log_le_self 2 (pow_ne_zero _ Fintype.card_ne_zero), Nat.lt_pow_succ_log_self
        one_lt_two _⟩
  have e1 := F.v163401 (w314150 (A := Fin k → Bool) (B := Fin n → A) univ (by simpa using h1)).v163401 y
  have e2 := F.v163401 (w314150 (A := Fin n → A) (B := Fin (k + 1) → Bool) univ (by simpa using
      h2.le)).v163401 y
  have r1 := Real.log_le_log (by positivity) (by exact_mod_cast h1 : (2 : ℝ) ^ k ≤ (Fintype.card A :
      ℝ) ^ n)
  have r2 := Real.log_le_log (by positivity) (by exact_mod_cast h2.le : (Fintype.card A : ℝ) ^ n ≤
      2 ^ (k + 1))
  rw [v212005, v212005, w525234] at e1 e2
  rw [Real.log_pow, Real.log_pow] at r1 r2
  push_cast at e2 r2
  rw [← Nat.abs_cast n, ← abs_mul, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left r2 hg, mul_le_mul_of_nonneg_left r1 hg]

theorem w463904 {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (y : V → P) :
    F.val (w156992 (w472680 (A := A) S) y) = (F.g fun v : S => y v) * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact w932562 F S _ y
  rw [← F.v791575]
  refine le_antisymm (F.w493881 Subtype.val _ _ (fun _ _ => 1) (fun _ x => x) (fun z => ?_)
      y) ?_
  · simp [w472680]
  · refine (F.push' Subtype.val _ y).symm.trans_le (F.v163401 (v949032.sub' (fun v x => if w573381 : v ∈ S then x
      ⟨v, w573381⟩ else a₀) fun z => ?_) y)
    simp +contextual [w472680, w357961.push]

theorem v881741 (y : V → P) : 0 ≤ F.g y :=
  div_nonneg (F.v479103 _) (Real.log_nonneg one_le_two)

theorem w665324 [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y ⊆ Set.range
    y') :
    F.g y ≤ F.g y' := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [v412880.g, w918901, zero_div]; exact F.v881741 y'
  choose f hf using fun v => h ⟨v, rfl⟩
  obtain rfl : y = y' ∘ f := funext fun v => (hf v).symm
  unfold v412880.g
  gcongr
  rw [← F.push']
  exact F.v163401 (v294081.w151218 f) y'

theorem w147027 [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y = Set.range
    y') :
    F.g y = F.g y' :=
  le_antisymm (F.w665324 h.le) (F.w665324 h.ge)
theorem w273235 {A : Type} [Fintype A] [DecidableEq A] (u v : V) (y : V → P) :
    F.val (w156992 (w472680 (A := A) {u, v}) y) = F.d (y u) (y v) * Real.log (Fintype.card A) := by
  rw [F.w463904, v412880.d, F.w147027 (y' := ![y u, y v])]
  ext p
  simp [Fin.exists_fin_two, eq_comm]
  exact or_comm

protected theorem w372561 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (y : V → P) : F.val (w156992
        (w372561 en A) y) =
      ∑ e, F.d (y (en e false)) (y (en e true)) * Real.log (Fintype.card (A e)) := by
  rw [v294081.w433523, F.w127807 _ fun e => w842208 _]
  simp only [F.w273235]

theorem w147118 (p q : P) : 0 ≤ F.d p q :=
  F.v881741 _
theorem w471543 (p : P) : F.d p p = 0 := by
  rw [v412880.d, v412880.g, F.w995867 _ _ fun i j => by fin_cases i <;> fin_cases j <;> rfl, zero_div]

theorem v866139 (p q : P) : F.d p q = F.d q p :=
  F.w147027 (by ext r; simp [Fin.exists_fin_two, or_comm])

theorem move (T : (∀ v, X v) → ℚ) (y : V → P) (v : V) (q : P) (A : Finset (X v)) (hA : ∀ x, T x ≠
    0 → x v ∈ A) :
    F.val (w156992 T (Function.update y v q)) ≤ F.val (w156992 T y) + Real.log A.card * F.d (y v) q := by
  have e1 : Function.update y v q = (fun w : Option V => w.elim q y) ∘ Function.update some v
      none := by
    rw [Function.comp_update]; rfl
  rw [e1, ← F.push']
  refine (F.v163401 (w356815.w415167 T some v none A hA).v163401 _).trans ((F.v904578 _ _ _).trans ?_)
  rw [F.push', F.w273235, Fintype.card_fin, mul_comm (F.d _ _)]
  rfl

theorem w201085 (T : (∀ v, X v) → ℚ) (y y' : V → P) (A : ∀ v, Finset (X v)) (hA : ∀ x, T x ≠ 0 → ∀
    v, x v ∈ A v) :
    F.val (w156992 T y') ≤ F.val (w156992 T y) + ∑ v, Real.log (A v).card * F.d (y v) (y' v) := by
  have key : ∀ s : Finset V, F.val (w156992 T (s.piecewise y' y)) ≤
      F.val (w156992 T y) + ∑ v ∈ s, Real.log (A v).card * F.d (y v) (y' v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.piecewise_insert, sum_insert ha]
      refine (F.move T _ a (y' a) (A a) fun x hx => hA x hx a).trans ?_
      rw [Finset.piecewise_eq_of_notMem _ _ _ ha]
      linarith
  simpa using key univ

theorem w707229 (p q r : P) : F.d p r ≤ F.d p q + F.d q r := by
  have h := F.move (w472680 (A := Bool) (univ : Finset (Fin 2))) ![p, q] 1 r univ fun _ _ => mem_univ
      _
  rw [show Function.update ![p, q] 1 r = ![p, r] by ext i; fin_cases i <;> simp, w525234 F,
      w525234 F] at h
  simp at h
  change F.d p r * _ ≤ F.d p q * _ + _ * F.d q r at h
  exact le_of_mul_le_mul_right (by linarith) (Real.log_pos one_lt_two)

theorem w657617 (y : V → P) (u v : V) : F.d (y u) (y v) ≤ F.g y :=
  F.w665324 (by rintro _ ⟨i, rfl⟩; fin_cases i; exacts [⟨u, rfl⟩, ⟨v, rfl⟩])

theorem w795586 (y : V → P) (p : P) : F.g y ≤ ∑ v, F.d p (y v) := by
  have h := F.w201085 (w472680 (A := Bool) (univ : Finset V)) (fun _ => p) y (fun _ => univ)
    fun _ _ _ => mem_univ _
  rw [w525234 F y, F.w995867 (w472680 (A := Bool) (univ : Finset V)) (fun _ => p) fun _ _ => rfl,
    zero_add] at h
  simp [← mul_sum] at h
  exact le_of_mul_le_mul_right (by linarith) (Real.log_pos one_lt_two)

private theorem v707039 (S T : (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hS : F.val (w156992 S y) ≤ b)
    (hT : F.val (w156992 T y) ≤ b) : F.val (w156992 (S + T) y) ≤ b + F.g y * Real.log 2 := by
  have hg : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.v881741 y) (Real.log_nonneg one_le_two)
  by_cases h1 : S = 0
  · subst h1; rw [zero_add]; linarith
  by_cases h2 : T = 0
  · subst h2; rw [add_zero]; linarith
  by_cases h3 : S + T = 0
  · rw [h3, F.zero]; linarith [F.v479103 (w156992 S y)]
  refine (F.add S T y h1 h2 h3).trans ?_
  rw [w525234]; linarith [max_le hS hT]

private theorem w708854 {ι : Type} (T : ι → (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hb : 0 ≤ b)
    (m : ℕ)
    (s : Finset ι) (hs : s.card ≤ 2 ^ m) (h : ∀ i ∈ s, F.val (w156992 (T i) y) ≤ b) :
    F.val (w156992 (∑ i ∈ s, T i) y) ≤ b + m * (F.g y * Real.log 2) := by
  classical
  induction m generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | w713276
    · rw [sum_empty, F.zero]; simpa using hb
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm (by simpa using hs) w713276.card_pos)
      simpa using h i (mem_singleton_self i)
  | succ m ih =>
    obtain ⟨t, w082701, ht⟩ := exists_subset_card_eq (Nat.div_le_self #s 2)
    rw [pow_succ] at hs
    have h1 : #(s \ t) ≤ 2 ^ m := by rw [card_sdiff_of_subset w082701]; omega
    have h2 : #t ≤ 2 ^ m := by omega
    rw [← sum_sdiff w082701]
    refine (v707039 F _ _ y (ih _ h1 fun i hi => h i (sdiff_subset hi))
      (ih _ h2 fun i hi => h i (w082701 hi))).trans_eq ?_
    push_cast; ring

theorem w705154 (S T : (∀ v, X v) → ℚ) (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) (hS :
    S ≠ 0)
    (hT : T ≠ 0) : Real.exp (F.val (w156992 (S + T) y) / G) ≤
      Real.exp (F.val (w156992 S y) / G) + Real.exp (F.val (w156992 T y) / G) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp only [w918901, zero_div, Real.exp_zero]; norm_num
  obtain ⟨a, ha⟩ : ∃ a, F.val (w156992 S y) = G * a := ⟨_, (mul_div_cancel₀ _ h0.ne').symm⟩
  obtain ⟨b, hb⟩ : ∃ b, F.val (w156992 T y) = G * b := ⟨_, (mul_div_cancel₀ _ h0.ne').symm⟩
  have ha0 : 0 ≤ a := by nlinarith [F.v479103 (w156992 S y)]
  rw [ha, hb, mul_div_cancel_left₀ _ h0.ne', mul_div_cancel_left₀ _ h0.ne']
  set L := Real.log (Real.exp a + Real.exp b)
  have hL : a ≤ L := by
    rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) (by linarith [Real.exp_pos b])
  refine w552359.w216611 (C := 2) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, w284395⟩ := v294081.w799316 S T n
  have key : ∀ k ∈ range (n + 1), F.val (w156992 (W k) y) ≤ G * (n * L) := by
    intro k hk
    refine ((F.v163401 (w284395 k) y).trans (F.v904578 _ _ y)).trans ?_
    refine (add_le_add le_rfl (F.v904578 (w857491 k S) (w857491 (n - k) T) y)).trans ?_
    rw [F.v791575, F.pow, F.pow, ha, hb, Fintype.card_coe, card_powersetCard, card_univ,
        Fintype.card_fin]
    have hC : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1
        (mem_range.1 hk))
    have c2 : Real.log (Real.exp a ^ k * Real.exp b ^ (n - k) * n.choose k) ≤ n * L := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      rw [add_pow]
      apply single_le_sum _ hk
      intros; positivity
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.log_exp, Real.log_exp] at c2
    nlinarith [mul_le_mul_of_nonneg_left c2 h0.le, mul_le_mul_of_nonneg_right hG (Real.log_nonneg
        hC)]
  have hsum := w708854 F W y (mul_nonneg h0.le (mul_nonneg n.cast_nonneg (ha0.trans hL)))
      (Nat.log 2 (n + 1) + 1) (range (n + 1))
    (by rw [card_range]; exact (Nat.lt_pow_succ_log_self one_lt_two _).le) key
  rw [← hW, F.pow] at hsum
  have hm := Real.log_le_log (by positivity) (by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 n.succ_ne_zero)
        zero_le_two :
      (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1))
  rw [Real.log_pow] at hm
  rw [pow_one, ← Real.exp_nat_mul, ← Real.exp_log (by positivity : (0 : ℝ) < 2 * (n + 1)),
    ← Real.exp_log (by positivity : 0 < Real.exp a + Real.exp b), ← Real.exp_nat_mul, ←
        Real.exp_add,
    Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ h0]
  have h5 := mul_le_mul_of_nonneg_right hG (mul_nonneg (Nat.cast_nonneg (Nat.log 2 (n + 1) + 1))
    (Real.log_nonneg one_le_two))
  push_cast at hsum hm h5
  show _ ≤ (_ + _ * L) * G
  nlinarith [mul_le_mul_of_nonneg_left hm h0.le]

theorem w530107 {ι : Type} (s : Finset ι) (hs : s.Nonempty) (T : ι → (∀ v, X v) → ℚ) (y : V →
    P) {G : ℝ}
    (hG : F.g y ≤ G) (h0 : 0 < G) :
    Real.exp (F.val (w156992 (∑ i ∈ s, T i) y) / G) ≤ ∑ i ∈ s, Real.exp (F.val (w156992 (T i) y) / G) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [sum_cons, sum_cons]
    by_cases h1 : T i = 0
    · rw [h1, zero_add, F.zero, zero_div, Real.exp_zero]; linarith
    by_cases h2 : ∑ j ∈ s, T j = 0
    · rw [h2, add_zero]
      linarith [sum_nonneg fun j (_ : j ∈ s) => (Real.exp_pos (F.val (w156992 (T j) y) / G)).le]
    exact (F.w705154 _ _ y hG h0 h1 h2).trans (add_le_add le_rfl ih)

theorem v812981 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → F.val (w156992 (T i) y) ≤ s) (h0 : ∑ i, T i ≠ 0) :
    F.val (w156992 (∑ i, T i) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, T i ≠ 0 := by by_contra! hc; exact h0 (by simp [hc])
  have hs0 : 0 ≤ s := (F.v479103 _).trans (h i hi)
  have hT (j) : F.val (w156992 (T j) y) ≤ s := by
    by_cases hj : T j = 0
    · rw [hj, F.zero]; exact hs0
    · exact h j hj
  rcases (F.v881741 y).eq_or_lt with hg0 | w453817
  · rw [← hg0, zero_mul, add_zero]
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [w918901]; exact hs0
    have := F.v163401 (v949032.v791575 (∑ i, T i) id fun x _ => ⟨x, rfl⟩) y
    rw [F.v791575, ← hg0, zero_mul] at this
    linarith
  haveI : Nonempty ι := ⟨i⟩
  have := Real.log_le_log (Real.exp_pos _) ((F.w530107 univ univ_nonempty T y le_rfl w453817).trans
    (sum_le_card_nsmul univ _ _ fun j _ => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hT j)
        w453817.le)))
  rw [Real.log_exp, card_univ, nsmul_eq_mul, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp,
    div_le_iff₀ w453817, add_mul, div_mul_cancel₀ _ w453817.ne'] at this
  linarith

theorem w044907 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, F.val (w156992 (T i) y) ≤
        s) :
    F.val (w156992 (w264436 T) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  obtain ⟨S, hS, w691372⟩ := w397512 T
  rw [hS]
  by_cases h0 : ∑ i, S i = 0
  · rw [h0, F.zero]; exact add_nonneg hs (mul_nonneg (F.v881741 y) (Real.log_natCast_nonneg _))
  exact F.v812981 S y (fun i _ => (F.v163401 (w691372 i).v163401 y).trans (h i)) h0

theorem w072943 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) (i : ι) : F.val (w156992 (T i) y) ≤ F.val (w156992 (w264436 T)
        y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [w918901, w918901]
  exact F.v163401 (w356815.w189308 T i).v163401 y

theorem w596918 {x : w048932 P} {N r : ℝ} (hN : x.w185712 N) (y' : x.V → P) (hr : 0 ≤ r)
    (h : ∀ v, F.d (x.y v) (y' v) ≤ r) : F.val { x with y := y' } ≤ F.val x + r * N := by
  obtain ⟨A, hA, hN⟩ := hN
  refine (F.w201085 x.T x.y y' A hA).trans (add_le_add le_rfl ?_)
  calc ∑ v, Real.log (A v).card * F.d (x.y v) (y' v) ≤ ∑ v, Real.log (A v).card * r :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (Real.log_natCast_nonneg _)
    _ = r * ∑ v, Real.log (A v).card := by rw [mul_sum]; simp [mul_comm]
    _ ≤ r * N := mul_le_mul_of_nonneg_left hN hr

theorem w273074 {x : w048932 P} {N r : ℝ} (hN : x.w185712 N) (p : P) (hr : 0 ≤ r) (h : ∀ v, F.d p (x.y
    v) ≤ r) :
    F.val x ≤ r * N := by
  have := F.w596918 (x := { x with y := fun _ => p }) hN x.y hr h
  rwa [F.w995867 x.T (fun _ => p) fun _ _ => rfl, zero_add] at this

def v663963 (f : Q → P) : v412880 Q where
  val x := F.val { x with y := f ∘ x.y }
  zero y := F.zero _
  mono S T y := F.mono S T _
  mul S T y := F.mul S T _
  push h T y := F.push h T _
  add S T y := F.add S T _
  w995867 T y h := F.w995867 T _ fun u v => congrArg f (h u v)

@[simp] theorem w772218 (f : Q → P) (T : (∀ v, X v) → ℚ) (y : V → Q) :
    (F.v663963 f).val (w156992 T y) = F.val (w156992 T (f ∘ y)) := rfl
@[simp] theorem w155191 (f : Q → P) (y : V → Q) : (F.v663963 f).g y = F.g (f ∘ y) := rfl
@[simp] theorem w153851 (f : Q → P) (p q : Q) : (F.v663963 f).d p q = F.d (f p) (f q) := by
  unfold v412880.d
  rw [w155191]
  congr 1
  ext i; fin_cases i <;> rfl
theorem v974137.v663963 {O : w724855} {F : v412880 P} (h : F.v974137 O) (f : Q → P) : (F.v663963 f).v974137 O := by
  intro V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact h S T (f ∘ y) h1 h2 h3 h4 h5

def v563462 (c : ℝ) (hc : 0 ≤ c) : v412880 P where
  val x := c * F.val x
  zero y := by rw [F.zero, mul_zero]
  mono S T y h h0 := mul_le_mul_of_nonneg_left (F.mono S T y h h0) hc
  mul S T y hS hT := by rw [F.mul S T y hS hT, mul_add]
  push h T y h0 := by rw [F.push h T y h0]
  add S T y hS hT h := by
    have := mul_le_mul_of_nonneg_left (F.add S T y hS hT h) hc
    rwa [mul_add, mul_max_of_nonneg _ _ hc] at this
  w995867 T y h := by rw [F.w995867 T y h, mul_zero]

@[simp] theorem w068595 (c : ℝ) (hc : 0 ≤ c) (x : w048932 P) : (F.v563462 c hc).val x = c * F.val
    x := rfl
@[simp] theorem w270712 (c : ℝ) (hc : 0 ≤ c) (y : V → P) : (F.v563462 c hc).g y = c * F.g y :=
  mul_div_assoc _ _ _
@[simp] theorem w622924 (c : ℝ) (hc : 0 ≤ c) (p q : P) : (F.v563462 c hc).d p q = c * F.d p q :=
  F.w270712 c hc ![p, q]
theorem v974137.v563462 {O : w724855} {F : v412880 P} (h : F.v974137 O) (c : ℝ) (hc : 0 ≤ c) : (F.v563462 c hc).v974137
    O := by
  intro V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact mul_le_mul_of_nonneg_left (h S T y h1 h2 h3 h4 h5) hc

theorem w012947 {ι : Type*} {l : Filter ι} [l.NeBot] (G : ι → v412880 P) (f : w048932 P → ℝ)
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (f x))) :
    ∃ F : v412880 P, F.val = f ∧ ∀ O, (∀ᶠ i in l, (G i).v974137 O) → F.v974137 O := by
  refine ⟨⟨f, fun y => tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).zero
      y).symm),
    fun S T y hST hS => le_of_tendsto_of_tendsto' (h _) (h _) fun i => (G i).mono S T y hST hS,
    fun S T y hS hT => tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i => ((G i).mul S T y
        hS hT).symm),
    fun k T y hT => tendsto_nhds_unique (h _) ((h _).congr fun i => ((G i).push k T y hT).symm),
    fun S T y hS hT hST => le_of_tendsto_of_tendsto' (h _) (((h _).max (h _)).add (h _))
      fun i => (G i).add S T y hS hT hST,
    fun T y hy => tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).w995867 T y
        hy).symm)⟩,
    rfl, ?_⟩
  intro O hO V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact le_of_tendsto_of_tendsto (h _) (h _) (hO.mono fun i hi => hi S T y h1 h2 h3 h4 h5)

theorem w326539 {ι : Type*} (𝒰 : Ultrafilter ι) (G : ι → v412880 P)
    (h : ∀ p q, ∃ b, ∀ᶠ i in (𝒰 : Filter ι), (G i).d p q ≤ b) :
    ∃ F : v412880 P, (∀ x, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 (F.val x))) ∧
      ∀ O, (∀ᶠ i in (𝒰 : Filter ι), (G i).v974137 O) → F.v974137 O := by
  choose b hb using h
  have hlim (x : w048932 P) : ∃ a, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 a) := by
    obtain ⟨R, hR⟩ : ∃ R, ∀ᶠ i in (𝒰 : Filter ι), (G i).val x ∈ Set.Icc 0 R := by
      rcases isEmpty_or_nonempty x.V with hV | ⟨⟨v₀⟩⟩
      · exact ⟨0, .of_forall fun i => ⟨(G i).v479103 x, ((G i).w995867 x.T x.y fun u => isEmptyElim
          u).le⟩⟩
      refine ⟨(∑ v, |b (x.y v₀) (x.y v)|) * x.v818434,
        (eventually_all.2 fun v => hb (x.y v₀) (x.y v)).mono fun i hi => ⟨(G i).v479103 x, ?_⟩⟩
      exact (G i).w273074 x.w099673 (x.y v₀) (sum_nonneg fun _ _ => abs_nonneg _) fun v =>
        (hi v).trans ((le_abs_self _).trans
          (single_le_sum (f := fun v => |b (x.y v₀) (x.y v)|) (fun _ _ => abs_nonneg _) (mem_univ
              v)))
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun i => (G i).val x)
      (by rwa [Ultrafilter.coe_map, le_principal_iff])
    exact ⟨a, by rwa [Ultrafilter.coe_map] at ha⟩
  choose f hf using hlim
  obtain ⟨F, rfl, hMod⟩ := w012947 G f hf
  exact ⟨F, hf, hMod⟩

theorem w229311 {ι : Type*} {l : Filter ι} {G : ι → v412880 P} {F : v412880 P}
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (F.val x))) (p q : P) :
    Tendsto (fun i => (G i).d p q) l (𝓝 (F.d p q)) :=
  (h _).div_const (Real.log 2)

open Classical in
noncomputable def w198251 (y : V → P) (G : ℝ) (T : w552359.w662671 ℚ V) : ℝ :=
  if T.f = 0 then 0 else Real.exp (F.val (w156992 T.f y) / G)

private theorem w266224 (y : V → P) (G : ℝ) {T : w552359.w662671 ℚ V} (hT : T.f ≠ 0) :
    F.w198251 y G T = Real.exp (F.val (w156992 T.f y) / G) := by
  rw [w198251, if_neg hT]

theorem w017687 [Inhabited V] (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) : w552359.w467740 (F.w198251
    y G) := by
  have e0 (T : w552359.w662671 ℚ V) (h : T.f = 0) : F.w198251 y G T = 0 := if_pos h
  have hnn (T : w552359.w662671 ℚ V) : 0 ≤ F.w198251 y G T := by unfold w198251; positivity
  refine {
    mono := fun S T hST => ?_
    add := fun X _ S T => ?_
    zero := fun X _ => e0 _ rfl
    one := ?_
    mul := fun S T => ?_ }
  · by_cases hS : S.f = 0
    · rw [e0 S hS]; exact hnn T
    rw [w266224 F y G hS, w266224 F y G (v949032.v915263 hST hS)]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (F.v163401 hST y) h0.le)
  · by_cases hS : S = 0
    · subst hS; rw [e0 (w552359.w482155 0) rfl, zero_add, zero_add]
    by_cases hT : T = 0
    · subst hT; rw [e0 (w552359.w482155 0) rfl, add_zero, add_zero]
    by_cases hST : S + T = 0
    · rw [e0 _ hST]; exact add_nonneg (hnn _) (hnn _)
    unfold w198251
    rw [if_neg hST, if_neg hS, if_neg hT]
    exact F.w705154 S T y hG h0 hS hT
  · rw [w266224 F y G (T := 1) v294081.one_ne_zero', show F.val (w156992 (1 : w552359.w662671 ℚ V).f y) = 0
      from
      v511997 F y, zero_div, Real.exp_zero]
  · by_cases hS : S.f = 0
    · rw [e0 S hS, zero_mul, e0]; show w552359.w595371 S.f T.f = 0; funext z; simp [w552359.w595371, hS]
    by_cases hT : T.f = 0
    · rw [e0 T hT, mul_zero, e0]; show w552359.w595371 S.f T.f = 0; funext z; simp [w552359.w595371, hT]
    rw [w266224 F y G (T := S * T) (w085598 hS hT), w266224 F y G hS, w266224 F y G hT,
      ← Real.exp_add, ← add_div]
    exact congrArg (fun t => Real.exp (t / G)) (F.mul S.f T.f y hS hT)

theorem w094915 [Inhabited V] (y : V → P) {G : ℝ} (h0 : 0 < G) (u v : V) :
    w552359.d (F.w198251 y G) u v = F.d (y u) (y v) / G := by
  have e : w552359.w317477 ℚ Bool u v v = w472680 (A := Bool) {u, v} := by
    funext z; simp [v294081.w470814, w552359.w317477, w552359.w077934]
  have w713276 : (w552359.w482155 (w552359.w317477 ℚ Bool u v v)).f ≠ 0 := by rw [e]; exact w842208 _
  have : F.val (w156992 (w552359.w482155 (w552359.w317477 ℚ Bool u v v)).f y) = F.d (y u) (y v) * Real.log 2 := by
    show F.val (w156992 (w552359.w317477 ℚ Bool u v v) y) = _
    rw [e, F.w273235, Fintype.card_bool, Nat.cast_ofNat]
  rw [w552359.d, w552359.g, w266224 F y G w713276, Real.log_exp, this]
  have := Real.log_pos one_lt_two
  field_simp

theorem w121296 [Fintype P] [DecidableEq P] [Inhabited P] {φ : w552359.w662671 ℚ P → ℝ} (h :
    w552359.w467740 φ) :
    ∃ F : v412880 P, ∀ x : w048932 P, F.val x = Real.log (φ (w552359.w482155 (w357961.push x.y x.T))) :=
  ⟨v294081.w305224 h, fun x => rfl⟩

end v412880

end w357961
