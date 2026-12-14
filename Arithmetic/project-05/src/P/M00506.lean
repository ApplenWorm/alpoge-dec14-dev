module

public import P.M22201
public import Q.M29380
import P.M64093

@[expose] public section

open Finset Filter Topology

namespace w357961

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace v412880
variable {P Q : Type} (F : v412880 P)

@[ext] theorem ext {F G : v412880 P} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr

private theorem v511997 (y : V → P) : F.val (w156992 (v294081.v122109 V) y) = 0 := by
  have h0 := v294081.one_ne_zero' (V := V)
  have h1 : v949032 (w595371 (v294081.v122109 V) (v294081.v122109 V)) (v294081.v122109 V) :=
    v949032.sub' (fun _ _ => ()) fun _ => by simp [w595371, v294081.v122109]
  have h2 : v949032 (v294081.v122109 V) (w595371 (v294081.v122109 V) (v294081.v122109 V)) :=
    v949032.sub' (fun _ _ => ((), ())) fun _ => by simp [w595371, v294081.v122109]
  have := le_antisymm (F.mono _ _ y h1 (w085598 h0 h0)) (F.mono _ _ y h2 h0)
  rw [F.mul _ _ y h0 h0] at this
  linarith

private theorem w918901 [IsEmpty V] (T : (∀ v, X v) → ℚ) (y : V → P) : F.val (w156992 T y) = 0 :=
  F.w995867 T y fun u => isEmptyElim u

private theorem w721763 (T : (∀ v, X v) → ℚ) (y : V → P) : 0 ≤ F.val (w156992 T y) := by
  by_cases hT : T = 0
  · rw [hT, F.zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.w918901]
  have h : v949032 (v294081.v122109 V) T := by
    convert v949032.v376523 (X := fun _ : V => Unit) (fun _ _ => 1) hT using 1
    funext x; simp [v294081.v122109]
  exact (F.v511997 y).symm.trans_le (F.mono _ _ y h v294081.one_ne_zero')

theorem v479103 (x : w048932 P) : 0 ≤ F.val x := F.w721763 x.T x.y

theorem v163401 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : v949032 S T) (y : V → P) :
    F.val (w156992 S y) ≤ F.val (w156992 T y) := by
  by_cases hS : S = 0
  · rw [hS, F.zero]; exact F.v479103 _
  · exact F.mono S T y h hS

protected theorem congr {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : w280625 S T) (y : V → P) :
    F.val (w156992 S y) = F.val (w156992 T y) := le_antisymm (F.v163401 h.1.v163401 y) (F.v163401 h.2.v163401 y)
protected theorem smul {c : ℚ} (hc : c ≠ 0) (T : (∀ v, X v) → ℚ) (y : V → P) :
    F.val (w156992 (c • T) y) = F.val (w156992 T y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.w918901, F.w918901]
  refine le_antisymm (F.v163401 (v949032.smul c T) y) (F.v163401 ?_ y)
  simpa [smul_smul, inv_mul_cancel₀ hc] using v949032.smul c⁻¹ (c • T)

theorem v904578 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) :
    F.val (w156992 (w595371 S T) y) ≤ F.val (w156992 S y) + F.val (w156992 T y) := by
  by_cases h : w595371 S T = 0
  · rw [h, F.zero]; exact add_nonneg (F.v479103 _) (F.v479103 _)
  refine (F.mul S T y ?_ ?_).le <;> rintro rfl <;> exact h (funext fun z => by simp [w595371])

private theorem w958520 {S : (∀ v, X v) → ℚ} (h : ∀ z, S z = 1) (y : V → P) : F.val (w156992 S y) = 0 :=
  le_antisymm ((F.v163401 (v949032.sub' (T := v294081.v122109 V) (fun _ _ => ()) h) y).trans (F.v511997 y).le) (F.v479103 _)

private theorem w852023 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) (s : Finset ι) :
    F.val (w156992 (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) y) = ∑ i ∈ s, F.val (w156992 (T i) y) := by
  choose t ht using fun i => Function.ne_iff.1 (h i)
  induction s using Finset.induction_on with
  | empty => exact F.w958520 (fun _ => prod_empty) y
  | insert j s hj ih =>
    have h0 : (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) ≠ 0 :=
      Function.ne_iff.2 ⟨fun v i => t i v, prod_ne_zero_iff.2 fun i _ => ht i⟩
    rw [sum_insert hj, ← ih, ← F.mul _ _ y (h j) h0]
    refine le_antisymm (F.v163401 (v949032.sub' (fun _ x => (x j, x)) fun z => ?_) y)
      (F.v163401 (v949032.sub' (fun v x => Function.update (β := fun i => X i v) x.2 j x.1) fun z => ?_) y)
    · rw [prod_insert hj]; rfl
    · simp only [prod_insert hj, w595371, Function.update_self]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      simp only [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]

protected theorem w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) :
    F.val (w156992 (w127807 T) y) = ∑ i, F.val (w156992 (T i) y) := F.w852023 T h y univ

protected theorem pow (T : (∀ v, X v) → ℚ) (y : V → P) (n : ℕ) : F.val (w156992 (w857491 n T) y) = n * F.val (w156992 T y) := by
  by_cases hT : T ≠ 0
  · rw [w591188, F.w127807 _ fun _ => hT]; simp
  obtain rfl := not_not.1 hT
  rw [F.zero, mul_zero]
  rcases n with _ | n
  · exact F.w958520 (fun _ => by simp [w857491]) y
  · rw [show w857491 (n + 1) (0 : (∀ v, X v) → ℚ) = 0 from funext fun _ => by simp [w857491], F.zero]

theorem push' [Fintype V'] [DecidableEq V'] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    F.val (w156992 (w357961.push h T) y) = F.val (w156992 T (y ∘ h)) := by
  by_cases hT : T = 0
  · subst hT; exact (F.zero y).trans (F.zero _).symm
  · exact F.push h T y hT

theorem w493881 [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (h : V → V')
    (S : (∀ v, X' v) → ℚ) (T : (∀ v, X v) → ℚ) (a : ∀ v', X' v' → ℚ) (r : ∀ v, X' (h v) → X v)
    (hS : ∀ z, S z = (∏ v', a v' (z v')) * T fun v => r v (z (h v))) (y : V' → P) :
    F.val (w156992 S y) ≤ F.val (w156992 T (y ∘ h)) := by
  by_cases hT : T = 0
  · rw [show S = 0 from funext fun z => by simp [hS, hT], F.zero]; exact F.v479103 _
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← F.push' h T y]
  refine F.v163401 (v949032.v121055 a (fun v' x v => if w573381 : h v = v' then r v (w573381 ▸ x) else t v) fun z => ?_) y
  simp [hS, w357961.push]

theorem v542605 [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] {W : V ⊕ V' → Type}
    [∀ v, Fintype (W v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (hS : S ≠ 0) (hT : T ≠ 0)
    (l : ∀ v, W (.inl v) ≃ X v) (r : ∀ v, W (.inr v) ≃ X' v) (y : V ⊕ V' → P) :
    F.val (w156992 (fun z : ∀ v, W v => S (fun v => l v (z (.inl v))) * T fun v => r v (z (.inr v))) y) =
      F.val (w156992 S (y ∘ .inl)) + F.val (w156992 T (y ∘ .inr)) := by
  refine le_antisymm ?_ ?_
  · refine (F.v163401 (T := w595371 (fun z : ∀ v, W v => S fun v => l v (z (.inl v)))
      fun z : ∀ v, W v => T fun v => r v (z (.inr v))) (v949032.sub' (fun _ x => (x, x)) fun _ => rfl) y).trans ?_
    exact (F.v904578 _ _ y).trans (add_le_add
      (F.w493881 Sum.inl _ S (fun _ _ => 1) (fun v => l v) (fun _ => by simp) y)
      (F.w493881 Sum.inr _ T (fun _ _ => 1) (fun v => r v) (fun _ => by simp) y))
  · rw [← F.push' _ S, ← F.push' _ T, ← F.mul _ _ y (w081962 hS _) (w081962 hT _)]
    refine F.v163401 (v949032.sub' (fun w x => match w with
      | .inl v => (l v).symm (x.1 v)
      | .inr v => (r v).symm (x.2 v)) fun z => ?_) y
    simp [w595371, w357961.push]

private theorem w932562 {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A] (S : Finset V) (c : ℝ) (y : V → P) :
    F.val (w156992 (w472680 (A := A) S) y) = c * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.w918901 _ y
  · rw [Subsingleton.elim (w472680 (A := A) S) 0]; exact F.zero y

private theorem w525234 (y : V → P) :
    F.val (w156992 (w472680 (A := Bool) (univ : Finset V)) y) = F.g y * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm

private theorem v212005 {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (y : V → P) :
    F.val (w156992 (w472680 (A := Fin n → A) (univ : Finset V)) y) =
      n * F.val (w156992 (w472680 (A := A) (univ : Finset V)) y) := by
  rw [← F.congr (w708650 univ n) y, F.pow]

protected theorem v791575 {A : Type} [Fintype A] [DecidableEq A] (y : V → P) :
    F.val (w156992 (w472680 (A := A) (univ : Finset V)) y) = F.g y * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact F.w932562 _ _ y
  have hq : 0 < Fintype.card A := Fintype.card_pos
  have hg : 0 ≤ F.g y := div_nonneg (F.v479103 _) (Real.log_nonneg one_le_two)
  have hb := F.w525234 y
  have key : ∀ n : ℕ, |n * (F.val (w156992 (w472680 (A := A) (univ : Finset V)) y) - F.g y * Real.log (Fintype.card A))| ≤
      F.g y * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card A ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    have u1 := F.v163401 (w314150 (A := Fin k → Bool) (B := Fin n → A) univ (by simpa using h1)).v163401 y
    have w780697 := F.v163401 (w314150 (A := Fin n → A) (B := Fin (k + 1) → Bool) univ (by simpa using h2)).v163401 y
    rw [F.v212005, F.v212005, hb] at u1 w780697
    have l1 : k * Real.log 2 ≤ n * Real.log (Fintype.card A) := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
    have w079641 : n * Real.log (Fintype.card A) ≤ (k + 1 : ℕ) * Real.log 2 := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
    have m1 := mul_le_mul_of_nonneg_left l1 hg
    have w066881 := mul_le_mul_of_nonneg_left w079641 hg
    push_cast at w780697 w066881
    rw [abs_le]
    constructor <;> linarith
  have := v294081.w900554 fun n => by simpa only [abs_mul, Nat.abs_cast] using key n
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

theorem w463904 {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (y : V → P) :
    F.val (w156992 (w472680 (A := A) S) y) = (F.g fun v : S => y v) * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact F.w932562 _ _ y
  rw [← F.v791575]
  refine le_antisymm (F.w493881 Subtype.val _ _ (fun _ _ => 1) (fun _ x => x) (fun z => ?_) y) ?_
  · simp [w472680]
  · refine (F.push' Subtype.val (w472680 (A := A) (univ : Finset S)) y).symm.trans_le (F.v163401 ?_ y)
    refine v949032.sub' (fun v x => if w573381 : v ∈ S then x ⟨v, w573381⟩ else a₀) fun z => ?_
    unfold w357961.push w472680
    congr 1
    refine propext ⟨fun H u hu v w573381 => ?_, fun H u _ v _ => ?_⟩
    · simpa [hu, w573381] using H ⟨u, hu⟩ (mem_univ _) ⟨v, w573381⟩ (mem_univ _)
    · simpa using H u u.2 v v.2

theorem v881741 (y : V → P) : 0 ≤ F.g y := div_nonneg (F.v479103 _) (Real.log_nonneg one_le_two)

theorem w665324 [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y ⊆ Set.range y') :
    F.g y ≤ F.g y' := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [g, F.w918901, zero_div]; exact F.v881741 _
  choose f hf using fun v => h (Set.mem_range_self v)
  obtain rfl : y = y' ∘ f := funext fun v => (hf v).symm
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
  rw [← F.push']
  exact F.v163401 (v294081.w151218 f) y'

theorem w147027 [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y = Set.range y') :
    F.g y = F.g y' := le_antisymm (F.w665324 h.le) (F.w665324 h.ge)
theorem w273235 {A : Type} [Fintype A] [DecidableEq A] (u v : V) (y : V → P) :
    F.val (w156992 (w472680 (A := A) {u, v}) y) = F.d (y u) (y v) * Real.log (Fintype.card A) := by
  rw [F.w463904, d, F.w147027 (y' := ![y u, y v])]
  ext p
  simp [eq_comm, or_comm]

protected theorem w372561 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (y : V → P) : F.val (w156992 (w372561 en A) y) =
      ∑ e, F.d (y (en e false)) (y (en e true)) * Real.log (Fintype.card (A e)) := by
  rw [v294081.w433523]
  refine (F.w127807 _ (fun e => w842208 _) y).trans (sum_congr rfl fun e _ => F.w273235 ..)

theorem w147118 (p q : P) : 0 ≤ F.d p q := F.v881741 _
theorem w471543 (p : P) : F.d p p = 0 := by
  rw [d, g, F.w995867 _ _ fun u v => by fin_cases u <;> fin_cases v <;> rfl, zero_div]

theorem v866139 (p q : P) : F.d p q = F.d q p := F.w147027 (by ext; simp [or_comm])

theorem move (T : (∀ v, X v) → ℚ) (y : V → P) (v : V) (q : P) (A : Finset (X v)) (hA : ∀ x, T x ≠ 0 → x v ∈ A) :
    F.val (w156992 T (Function.update y v q)) ≤ F.val (w156992 T y) + Real.log A.card * F.d (y v) q := by
  have h := F.v163401 (w356815.w415167 T some v none A hA).v163401 fun w => w.elim q y
  have hy : (fun w : Option V => w.elim q y) ∘ Function.update some v none = Function.update y v q := by
    rw [Function.comp_update]; rfl
  rw [F.push', hy] at h
  refine h.trans ((F.v904578 _ _ _).trans_eq ?_)
  rw [F.push', F.w273235, Fintype.card_fin, mul_comm]
  rfl

theorem w201085 (T : (∀ v, X v) → ℚ) (y y' : V → P) (A : ∀ v, Finset (X v)) (hA : ∀ x, T x ≠ 0 → ∀ v, x v ∈ A v) :
    F.val (w156992 T y') ≤ F.val (w156992 T y) + ∑ v, Real.log (A v).card * F.d (y v) (y' v) := by
  have key : ∀ s : Finset V, F.val (w156992 T (s.piecewise y' y)) ≤
      F.val (w156992 T y) + ∑ v ∈ s, Real.log (A v).card * F.d (y v) (y' v) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s w573381 ih =>
      have := F.move T (s.piecewise y' y) v (y' v) (A v) fun x hx => hA x hx v
      rw [piecewise_eq_of_notMem _ _ _ w573381] at this
      rw [piecewise_insert, sum_insert w573381]
      linarith
  simpa using key univ

theorem w707229 (p q r : P) : F.d p r ≤ F.d p q + F.d q r := by
  have h := F.move (w472680 (A := Bool) (univ : Finset (Fin 2))) ![p, q] 1 r univ fun _ _ => mem_univ _
  have hy : Function.update ![p, q] 1 r = ![p, r] := by ext i; fin_cases i <;> rfl
  rw [hy, F.w525234, F.w525234] at h
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  simpa [d, mul_add, mul_comm] using h

theorem w657617 (y : V → P) (u v : V) : F.d (y u) (y v) ≤ F.g y := F.w665324 (by simp [Set.insert_subset_iff])

theorem w795586 (y : V → P) (p : P) : F.g y ≤ ∑ v, F.d p (y v) := by
  have h := F.w201085 (w472680 (A := Bool) (univ : Finset V)) (fun _ => p) y (fun _ => univ) fun _ _ _ => mem_univ _
  rw [F.w995867 _ (fun _ => p) fun _ _ => rfl, F.w525234, zero_add, ← mul_sum] at h
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  simpa [mul_comm] using h

private theorem v707039 (S T : (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hS : F.val (w156992 S y) ≤ b)
    (hT : F.val (w156992 T y) ≤ b) : F.val (w156992 (S + T) y) ≤ b + F.g y * Real.log 2 := by
  have hu : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.v881741 y) (Real.log_nonneg one_le_two)
  by_cases h1 : S = 0
  · rw [h1, zero_add]; linarith
  by_cases h2 : T = 0
  · rw [h2, add_zero]; linarith
  by_cases h3 : S + T = 0
  · rw [h3, F.zero]; linarith [F.v479103 (w156992 S y)]
  exact (F.add S T y h1 h2 h3).trans (add_le_add (max_le hS hT) (F.w525234 y).le)

private theorem w708854 {ι : Type} (T : ι → (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hb : 0 ≤ b) (m : ℕ)
    (s : Finset ι) (hs : s.card ≤ 2 ^ m) (h : ∀ i ∈ s, F.val (w156992 (T i) y) ≤ b) :
    F.val (w156992 (∑ i ∈ s, T i) y) ≤ b + m * (F.g y * Real.log 2) := by
  classical
  induction m generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simpa [F.zero] using hb
    · obtain rfl : s = {i} := eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => card_le_one.1 hs j hj i hi⟩
      simpa using h
  | succ m ih =>
    obtain ⟨t, w082701, ht⟩ := exists_subset_card_eq (show s.card / 2 ≤ s.card by omega)
    rw [pow_succ] at hs
    rw [← sum_sdiff w082701]
    refine (F.v707039 _ _ y (ih _ ?_ fun i hi => h i (sdiff_subset hi)) (ih _ ?_ fun i hi => h i (w082701 hi))).trans_eq ?_
    · rw [card_sdiff_of_subset w082701]; omega
    · omega
    · push_cast; ring

theorem w705154 (S T : (∀ v, X v) → ℚ) (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) (hS : S ≠ 0)
    (hT : T ≠ 0) : Real.exp (F.val (w156992 (S + T) y) / G) ≤
      Real.exp (F.val (w156992 S y) / G) + Real.exp (F.val (w156992 T y) / G) := by
  have ha := F.v479103 (w156992 S y)
  have hb := F.v479103 (w156992 T y)
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [F.w918901]
  set α := Real.exp (F.val (w156992 S y) / G) with hα
  set β := Real.exp (F.val (w156992 T y) / G) with hβ
  have hα1 : 1 ≤ α := Real.one_le_exp (by positivity)
  have w195375 : 1 ≤ β := Real.one_le_exp (by positivity)
  have hg := F.v881741 y
  refine w552359.w216611 (C := 2) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := v294081.w799316 S T n
  have w462571 : 1 ≤ (α + β) ^ n := one_le_pow₀ (by linarith)
  have w284395 : ∀ k ∈ range (n + 1), F.val (w156992 (W k) y) ≤ G * Real.log ((α + β) ^ n) := fun k hk => by
    have hC : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have h1 := (F.v163401 (hres k) y).trans ((F.v904578 _ _ y).trans (add_le_add_right (F.v904578 _ _ y) _))
    rw [F.v791575, F.pow, F.pow, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin] at h1
    have h2 : α ^ k * β ^ (n - k) * n.choose k ≤ (α + β) ^ n := by
      rw [add_pow]
      exact single_le_sum (f := fun k => α ^ k * β ^ (n - k) * n.choose k) (fun _ _ => by positivity) hk
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, hα, hβ, Real.log_exp, Real.log_exp, mul_add, mul_add, mul_left_comm G, mul_left_comm G,
      mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_right hG (Real.log_nonneg hC)
    linarith
  have h5 := F.w708854 W y (mul_nonneg h0.le (Real.log_nonneg w462571)) (Nat.log 2 (n + 1) + 1) (range (n + 1))
    (by rw [card_range]; exact (Nat.lt_pow_succ_log_self one_lt_two _).le) w284395
  have w911673 : (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1) := by
    have := Nat.pow_log_le_self 2 n.succ_ne_zero
    rw [pow_succ']
    gcongr
    exact_mod_cast this
  generalize Nat.log 2 (n + 1) + 1 = m at h5 w911673
  rw [← hW, F.pow] at h5
  have h7 : n * (F.val (w156992 (S + T) y) / G) ≤ Real.log (2 ^ m) + Real.log ((α + β) ^ n) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG (Real.log_nonneg one_le_two)) m.cast_nonneg
    rw [← mul_div_assoc, div_le_iff₀ h0, Real.log_pow 2]
    linarith
  rw [← Real.exp_nat_mul, pow_one]
  refine (Real.exp_le_exp.2 h7).trans ?_
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  gcongr

theorem w530107 {ι : Type} (s : Finset ι) (hs : s.Nonempty) (T : ι → (∀ v, X v) → ℚ) (y : V → P) {G : ℝ}
    (hG : F.g y ≤ G) (h0 : 0 < G) :
    Real.exp (F.val (w156992 (∑ i ∈ s, T i) y) / G) ≤ ∑ i ∈ s, Real.exp (F.val (w156992 (T i) y) / G) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi _ ih =>
    rw [sum_cons, sum_cons]
    refine le_trans ?_ (add_le_add_right ih _)
    by_cases h1 : T i = 0
    · rw [h1, zero_add]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    by_cases h2 : ∑ i ∈ s, T i = 0
    · rw [h2, add_zero]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    exact F.w705154 _ _ y hG h0 h1 h2

private theorem w277132 (T : (∀ v, X v) → ℚ) {y : V → P} (hg : F.g y = 0) : F.val (w156992 T y) = 0 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.w918901 T y
  have := F.v163401 (v949032.v791575 T id fun x _ => ⟨x, rfl⟩) y
  rw [F.v791575, hg, zero_mul] at this
  exact le_antisymm this (F.v479103 _)

theorem v812981 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → F.val (w156992 (T i) y) ≤ s) (h0 : ∑ i, T i ≠ 0) :
    F.val (w156992 (∑ i, T i) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hs : 0 ≤ s := (F.v479103 _).trans (h i₀ hi₀)
  have h' : ∀ i, F.val (w156992 (T i) y) ≤ s := fun i => by
    by_cases hi : T i = 0
    · rwa [hi, F.zero]
    · exact h i hi
  rcases (F.v881741 y).eq_or_lt with hg | hg
  · rw [F.w277132 _ hg.symm, ← hg, zero_mul, add_zero]; exact hs
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have h1 := (F.w530107 univ ⟨i₀, mem_univ _⟩ T y le_rfl hg).trans
    (sum_le_card_nsmul _ _ (Real.exp (s / F.g y)) fun i _ =>
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h' i) hg.le))
  rw [card_univ, nsmul_eq_mul, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hg, add_mul,
    div_mul_cancel₀ _ hg.ne'] at h1
  linarith

theorem w044907 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, F.val (w156992 (T i) y) ≤ s) :
    F.val (w156992 (w264436 T) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  obtain ⟨S, hS, hres⟩ := w397512 T
  rw [hS]
  by_cases h0 : ∑ i, S i = 0
  · rw [h0, F.zero]
    exact add_nonneg hs (mul_nonneg (F.v881741 y) (Real.log_natCast_nonneg _))
  · exact F.v812981 S y (fun i _ => (F.v163401 (hres i).v163401 y).trans (h i)) h0

theorem w072943 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) (i : ι) : F.val (w156992 (T i) y) ≤ F.val (w156992 (w264436 T) y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.w918901, F.w918901]
  · exact F.v163401 (w356815.w189308 T i).v163401 y

theorem w596918 {x : w048932 P} {N r : ℝ} (hN : x.w185712 N) (y' : x.V → P) (hr : 0 ≤ r)
    (h : ∀ v, F.d (x.y v) (y' v) ≤ r) : F.val { x with y := y' } ≤ F.val x + r * N := by
  obtain ⟨A, hA, hN⟩ := hN
  refine (F.w201085 x.T x.y y' A hA).trans (add_le_add le_rfl ?_)
  refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (Real.log_natCast_nonneg _)) ?_
  rw [← sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hN hr

theorem w273074 {x : w048932 P} {N r : ℝ} (hN : x.w185712 N) (p : P) (hr : 0 ≤ r) (h : ∀ v, F.d p (x.y v) ≤ r) :
    F.val x ≤ r * N := by
  have := F.w596918 (x := w156992 x.T fun _ => p) hN x.y hr h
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
  have : f ∘ ![p, q] = ![f p, f q] := by ext i; fin_cases i <;> rfl
  simp only [d, w155191, this]
theorem v974137.v663963 {O : w724855} {F : v412880 P} (h : F.v974137 O) (f : Q → P) : (F.v663963 f).v974137 O :=
  fun S T _ => h S T _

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

@[simp] theorem w068595 (c : ℝ) (hc : 0 ≤ c) (x : w048932 P) : (F.v563462 c hc).val x = c * F.val x := rfl
@[simp] theorem w270712 (c : ℝ) (hc : 0 ≤ c) (y : V → P) : (F.v563462 c hc).g y = c * F.g y := mul_div_assoc ..
@[simp] theorem w622924 (c : ℝ) (hc : 0 ≤ c) (p q : P) : (F.v563462 c hc).d p q = c * F.d p q := F.w270712 ..
theorem v974137.v563462 {O : w724855} {F : v412880 P} (h : F.v974137 O) (c : ℝ) (hc : 0 ≤ c) : (F.v563462 c hc).v974137 O :=
  fun S T y hS hT hS' hT' H => mul_le_mul_of_nonneg_left (h S T y hS hT hS' hT' H) hc

theorem w012947 {ι : Type*} {l : Filter ι} [l.NeBot] (G : ι → v412880 P) (f : w048932 P → ℝ)
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (f x))) :
    ∃ F : v412880 P, F.val = f ∧ ∀ O, (∀ᶠ i in l, (G i).v974137 O) → F.v974137 O := by
  refine ⟨⟨f, fun y => ?_, fun S T y H hS => ?_, fun S T y hS hT => ?_, fun e T y hT => ?_,
    fun S T y hS hT hST => ?_, fun T y hy => ?_⟩, rfl, fun O hO V X Y _ _ _ _ S T y hS hT hS0 w404670 H => ?_⟩
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).zero y).symm)
  · exact le_of_tendsto_of_tendsto' (h _) (h _) fun i => (G i).mono S T y H hS
  · exact tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i => ((G i).mul S T y hS hT).symm)
  · exact tendsto_nhds_unique (h _) ((h _).congr fun i => ((G i).push e T y hT).symm)
  · exact le_of_tendsto_of_tendsto' (h _) (((h _).max (h _)).add (h _)) fun i => (G i).add S T y hS hT hST
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).w995867 T y hy).symm)
  · exact le_of_tendsto_of_tendsto (h _) (h _) (hO.mono fun i hi => hi S T y hS hT hS0 w404670 H)

theorem w326539 {ι : Type*} (𝒰 : Ultrafilter ι) (G : ι → v412880 P)
    (h : ∀ p q, ∃ b, ∀ᶠ i in (𝒰 : Filter ι), (G i).d p q ≤ b) :
    ∃ F : v412880 P, (∀ x, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 (F.val x))) ∧
      ∀ O, (∀ᶠ i in (𝒰 : Filter ι), (G i).v974137 O) → F.v974137 O := by
  choose b hb using h
  have bdd : ∀ x : w048932 P, ∃ B, ∀ᶠ i in (𝒰 : Filter ι), (G i).val x ≤ B := fun x => by
    rcases isEmpty_or_nonempty x.V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨0, .of_forall fun i => ((G i).w918901 x.T x.y).le⟩
    refine ⟨(∑ v, |b (x.y v₀) (x.y v)|) * x.v818434, ?_⟩
    filter_upwards [eventually_all.2 fun v => hb (x.y v₀) (x.y v)] with i hi
    refine (G i).w273074 x.w099673 (x.y v₀) (sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
    exact ((hi v).trans (le_abs_self _)).trans
      (single_le_sum (f := fun v => |b (x.y v₀) (x.y v)|) (fun _ _ => abs_nonneg _) (mem_univ v))
  have lim : ∀ x : w048932 P, ∃ a, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 a) := fun x => by
    obtain ⟨B, hB⟩ := bdd x
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := 0) (b := B)).ultrafilter_le_nhds (𝒰.map fun i => (G i).val x)
      (le_principal_iff.2 (hB.mono fun i hi => ⟨(G i).v479103 x, hi⟩))
    exact ⟨a, ha⟩
  choose f hf using lim
  obtain ⟨F, rfl, hF⟩ := w012947 G f hf
  exact ⟨F, hf, hF⟩

theorem w229311 {ι : Type*} {l : Filter ι} {G : ι → v412880 P} {F : v412880 P}
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (F.val x))) (p q : P) :
    Tendsto (fun i => (G i).d p q) l (𝓝 (F.d p q)) := (h _).div_const _

open Classical in
noncomputable def w198251 (y : V → P) (G : ℝ) (T : w552359.w662671 ℚ V) : ℝ :=
  if T.f = 0 then 0 else Real.exp (F.val (w156992 T.f y) / G)

private theorem w266224 (y : V → P) (G : ℝ) {T : w552359.w662671 ℚ V} (hT : T.f ≠ 0) :
    F.w198251 y G T = Real.exp (F.val (w156992 T.f y) / G) := ite_eq_right hT

private theorem w967086 (y : V → P) (G : ℝ) {A : Type} [Fintype A] :
    F.w198251 y G (w552359.w482155 (0 : (V → A) → ℚ)) = 0 := ite_eq_left rfl

theorem w017687 [Inhabited V] (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) : w552359.w467740 (F.w198251 y G) := by
  have nn : ∀ T, 0 ≤ F.w198251 y G T := fun T => by
    unfold w198251; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
  have le : ∀ T : w552359.w662671 ℚ V, F.w198251 y G T ≤ Real.exp (F.val (w156992 T.f y) / G) := fun T => by
    unfold w198251; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
  refine ⟨⟨fun S T H => ?_, fun X _ S T => ?_, fun X _ => F.w967086 y G⟩, ?_, fun S T => ?_⟩
  · by_cases hS : S.f = 0
    · rw [w198251, ite_eq_left hS]; exact nn T
    · rw [F.w266224 y G hS, F.w266224 y G (v949032.v915263 H hS)]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (F.v163401 H y) h0.le)
  · by_cases hS : S = 0
    · rw [hS, zero_add, F.w967086, zero_add]
    by_cases hT : T = 0
    · rw [hT, add_zero, F.w967086, add_zero]
    rw [F.w266224 y G (T := w552359.w482155 S) hS, F.w266224 y G (T := w552359.w482155 T) hT]
    exact (le _).trans (F.w705154 S T y hG h0 hS hT)
  · rw [F.w266224 y G (T := 1) v294081.one_ne_zero']
    exact (congrArg (fun a => Real.exp (a / G)) (F.v511997 y)).trans (by simp)
  · by_cases h : S.f = 0 ∨ T.f = 0
    · have : (S * T).f = 0 := funext fun z => by
        show S.f _ * T.f _ = 0
        rcases h with h | h <;> simp [h]
      rw [w198251, ite_eq_left this]
      rcases h with h | h <;> simp [w198251, h]
    · obtain ⟨hS, hT⟩ := not_or.1 h
      rw [F.w266224 y G hS, F.w266224 y G hT, F.w266224 y G (T := S * T) (w085598 hS hT),
        ← Real.exp_add, ← add_div, ← F.mul _ _ y hS hT]
      rfl

theorem w094915 [Inhabited V] (y : V → P) {G : ℝ} (h0 : 0 < G) (u v : V) :
    w552359.d (F.w198251 y G) u v = F.d (y u) (y v) / G := by
  have h : w552359.w317477 ℚ Bool u v v = w472680 {u, v} := funext fun z => by
    simp [w552359.w317477, w552359.w077934, v294081.w470814]
  rw [w552359.d, w552359.g, h, F.w266224 y G (T := w552359.w482155 (w472680 {u, v})) (w842208 _), Real.log_exp,
    F.w273235, Fintype.card_bool, Nat.cast_ofNat, div_right_comm,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

theorem w121296 [Fintype P] [DecidableEq P] [Inhabited P] {φ : w552359.w662671 ℚ P → ℝ} (h : w552359.w467740 φ) :
    ∃ F : v412880 P, ∀ x : w048932 P, F.val x = Real.log (φ (w552359.w482155 (w357961.push x.y x.T))) := ⟨v294081.w305224 h, fun _ => rfl⟩

end v412880

end w357961
