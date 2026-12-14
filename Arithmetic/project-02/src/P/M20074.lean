module

public import P.M85615
import P.M76324

@[expose] public section

open Finset Bornology MeasureTheory
noncomputable section
namespace w357961.v174784.w038478
variable {A B C : Type}

structure w480788 (pos : A → v297605) (T : Set A) (s : ℝ → A) : Prop where
  mem : ∀ θ, s θ ∈ T
  max : ∀ θ, ∀ a ∈ T, w295566 θ (pos a) ≤ w295566 θ (pos (s θ))
  w766448 : ∀ a, MeasurableSet {θ | s θ = a}

theorem w197682 (pos : A → v297605) {T : Set A} (hT : T.Finite) (w713276 : T.Nonempty) :
    ∃ s, w480788 pos T s := by
  classical
  let _ : MeasurableSpace A := ⊤
  lift T to Finset A using hT
  suffices h : ∃ s : ℝ → A, (∀ θ, s θ ∈ T) ∧ (∀ θ, ∀ a ∈ T, w295566 θ (pos a) ≤ w295566 θ (pos (s θ))) ∧
      Measurable s by
    obtain ⟨s, h1, h2, h3⟩ := h
    exact ⟨s, h1, h2, fun a => h3 (t := {a}) trivial⟩
  have hne' : T.Nonempty := w713276
  clear w713276
  induction hne' using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ => a, by simp, by simp, measurable_const⟩
  | cons a T ha _ ih =>
    obtain ⟨s, hmem, hmax, hmeas⟩ := ih
    have w181343 : MeasurableSet {θ | ∀ a' ∈ T, w295566 θ (pos a') ≤ w295566 θ (pos a)} := by
      simp only [Set.ofPred_forall]
      exact (isClosed_iInter fun a' => isClosed_iInter fun _ =>
        isClosed_le (w826420.w214060 _) (w826420.w214060 _)).measurableSet
    refine ⟨fun θ => if ∀ a' ∈ T, w295566 θ (pos a') ≤ w295566 θ (pos a) then a else s θ, fun θ => ?_,
      fun θ a' ha' => ?_, Measurable.ite w181343 measurable_const hmeas⟩
    · beta_reduce
      split_ifs
      · exact mem_cons_self a T
      · exact mem_cons_of_mem (hmem θ)
    · beta_reduce
      split_ifs with hc
      · exact (mem_cons.1 ha').elim (fun h => h ▸ le_rfl) (hc a')
      · push Not at hc
        obtain ⟨a'', ha'', hlt⟩ := hc
        exact (mem_cons.1 ha').elim (fun h => h ▸ hlt.le.trans (hmax θ a'' ha'')) (hmax θ a')

theorem w480788.v576076 {pos : A → v297605} {T : Set A} {s : ℝ → A} (h : w480788 pos T s) (hT : T.Finite) (θ : ℝ) :
    v928440 (pos '' T) θ = w295566 θ (pos (s θ)) :=
  le_antisymm (w826420.w202537 ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩ (by rintro _ ⟨a, ha, rfl⟩; exact h.max θ a ha))
    (w826420.w004513 (hT.image pos).isBounded ⟨_, h.mem θ, rfl⟩ θ)

variable (node : A → B) (pos : A → v297605) (w263723 : A → Option C) (w120581 : C → B)

def w820286 (i : C) : Set A := {a | node a = w120581 i ∧ w263723 a ≠ some i}

def Pair : Type := {j : C × A × A // w263723 j.2.1 = some j.1 ∧ j.2.2 ∈ w820286 node w263723 w120581 j.1}

variable {node w263723 w120581}

namespace Pair
variable (j : Pair node w263723 w120581)

def w730013 : C := j.1.1
def w392221 : A := j.1.2.1
def w139685 : A := j.1.2.2

theorem w695425 : w263723 j.w392221 = some j.w730013 := j.2.1
theorem w824674 : j.w139685 ∈ w820286 node w263723 w120581 j.w730013 := j.2.2

theorem ext' {j j' : Pair node w263723 w120581} (hk : j.w392221 = j'.w392221) (hx : j.w730013 = j'.w730013 → j.w139685 = j'.w139685) : j = j' := by
  have hc : j.w730013 = j'.w730013 := Option.some.inj (j.w695425.symm.trans (hk ▸ j'.w695425))
  exact Subtype.ext (Prod.ext hc (Prod.ext hk (hx hc)))

theorem v327114 [Finite A] [Finite C] : Finite (Pair node w263723 w120581) := Subtype.finite

variable (k : B → ℝ → A) (x : C → ℝ → A)

def w649299 : Set ℝ := {θ | k (node j.w392221) θ = j.w392221 ∧ x j.w730013 θ = j.w139685}

def v434556 : ℝ → ℝ := (j.w649299 k x).indicator fun θ => w295566 θ (pos j.w392221) - w295566 θ (pos j.w139685)

def v668546 : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.v434556 pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure w791470 (node : A → B) (pos : A → v297605) (w263723 : A → Option C) (w120581 : C → B) (k : B → ℝ → A)
    (x : C → ℝ → A) : Prop where
  w066481 : ∀ a i, w263723 a = some i → node a = w120581 i
  top : ∀ b, w480788 pos {a | node a = b} (k b)
  out : ∀ i, w480788 pos (w820286 node w263723 w120581 i) (x i)

namespace w791470
variable (h : w791470 node pos w263723 w120581 k x)
include h

theorem w395916 (j : Pair node w263723 w120581) : node j.w392221 = w120581 j.w730013 := h.w066481 _ _ j.w695425

theorem w670397 (j : Pair node w263723 w120581) (θ : ℝ) : 0 ≤ j.v434556 pos k x θ := by
  refine Set.indicator_nonneg (fun θ hθ => sub_nonneg.2 ?_) θ
  have := (h.top (node j.w392221)).max θ j.w139685 (j.w824674.1.trans (h.w395916 j).symm)
  rwa [hθ.1] at this

theorem w134298 (j : Pair node w263723 w120581) :
    IntervalIntegrable (j.v434556 pos k x) volume 0 (2 * Real.pi) := by
  have hm : MeasurableSet (j.w649299 k x) := ((h.top _).w766448 _).inter ((h.out _).w766448 _)
  have hi : IntervalIntegrable (fun θ => w295566 θ (pos j.w392221) - w295566 θ (pos j.w139685)) volume 0 (2 * Real.pi) :=
    ((w826420.w214060 _).fun_sub (w826420.w214060 _)).intervalIntegrable _ _
  exact ⟨hi.1.indicator hm, hi.2.indicator hm⟩

theorem v508280 (j : Pair node w263723 w120581) : 0 ≤ j.v668546 pos k x :=
  div_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => h.w670397 j θ) zero_le_two

def w526876 {b : B} {θ : ℝ} {i : C} (hi : w263723 (k b θ) = some i) : Pair node w263723 w120581 :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem w854980 {b : B} {θ : ℝ} {i : C} (hi : w263723 (k b θ) = some i) :
    (h.w526876 hi).v434556 pos k x θ = w295566 θ (pos (k b θ)) - w295566 θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  exact Set.indicator_of_mem (s := (h.w526876 hi).w649299 k x) ⟨congrArg (k · θ) hb, rfl⟩ _

theorem v407249 {b : B} {θ : ℝ} {j : Pair node w263723 w120581} (hb : node j.w392221 = b)
    (hj : ∀ hi : w263723 (k b θ) = some j.w730013, j ≠ h.w526876 hi) : j.v434556 pos k x θ = 0 := by
  refine Set.indicator_of_notMem (fun hθ => ?_) _
  have hk : k b θ = j.w392221 := hb ▸ hθ.1
  exact hj (hk ▸ j.w695425) (Pair.ext' hk.symm fun _ => hθ.2.symm)

variable [Finite A] [Fintype (Pair node w263723 w120581)]

private theorem w676557 [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node w263723 w120581 with j.w730013 = i, j.v434556 pos k x θ =
      v928440 (pos '' {a | node a = w120581 i}) θ - v928440 (pos '' w820286 node w263723 w120581 i) θ := by
  rw [(h.top _).v576076 (Set.toFinite _), (h.out _).v576076 (Set.toFinite _)]
  by_cases hi : w263723 (k (w120581 i) θ) = some i
  · have hcap : (h.w526876 hi).w730013 = i := rfl
    rw [sum_eq_single_of_mem (h.w526876 hi) (mem_filter.2 ⟨mem_univ _, hcap⟩), h.w854980]
    intro j hj w713276
    obtain rfl := (mem_filter.1 hj).2
    exact h.v407249 (h.w395916 j) fun _ => w713276
  · rw [sum_eq_zero, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ ⟨(h.top _).mem θ, hi⟩) ((h.top _).max θ _ ((h.out i).mem θ).1)
    · intro j hj
      obtain rfl := (mem_filter.1 hj).2
      exact h.v407249 (h.w395916 j) fun hi' => absurd hi' hi

theorem w793750 [DecidableEq C] (i : C) :
    ∑ j : Pair node w263723 w120581 with j.w730013 = i, j.v668546 pos k x =
    w772680 (pos '' {a | node a = w120581 i}) - w772680 (pos '' w820286 node w263723 w120581 i) := by
  have hc : ∀ T : Set A, IntervalIntegrable (v928440 (pos '' T)) volume 0 (2 * Real.pi) := fun T =>
    (w107125 ((Set.toFinite T).image pos).isBounded).intervalIntegrable _ _
  simp only [Pair.v668546, w772680]
  rw [← sum_div, ← intervalIntegral.integral_finsetSum fun j _ => h.w134298 j, ← sub_div,
    ← intervalIntegral.integral_sub (hc _) (hc _)]
  simp only [h.w676557]

abbrev w268908 (pos : A → v297605) (t : Pair node w263723 w120581 → ℝ) (b : B) : Set v297605 :=
  pos '' {a | node a = b ∧ w263723 a = none} ∪
    (fun j => AffineMap.lineMap (pos j.w392221) (pos j.w139685) (t j)) '' {j : Pair node w263723 w120581 | node j.w392221 = b}

private theorem w958195 [DecidableEq B] (t : Pair node w263723 w120581 → ℝ) (b : B) (θ : ℝ) :
    v928440 (pos '' {a | node a = b}) θ - ∑ j with node (Pair.w392221 j) = b, t j * Pair.v434556 pos j k x θ ≤
      v928440 (w268908 pos t b) θ := by
  have w700477 : IsBounded (w268908 pos t b) := (Set.toFinite _).isBounded
  have hb : node (k b θ) = b := (h.top b).mem θ
  rw [(h.top _).v576076 (Set.toFinite _)]
  rcases hi : w263723 (k b θ) with _ | i
  · rw [sum_eq_zero, sub_zero]
    · exact w826420.w004513 w700477 (Or.inl ⟨_, ⟨hb, hi⟩, rfl⟩) θ
    · intro j hj
      rw [h.v407249 (mem_filter.1 hj).2 fun hi' => by simp [hi] at hi', mul_zero]
  · rw [sum_eq_single_of_mem (h.w526876 hi) (mem_filter.2 ⟨mem_univ _, hb⟩), h.w854980]
    · refine le_trans (le_of_eq ?_) (w826420.w004513 w700477 (Or.inr ⟨h.w526876 hi, hb, rfl⟩) θ)
      beta_reduce
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, w826420.w781505, w826420.w477001, w826420.w491865]
      change _ = _ * (w295566 θ (pos (x i θ)) - w295566 θ (pos (k b θ))) + w295566 θ (pos (k b θ))
      ring
    · intro j hj w713276
      rw [h.v407249 (mem_filter.1 hj).2 fun hi' => ?_, mul_zero]
      obtain rfl : i = j.w730013 := Option.some.inj (hi.symm.trans hi')
      exact w713276

theorem v957874 [DecidableEq B] (t : Pair node w263723 w120581 → ℝ) (b : B) :
    w772680 (pos '' {a | node a = b}) - ∑ j with node (Pair.w392221 j) = b, t j * Pair.v668546 pos j k x ≤
      w772680 (w268908 pos t b) := by
  have w573381 : IntervalIntegrable (v928440 (pos '' {a | node a = b})) volume 0 (2 * Real.pi) :=
    (w107125 (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hs : IntervalIntegrable (v928440 (w268908 pos t b)) volume 0 (2 * Real.pi) :=
    (w107125 (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hd : ∀ j ∈ univ.filter fun j => node (Pair.w392221 j) = b,
      IntervalIntegrable (fun θ => t j * Pair.v434556 pos j k x θ) volume 0 (2 * Real.pi) :=
    fun j _ => (h.w134298 j).const_mul _
  have hsum := IntervalIntegrable.sum _ hd
  have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le (w573381.sub hsum) hs fun θ _ => by
    simpa only [Finset.sum_apply] using h.w958195 t b θ
  rw [intervalIntegral.integral_sub w573381 hsum] at hint
  simp only [Finset.sum_apply] at hint
  rw [intervalIntegral.integral_finsetSum hd] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  simp only [Pair.v668546, w772680, ← mul_div_assoc, ← sum_div]
  linarith

end w791470

end w357961.v174784.w038478
