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
  have key (S : Finset A) (hS : S.Nonempty) : ∃ s, w480788 pos (S : Set A) s := by
    refine hS.cons_induction
      (fun a => ⟨fun _ => a, fun _ => by simp, by simp, fun _ => .const _⟩) ?_
    rintro a S ha - ⟨s, hs⟩
    set P : Set ℝ := {θ | ∀ b ∈ S, w295566 θ (pos b) ≤ w295566 θ (pos a)} with w799076
    have hP : MeasurableSet P := by
      simp only [w799076, Set.setOf_forall]
      exact S.measurableSet_biInter fun b _ => (isClosed_le (w826420.w214060 _)
        (w826420.w214060 _)).measurableSet
    refine ⟨fun θ => if θ ∈ P then a else s θ, fun θ => ?_, fun θ b hb => ?_, fun c => ?_⟩
    · split_ifs <;> simp [Finset.mem_coe.1 (hs.mem θ)]
    · obtain rfl | hb := Finset.mem_cons.1 hb <;> split_ifs with hθ
      · exact le_rfl
      · simp only [w799076, Set.mem_ofPred_eq, not_forall, not_le] at hθ
        obtain ⟨c, hc, hlt⟩ := hθ
        exact hlt.le.trans (hs.max θ c hc)
      · exact hθ b hb
      · exact hs.max θ b hb
    · simp only [ite_eq_iff]
      exact (hP.inter (.const _)).union (hP.compl.inter (hs.w766448 c))
  simpa using key hT.toFinset (by simpa using w713276)

theorem w480788.v576076 {pos : A → v297605} {T : Set A} {s : ℝ → A} (h : w480788 pos T s)
    (hT : T.Finite) (θ : ℝ) :
    v928440 (pos '' T) θ = w295566 θ (pos (s θ)) :=
  le_antisymm (w826420.w202537 ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩
      fun _ ⟨a, ha, e⟩ => e ▸ h.max θ a ha)
    (w826420.w004513 (hT.image pos).isBounded (Set.mem_image_of_mem pos (h.mem θ)) θ)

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

theorem v327114 [Finite A] [Finite C] : Finite (Pair node w263723 w120581) := by
  unfold Pair; infer_instance

variable (k : B → ℝ → A) (x : C → ℝ → A)

def w649299 : Set ℝ := {θ | k (node j.w392221) θ = j.w392221 ∧ x j.w730013 θ = j.w139685}

def v434556 : ℝ → ℝ := (j.w649299 k x).indicator fun θ => w295566 θ (pos j.w392221) - w295566 θ (pos j.w139685)

def v668546 : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.v434556 pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure w791470 (node : A → B) (pos : A → v297605) (w263723 : A → Option C) (w120581 : C → B)
    (k : B → ℝ → A) (x : C → ℝ → A) : Prop where
  w066481 : ∀ a i, w263723 a = some i → node a = w120581 i
  top : ∀ b, w480788 pos {a | node a = b} (k b)
  out : ∀ i, w480788 pos (w820286 node w263723 w120581 i) (x i)

namespace w791470
variable (h : w791470 node pos w263723 w120581 k x)
include h

theorem w395916 (j : Pair node w263723 w120581) : node j.w392221 = w120581 j.w730013 :=
  h.w066481 _ _ j.w695425

theorem w134298 (j : Pair node w263723 w120581) :
    IntervalIntegrable (j.v434556 pos k x) volume 0 (2 * Real.pi) :=
  intervalIntegrable_iff.2 <| (intervalIntegrable_iff.1 <|
    ((w826420.w214060 _).sub (w826420.w214060 _)
      ).intervalIntegrable _ _).indicator (((h.top _).w766448 _).inter ((h.out _).w766448 _))

theorem v508280 (j : Pair node w263723 w120581) : 0 ≤ j.v668546 pos k x := by
  unfold Pair.v668546 Pair.v434556
  refine div_nonneg (intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
    Set.indicator_nonneg (fun θ hθ => ?_) θ) zero_le_two
  obtain ⟨h1, -⟩ := hθ
  have := (h.top _).max θ j.w139685 (j.w824674.1.trans (h.w395916 j).symm)
  rw [h1] at this
  exact sub_nonneg.2 this

def w526876 {b : B} {θ : ℝ} {i : C} (hi : w263723 (k b θ) = some i) : Pair node w263723 w120581 :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem w854980 {b : B} {θ : ℝ} {i : C} (hi : w263723 (k b θ) = some i) :
    (h.w526876 hi).v434556 pos k x θ = w295566 θ (pos (k b θ)) - w295566 θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  unfold Pair.v434556
  rw [Set.indicator_of_mem]
  · rfl
  · exact ⟨show k (node (k b θ)) θ = k b θ by rw [hb], rfl⟩

theorem v407249 {b : B} {θ : ℝ} {j : Pair node w263723 w120581} (hb : node j.w392221 = b)
    (hj : ∀ hi : w263723 (k b θ) = some j.w730013, j ≠ h.w526876 hi) : j.v434556 pos k x θ = 0 := by
  unfold Pair.v434556
  refine Set.indicator_of_notMem (fun hm => ?_) _
  obtain ⟨h1, h2⟩ := hm
  rw [hb] at h1
  exact hj (by rw [h1]; exact j.w695425) (Subtype.ext (Prod.ext rfl (Prod.ext h1.symm h2.symm)))

variable [Finite A] [Fintype (Pair node w263723 w120581)]

private theorem w676557 [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node w263723 w120581 with j.w730013 = i, j.v434556 pos k x θ =
      v928440 (pos '' {a | node a = w120581 i}) θ - v928440 (pos '' w820286 node w263723 w120581 i) θ := by
  rw [(h.top (w120581 i)).v576076 (Set.toFinite _), (h.out i).v576076 (Set.toFinite _)]
  by_cases hi : w263723 (k (w120581 i) θ) = some i
  · rw [Finset.sum_eq_single_of_mem (s := univ.filter fun j : Pair node w263723 w120581 => j.w730013 = i)
      (h.w526876 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) fun j hj w713276 => ?_]
    · exact h.w854980 hi
    · have hc : j.w730013 = i := (Finset.mem_filter.1 hj).2
      exact h.v407249 (hc ▸ h.w395916 j) fun hi' e =>
        w713276 (e.trans (Subtype.ext (by simp [w526876, hc])))
  · rw [Finset.sum_eq_zero fun j hj => ?_, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ (And.intro ((h.top _).mem θ) hi))
        ((h.top _).max θ _ ((h.out i).mem θ).1)
    · have hc : j.w730013 = i := (Finset.mem_filter.1 hj).2
      exact h.v407249 (hc ▸ h.w395916 j) fun hi' => absurd (hc ▸ hi') hi

theorem w793750 [DecidableEq C] (i : C) :
    ∑ j : Pair node w263723 w120581 with j.w730013 = i, j.v668546 pos k x =
    w772680 (pos '' {a | node a = w120581 i}) - w772680 (pos '' w820286 node w263723 w120581 i) := by
  have hI : ∀ K : Set v297605, IsBounded K → IntervalIntegrable (v928440 K) volume 0 (2 * Real.pi) :=
    fun K hK => (w107125 hK).intervalIntegrable _ _
  unfold Pair.v668546 w772680
  rw [← Finset.sum_div, ← sub_div, ← intervalIntegral.integral_finsetSum
      fun j _ => h.w134298 j, ← intervalIntegral.integral_sub
      (hI _ ((Set.toFinite _).image _).isBounded) (hI _ ((Set.toFinite _).image _).isBounded)]
  exact congrArg (· / 2) (intervalIntegral.integral_congr fun θ _ => h.w676557 i θ)

abbrev w268908 (pos : A → v297605) (t : Pair node w263723 w120581 → ℝ) (b : B) : Set v297605 :=
  pos '' {a | node a = b ∧ w263723 a = none} ∪
    (fun j => AffineMap.lineMap (pos j.w392221) (pos j.w139685) (t j)) ''
      {j : Pair node w263723 w120581 | node j.w392221 = b}

omit h in
private theorem w351788 (t : Pair node w263723 w120581 → ℝ) (b : B) :
    IsBounded (w268908 pos t b) :=
  (((Set.toFinite _).image _).union ((Set.toFinite _).image _)).isBounded

private theorem w958195 [DecidableEq B] (t : Pair node w263723 w120581 → ℝ) (b : B) (θ : ℝ) :
    v928440 (pos '' {a | node a = b}) θ - ∑ j with node (Pair.w392221 j) = b, t j * Pair.v434556 pos j k x θ ≤
      v928440 (w268908 pos t b) θ := by
  rw [(h.top b).v576076 (Set.toFinite _)]
  have w777486 : node (k b θ) = b := (h.top b).mem θ
  rcases hc : w263723 (k b θ) with _ | i
  · rw [Finset.sum_eq_zero fun j hj => ?_, sub_zero]
    · exact w826420.w004513 (w351788 t b)
        (Set.mem_union_left _ ⟨k b θ, ⟨w777486, hc⟩, rfl⟩) θ
    · rw [h.v407249 (Finset.mem_filter.1 hj).2 fun hi => absurd (hc.symm.trans hi) (by simp),
        mul_zero]
  · rw [Finset.sum_eq_single_of_mem
      (s := univ.filter fun j : Pair node w263723 w120581 => node j.w392221 = b) (h.w526876 hc)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, w777486⟩) fun j hj w713276 => ?_]
    · have hy := w826420.w004513 (w351788 (pos := pos) t b)
        (Set.mem_union_right _ ⟨h.w526876 hc, w777486, rfl⟩) θ
      rw [h.w854980 hc]
      simp only [Pair.w392221, Pair.w139685, w526876, AffineMap.lineMap_apply_module,
        w826420.w781505, w826420.w477001] at hy ⊢
      linarith
    · rw [h.v407249 (Finset.mem_filter.1 hj).2 fun hi' e => w713276 (e.trans
        (Subtype.ext (by simp [w526876, Option.some.inj (hi'.symm.trans hc)]))), mul_zero]

theorem v957874 [DecidableEq B] (t : Pair node w263723 w120581 → ℝ) (b : B) :
    w772680 (pos '' {a | node a = b}) - ∑ j with node (Pair.w392221 j) = b, t j * Pair.v668546 pos j k x ≤
      w772680 (w268908 pos t b) := by
  set s := univ.filter fun j : Pair node w263723 w120581 => node j.w392221 = b
  have hI : ∀ j ∈ s, IntervalIntegrable (fun θ => t j * Pair.v434556 pos j k x θ) volume 0
      (2 * Real.pi) := fun j _ => (h.w134298 j).const_mul (t j)
  have hS := IntervalIntegrable.sum s hI
  rw [Finset.sum_fn] at hS
  have hK := (w107125 ((Set.toFinite {a | node a = b}).image pos).isBounded
    ).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have key := intervalIntegral.integral_mono_on Real.two_pi_pos.le (hK.sub hS)
    ((w107125 (w351788 t b)).intervalIntegrable _ _)
    fun θ _ => h.w958195 t b θ
  rw [intervalIntegral.integral_sub hK hS, intervalIntegral.integral_finsetSum hI] at key
  simp only [intervalIntegral.integral_const_mul] at key
  unfold w772680 Pair.v668546
  simp only [← mul_div_assoc, ← Finset.sum_div]
  linarith

end w791470

end w357961.v174784.w038478
