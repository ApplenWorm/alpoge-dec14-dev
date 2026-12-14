module

public import P.M39365

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace w357961.w560388.w307823
open w903466 w357961.w080701
variable {K : Type} [Field K] {M : w322504.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def w593591 {X : Type} (S : Set (X → K)) : Set (Set X) := {E | E.indicator 1 ∈ Submodule.span K S}

theorem w710340 {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    {f g : X → K} (hf : f ∈ Submodule.span K S) (hg : g ∈ Submodule.span K S) :
    f * g ∈ Submodule.span K S := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  exact Submodule.span_mono (Set.mul_subset_iff.2 mul) h

theorem w921758 {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    IsSetRing (w593591 S) := by
  classical
  refine ⟨?_, fun E F hE hF => ?_, fun E F hE hF => ?_⟩
  · simp only [w593591, Set.mem_setOf_eq, Set.indicator_empty]
    exact zero_mem _
  · have h : (E ∪ F).indicator (1 : X → K) =
        E.indicator 1 + F.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext a; by_cases ha : a ∈ E <;> by_cases hb : a ∈ F <;> simp [ha, hb]
    simp only [w593591, Set.mem_setOf_eq] at hE hF ⊢
    rw [h]
    exact sub_mem (add_mem hE hF) (w710340 mul hE hF)
  · have h : (E \ F).indicator (1 : X → K) = E.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext a; by_cases ha : a ∈ E <;> by_cases hb : a ∈ F <;> simp [ha, hb]
    simp only [w593591, Set.mem_setOf_eq] at hE hF ⊢
    rw [h]
    exact sub_mem hE (w710340 mul hE hF)

variable {C : w420018 X (M.Sub Unit)} {x y : M.F} {c : ℝ}

theorem w648243 {S : Set (X → K)} (simp : ∀ f ∈ S, w481656 f)
    (sh : ∀ f ∈ S, w633124 (w571012 C f) x y c)
    {f : X → K} (hf : f ∈ Submodule.span K S) : w481656 f ∧ w633124 (w571012 C f) x y c := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨simp f hf, sh f hf⟩
  | zero =>
    have h : w571012 C (0 : X → K) = 0 := by
      simpa using w148283 (C := C) (0 : K) (w481656.const (X := X) (0 : K))
    exact ⟨.const 0, h ▸ w633124.v665726⟩
  | add f g _ _ hf hg =>
    exact ⟨hf.1.map₂ hg.1 (· + ·), (w086005 hf.1 hg.1).symm ▸ hf.2.add hg.2⟩
  | smul a f _ hf => exact ⟨hf.1.map (a * ·), (w148283 a hf.1).symm ▸ hf.2.smul a⟩

theorem w263713 {S : Set (X → K)} (one : 1 ∈ S) (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (simp : ∀ f ∈ S, w481656 f) (sh : ∀ f ∈ S, w633124 (w571012 C f) x y c)
    {r : X → Y} (hr : Measurable[.generateFrom (w593591 S)] r) {g : Y → K} (hg : w481656 g) :
    w633124 (w571012 C (g ∘ r)) x y c := by
  refine w099887 (w921758 mul) ?_ (fun E hE => ?_)
    (fun E hE => (w648243 simp sh hE).2) (hg.w361913.mono (Set.range_comp_subset_range r g))
    fun k => hr (hg.w766448 k)
  · simp only [w593591, Set.mem_setOf_eq, Set.indicator_univ]
    exact Submodule.subset_span one
  · convert (w648243 simp sh hE).1.w766448 1 using 1
    ext a; by_cases ha : a ∈ E <;> simp [ha]

theorem w049869 {X : Type} {S : Set (X → K)} {r : X → Y}
    (h : ∀ T, MeasurableSet T → (r ⁻¹' T).indicator 1 ∈ S) :
    Measurable[.generateFrom (w593591 S)] r :=
  fun T hT => MeasurableSpace.measurableSet_generateFrom (Submodule.subset_span (h T hT))

theorem w519623 {f : X → Kˣ} (hf : w481656 f) {u : (v879065 M)ˣ} (hu : u.1 = w571012 C fun a => f a) :
    u⁻¹.1 = w571012 C fun a => ((f a)⁻¹ : Kˣ) :=
  Units.inv_eq_of_mul_eq_one_right <| by
    rw [hu, ← w409202 (hf.map Units.val) (hf.map fun k : Kˣ => ((k⁻¹ : Kˣ) : K))]
    exact (congrArg (w571012 C) (funext fun a => (f a).mul_inv)).trans w165171

theorem w064203 (p D : ℕ) : Measurable (w037675 p D) := (measurable_id.mul_const _).floor

theorem w117665 (p D : ℕ) : w481656 (w037675 p D) := .v902640 (w064203 p D)

theorem w126143 {p : ℕ} {D : ℕ} (hp : (p : ℝ) ^ D ≠ 0) (a : ℝ) :
    w037675 p D (a + 1 / (p : ℝ) ^ D) = w037675 p D a + 1 := by
  unfold w037675
  rw [add_mul, one_div_mul_cancel hp, Int.floor_add_one]

def v040221 (p D : ℕ) (a : ℝ) : ℝ := a - w037675 p D a * (1 / (p : ℝ) ^ D)

theorem w622362 (p D : ℕ) : Measurable (v040221 p D) :=
  measurable_id.sub
    (((measurable_of_countable ((↑) : ℤ → ℝ)).comp (w064203 p D)).mul_const _)

theorem w295067 (p D : ℕ) : Function.Periodic (v040221 p D) (1 / (p : ℝ) ^ D) := fun a => by
  by_cases hp : (p : ℝ) ^ D = 0
  · simp [hp]
  · simp only [v040221, w126143 hp]
    push_cast
    ring

theorem w047138 {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Function.Periodic f (1 / (p : ℝ) ^ D))
    (a : ℝ) : f (v040221 p D a) = f a :=
  hf.sub_int_mul_eq _

end w357961.w560388.w307823
