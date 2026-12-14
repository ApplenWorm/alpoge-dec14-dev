module

public import P.M39365

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace w357961.w560388.w307823
open w903466 w357961.w080701
variable {K : Type} [Field K] {M : w322504.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def w593591 {X : Type} (S : Set (X → K)) : Set (Set X) := {E | E.indicator 1 ∈ Submodule.span K S}

theorem w710340 {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) {f g : X → K}
    (hf : f ∈ Submodule.span K S) (hg : g ∈ Submodule.span K S) : f * g ∈ Submodule.span K S := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul a ha b hb

theorem w921758 {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    IsSetRing (w593591 S) where
  empty_mem := by
    show _ ∈ Submodule.span K S
    rw [Set.indicator_empty]
    exact Submodule.zero_mem _
  union_mem := by
    intro E F hE hF
    have e : (E ∪ F).indicator (1 : X → K) = E.indicator 1 + F.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hE hF) (w710340 mul hE hF)
  sdiff_mem := by
    intro E F hE hF
    have e : (E \ F).indicator (1 : X → K) = E.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ hE (w710340 mul hE hF)

variable {C : w420018 X (M.Sub Unit)} {x y : M.F} {c : ℝ}

theorem w648243 {S : Set (X → K)} (simp : ∀ f ∈ S, w481656 f) (sh : ∀ f ∈ S, w633124 (w571012 C f) x y c)
    {f : X → K} (hf : f ∈ Submodule.span K S) : w481656 f ∧ w633124 (w571012 C f) x y c := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨simp f hf, sh f hf⟩
  | zero =>
    have h0 : w481656 (0 : X → K) := w481656.const 0
    refine ⟨h0, ?_⟩
    have : w571012 C (0 : X → K) = 0 := by simpa using w148283 (C := C) (0 : K) h0
    rw [this]
    exact w633124.v665726
  | add f g _ _ hf hg =>
    refine ⟨hf.1.map₂ hg.1 (· + ·), ?_⟩
    rw [w086005 hf.1 hg.1]
    exact hf.2.add hg.2
  | smul a f _ hf =>
    refine ⟨hf.1.map (a • ·), ?_⟩
    rw [w148283 a hf.1]
    exact hf.2.smul a

theorem w263713 {S : Set (X → K)} (one : 1 ∈ S) (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (simp : ∀ f ∈ S, w481656 f) (sh : ∀ f ∈ S, w633124 (w571012 C f) x y c)
    {r : X → Y} (hr : Measurable[.generateFrom (w593591 S)] r) {g : Y → K} (hg : w481656 g) :
    w633124 (w571012 C (g ∘ r)) x y c := by
  refine w099887 (w921758 mul) ?_ ?_ ?_ ?_ fun k => hr (hg.w766448 k)
  · show _ ∈ Submodule.span K S
    rw [Set.indicator_univ]
    exact Submodule.subset_span one
  · intro E hE
    have h := (w648243 simp sh hE).1.w766448 1
    convert h using 1
    ext a
    by_cases ha : a ∈ E <;> simp [ha]
  · exact fun E hE => (w648243 simp sh hE).2
  · exact hg.w361913.mono (Set.range_comp_subset_range r g)

theorem w049869 {X : Type} {S : Set (X → K)} {r : X → Y}
    (h : ∀ T, MeasurableSet T → (r ⁻¹' T).indicator 1 ∈ S) : Measurable[.generateFrom (w593591 S)] r :=
  fun T hT => MeasurableSpace.measurableSet_generateFrom (Submodule.subset_span (h T hT))

theorem w519623 {f : X → Kˣ} (hf : w481656 f) {u : (v879065 M)ˣ} (hu : u.1 = w571012 C fun a => f a) :
    u⁻¹.1 = w571012 C fun a => ((f a)⁻¹ : Kˣ) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hu, ← w409202 (hf.map Units.val) (hf.map fun t => ((t⁻¹ : Kˣ) : K)), ← w165171 (C := C)]
  congr 1
  funext a
  simp

theorem w064203 (p D : ℕ) : Measurable (w037675 p D) := (measurable_id.mul_const _).floor

theorem w117665 (p D : ℕ) : w481656 (w037675 p D) := w481656.v902640 (w064203 p D)

theorem w126143 {p : ℕ} {D : ℕ} (hp : (p : ℝ) ^ D ≠ 0) (a : ℝ) :
    w037675 p D (a + 1 / (p : ℝ) ^ D) = w037675 p D a + 1 := by
  rw [w037675, w037675, add_mul, one_div_mul_cancel hp, Int.floor_add_one]

def v040221 (p D : ℕ) (a : ℝ) : ℝ := a - w037675 p D a * (1 / (p : ℝ) ^ D)

theorem w622362 (p D : ℕ) : Measurable (v040221 p D) :=
  measurable_id.sub (((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (w064203 p D)).mul_const _)

theorem w295067 (p D : ℕ) : Function.Periodic (v040221 p D) (1 / (p : ℝ) ^ D) := by
  intro a
  by_cases hp : (p : ℝ) ^ D = 0
  · simp [hp]
  · rw [v040221, v040221, w126143 hp]
    push_cast
    ring

theorem w047138 {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Function.Periodic f (1 / (p : ℝ) ^ D)) (a : ℝ) :
    f (v040221 p D a) = f a := hf.sub_int_mul_eq _

end w357961.w560388.w307823
