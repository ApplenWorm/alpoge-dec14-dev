module

public import P.M79838
public import P.M41576
public import P.M07926
import P.M43580
import P.M86689
import P.M58667

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace w357961.w080701

open w903466 v767560

variable (p : ℕ) [Fact p.Prime]

abbrev w702044 : Type := AlgebraicClosure (ZMod p)

def w485894 (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)

def w099946 : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ =>
    ENNReal.ofReal μ⁻¹

def v812354 {M : w322504.{0} (w702044 p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  w926984 p (N.map (v343061 p)) (fun v => z (Function.invFun (v343061 p) v)) (v343061 p s)

def w509259 (i : ℕ) (d : v954643 p) : Prop := d.support ⊆ Finset.range i

def w910661 (i : ℕ) (φ : w042895 p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0

def w990774 (d d' : v954643 p) : OnePoint (ZMod p) → v954643 p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

structure w052702 (M : w322504.{0} (w702044 p)) where
  M₀ : w322504.{0} (w702044 p)
  mass : M₀.v296260 = 1
  a : w696799 (w921064 p) M₀
  X : v287062 a
  B : w882689 X
  φ : M₀.tov747052.Hom M.tov747052
  w553964 : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), w322504.w553964 (M := M) (φ.app ι S) = w322504.w553964 S

variable {p} {M M' : w322504.{0} (w702044 p)}

structure w148287 (𝒦 : Set M.F) : Prop where
  cone : w848504 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → v812354 p N z s ∈ 𝒦

structure w123835 (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (v812354 p N z s, v812354 p N z' s) ∈ 𝒦

set_option linter.unusedVariables false in
theorem w932540 (hM : M.v296260 = 1) (u : M.F) : w148287 {x | 0 ≤ w530770 u x} := by
  refine ⟨(w142346 u).1, (w142346 u).2, fun N z s hz => ?_⟩
  show 0 ≤ w530770 u (w926984 p _ _ _)
  rw [w044525]
  refine le_trans (Finset.sum_nonneg fun v w573381 => ?_) (w269580 p _ _ _ u)
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
  rw [Function.leftInverse_invFun (v343061 p).injective w, w044525]
  exact hz w hw

set_option linter.unusedVariables false in
theorem w015067 (hM : M.v296260 = 1) {n n' : M.F} (h : w560912.w880964 n n') :
    w148287 {x | w560912.w746031 n n' x} := by
  refine ⟨⟨h.w083920.2 (w858241 n n'),
    fun c _ hx => h.w083920.2 ((h.w083920.1 hx).smul c),
    fun _ hx _ hy => h.w083920.2 (w478944.box h (h.w083920.1 hx) (h.w083920.1 hy))⟩,
    h.w651856.closed, fun N z s hz => w275538 p _ _ _ h fun v w573381 => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
  simpa only [Function.leftInverse_invFun (v343061 p).injective w, Set.mem_setOf_eq] using hz w hw

private theorem w871100 {γ δ : ℝ → ℝ≥0} (hγ : w485894 p γ) (hδ : Measurable δ)
    (hle : ∀ x, δ x ≤ γ x) :
    w485894 p δ := by
  obtain ⟨b, hb⟩ := hγ.2
  exact ⟨hδ, b, by rintro _ ⟨x, hx, rfl⟩; exact (hle x).trans (hb ⟨x, hx, rfl⟩)⟩

private theorem v983619 {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) :
    ∃ b, ∀ x ∈ Set.Ico (1 : ℝ) p, γ x ≤ b :=
  hγ.2.imp fun _ hb x hx => hb ⟨x, hx, rfl⟩

section w397902

set_option linter.unusedSectionVars false

theorem w485894.const (c : ℝ≥0) : w485894 p fun _ => c :=
  ⟨measurable_const, c, by rintro _ ⟨x, -, rfl⟩; exact le_rfl⟩

theorem w485894.add {γ γ' : ℝ → ℝ≥0} (h : w485894 p γ) (h' : w485894 p γ') : w485894 p (γ + γ') := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := And.intro (v983619 h) (v983619 h')
  exact ⟨h.1.add h'.1, b + b', by rintro _ ⟨x, hx, rfl⟩; exact add_le_add (hb x hx) (hb' x hx)⟩

theorem w485894.mul {γ γ' : ℝ → ℝ≥0} (h : w485894 p γ) (h' : w485894 p γ') : w485894 p (γ * γ') := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := And.intro (v983619 h) (v983619 h')
  exact ⟨h.1.mul h'.1, b * b', by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul' (hb x hx) (hb' x hx)⟩

theorem w485894.smul {γ : ℝ → ℝ≥0} (h : w485894 p γ) (c : ℝ≥0) : w485894 p (c • γ) := by
  obtain ⟨b, hb⟩ := v983619 h
  exact ⟨h.1.const_smul c, c * b, by
    rintro _ ⟨x, hx, rfl⟩; simpa using mul_le_mul_of_nonneg_left (hb x hx) (zero_le (a := c))⟩

theorem w485894.v121055 {γ γ' : ℝ → ℝ≥0} (h : w485894 p γ) (h' : Measurable γ') : w485894 p (γ - γ') :=
  w871100 h (h.1.sub h') fun _ => tsub_le_self

theorem w485894.min {γ γ' : ℝ → ℝ≥0} (h : w485894 p γ) (h' : Measurable γ') : w485894 p (γ ⊓ γ') :=
  w871100 h (h.1.inf h') fun _ => inf_le_left

theorem w485894.v371112 {γ : ℝ → ℝ≥0} (h : w485894 p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    w485894 p (I.indicator γ) :=
  w871100 h (h.1.indicator hI) fun x => Set.indicator_le_self _ _ x

theorem w485894.v011996 : w485894 p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact Real.toNNReal_le_toNNReal hx.2.le

private def w485894.w153588 {γ : ℝ → ℝ≥0} (h : w485894 p γ) : w354910 (p := p) := ⟨γ, h⟩

end w397902

namespace w052702

variable (B : w052702 p M)

open Classical in
def F (γ : ℝ → ℝ≥0) (d : v954643 p) : M.F :=
  if h : w485894 p γ then w322504.w842033 B.φ (B.w553964 Unit) ((B.B.w740982 ⟨γ, h⟩).F d) else 0

open Classical in
def H (γ : ℝ → ℝ≥0) (φ : w042895 p) : M.F :=
  if h : w485894 p γ then w322504.w842033 B.φ (B.w553964 Unit) ((B.B.w740982 ⟨γ, h⟩).H φ) else 0

def m : Measure ℝ := B.B.m

instance : IsFiniteMeasure B.m := B.B.fin

private theorem w830778 (B : w052702 p M) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) (d : v954643 p) :
    B.F γ d = w322504.w842033 B.φ (B.w553964 Unit) ((B.B.w740982 hγ.w153588).F d) :=
  dif_pos hγ

private theorem w258478 (B : w052702 p M) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) (φ : w042895 p) :
    B.H γ φ = w322504.w842033 B.φ (B.w553964 Unit) ((B.B.w740982 hγ.w153588).H φ) :=
  dif_pos hγ

private theorem w735187 : w485894 p (1 : ℝ → ℝ≥0) := (w354910.const (p := p) 1).2

private theorem w860589 (B : w052702 p M) {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ') :
    v287062.w499469 (B.B.w740982 hγ.w153588) (B.B.w740982 hγ'.w153588) (B.B.w740982 (hγ.add hγ').w153588) :=
  B.B.add _ _ _ fun _ => rfl

private theorem w315389 (B : w052702 p M) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) (c : ℝ≥0) :
    v287062.Eqv (B.B.w740982 (hγ.smul c).w153588) (c • B.B.w740982 ⟨γ, hγ⟩) :=
  B.B.smul c _ _ fun _ => rfl

private theorem w680403 (d d' : v954643 p) :
    Submodule.span (ZMod p) {d + d', d'} = Submodule.span (ZMod p) {d, d'} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro x (rfl | rfl | _)
  · exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · simpa using sub_mem (Submodule.subset_span (by simp) : x + d' ∈ Submodule.span
      (ZMod p) {x + d', d'})
      (Submodule.subset_span (by simp) : d' ∈ Submodule.span (ZMod p) {x + d', d'})
  · exact Submodule.subset_span (by simp)

private theorem w519864 {d d' : v954643 p}
    (h : LinearIndependent (ZMod p) ![d, d']) : LinearIndependent (ZMod p) ![d + d', d'] :=
  LinearIndependent.pair_iff.2 fun s t hst => by
    have := LinearIndependent.pair_iff.1 h s (s + t) (by rw [← hst]; module)
    exact ⟨this.1, by simpa [this.1] using this.2⟩

private theorem w445494 {M M' : w322504.{0} (w702044 p)} {𝒦 : Set (M.F × M'.F)}
    (h : w123835 𝒦) : w986027 p 𝒦 where
  closed := h.closed
  smul c x hx := h.smul c x.1 x.2 hx
  box x hx y hy := h.box x.1 x.2 y.1 y.2 hx hy
  fib z z' s hz := h.fib Finset.univ z z' s fun v _ => hz v

private theorem w309921 {M : w322504.{0} (w702044 p)} {𝒦 : Set M.F} (h : w148287 𝒦) :
    w986027 p {x : M.F × M.F | x.1 ∈ 𝒦} where
  closed := h.closed.preimage continuous_fst
  smul c x hx := h.cone.smul c x.1 hx
  box x hx y hy := h.cone.box x.1 hx y.1 hy
  fib z _ s hz := h.fib Finset.univ z s fun v _ => hz v

private abbrev w584650 {M : w322504.{0} (w702044 p)} {a : w696799 (w921064 p) M} {X : v287062 a}
    (B : w882689 X) : w882689 (B.w740982 (w354910.const 1)) :=
  { B with one := ⟨rfl, rfl⟩ }

private theorem w595319 (B : w052702 p M) {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')
    {d v : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (hd : φ d ≠ 0) (w573381 : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) :
    w560912.w746031 (B.F γ d) (B.H γ φ) (B.F γ' v) := by
  simp only [w052702.F, w052702.H, hγ, hγ', dite_true]
  exact (w391645 B.φ (B.w553964 Unit)).2 ((B.B.v670676 hγ'.w153588 hγ.w153588).w381038 hφ hd w573381 hf)

private theorem w517277 (B : w052702 p M) {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')
    {d : v954643 p} {φ ψ : w042895 p} (hφ : w736061 p φ) (hd : φ d ≠ 0) (hψ : w736061 p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) :
    w560912.w746031 (B.F γ d) (B.H γ φ) (B.H γ' ψ) := by
  simp only [w052702.F, w052702.H, hγ, hγ', dite_true]
  exact (w391645 B.φ (B.w553964 Unit)).2 ((B.B.v670676 hγ'.w153588 hγ.w153588).w569088 hφ hd hψ hf)

theorem w122488 : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp

include B in
theorem w948958 : M.v296260 = 1 := by
  have h := B.w553964 Unit ⊤
  rw [v747052.Hom.w922136] at h
  exact h.trans B.mass

theorem w029412 {d} (hd : d ≠ 0) : B.F 1 d = w322504.w842033 B.φ (B.w553964 Unit) (B.X.F d) := by
  rw [w052702.F, dite_eq_left_of_eq_true (eq_true w735187)]
  exact congrArg _ (B.B.one.F hd)

theorem w000454 {φ} (hφ : w736061 p φ) : B.H 1 φ = w322504.w842033 B.φ (B.w553964 Unit) (B.X.H φ) := by
  rw [w052702.H, dite_eq_left_of_eq_true (eq_true w735187)]
  exact congrArg _ (B.B.one.H hφ)

variable {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')

include hγ

theorem w777231 {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [w830778 B hγ, w830778 B hγ, (B.B.w740982 _).w306921 c d hc]

theorem w306921 (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [w830778 B (hγ.smul c), w830778 B hγ, (w315389 B hγ c).F hd, ← w919229]
  rfl

theorem w524043 (c : ℝ≥0) {φ} (hφ : w736061 p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [w258478 B (hγ.smul c), w258478 B hγ, (w315389 B hγ c).H hφ, ← w919229]
  rfl

theorem w224517 {d φ} (hφ : w736061 p φ) (h : φ d ≠ 0) : w560912.w880964 (B.F γ d) (B.H γ φ) := by
  rw [w830778 B hγ, w258478 B hγ, w253856]
  exact (B.B.w740982 _).w066619 hφ h

theorem w357752 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  rw [w830778 B hγ, w830778 B hγ, w830778 B hγ, ← w127528, ← w127528,
    (B.B.w740982 _).w463282 (w519864 h) (w680403 d d')]

include hγ'

theorem w793539 {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [w830778 B (hγ.add hγ'), w830778 B hγ, w830778 B hγ', (w860589 B hγ hγ').F hd, w127528]

theorem w063142 {φ} (hφ : w736061 p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [w258478 B (hγ.add hγ'), w258478 B hγ, w258478 B hγ', (w860589 B hγ hγ').H hφ, w127528]

theorem w418773 {d} (hd : d ≠ 0) : w530770 (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [w830778 B hγ, w830778 B hγ', w314965, (B.B.v670676 _ _).w418773 hd, B.B.w360990]; rfl

theorem w219161 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : w530770 (B.F γ d) (B.F γ' d') = 0 := by
  rw [w830778 B hγ, w830778 B hγ', w314965, (B.B.v670676 _ _).w414083 h]

theorem w959880 {d φ} (hφ : w736061 p φ) (h : φ d ≠ 0) :
    w530770 (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := by rintro rfl; exact h (map_zero φ)
  rw [w830778 B hγ, w258478 B hγ', w314965, (B.B.v670676 _ _).w959880 hφ hd, ite_eq_right h, B.B.w360990]; rfl

theorem w620473 {d φ} (hφ : w736061 p φ) (hd : d ≠ 0) (h : φ d = 0) :
    w530770 (B.F γ d) (B.H γ' φ) = 0 := by
  rw [w830778 B hγ, w258478 B hγ', w314965, (B.B.v670676 _ _).w959880 hφ hd, ite_eq_left h]

theorem w317515 {φ} (hφ : w736061 p φ) : w530770 (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [w258478 B hγ, w258478 B hγ', w314965, (B.B.v670676 _ _).w317515 hφ, B.B.w360990]; rfl

theorem w202193 {φ φ'} (hφ : w736061 p φ) (hφ' : w736061 p φ')
    (h : LinearIndependent (ZMod p) ![φ, φ']) :
    w530770 (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [w258478 B hγ, w258478 B hγ', w314965, (B.B.v670676 _ _).w318104 hφ hφ' h]

theorem w477003 (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [w830778 B hγ, w830778 B hγ', (B.B.w023928 (γ := w485894.w153588 hγ)
      (γ' := w485894.w153588 hγ') h).F hd]

omit hγ hγ'

theorem w084757 {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → v954643 p) (φ : σ → w042895 p)
    (hφ : ∀ α, w736061 p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) :
    ∃ 𝒦 : Set M.F, w062227 𝒦 ∧
      (∀ γ α, w485894 p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, w485894 p γ → ∀ x ∈ 𝒦, w560912.w746031 (B.F γ (d α)) (B.H γ (φ α)) x := by
  have one : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : w560912.w469112 (J := {γ : ℝ → ℝ≥0 // w485894 p γ} × σ) (fun j => B.F j.1.1 (d j.2))
      (fun j => B.H j.1.1 (φ j.2)) := by
    refine ⟨fun j => B.w224517 j.1.2 (hφ j.2) (one j.2), fun i j => ?_⟩
    have w573381 : d j.2 ≠ 0 := fun h0 => one j.2 (by simp [h0])
    rcases eq_or_ne i.2 j.2 with hij | hij
    · rw [hij]
      exact ⟨w595319 B i.1.2 j.1.2 (hφ _) (one _) w573381 (.inr ⟨1, (one_smul _ _).symm⟩),
        w517277 B i.1.2 j.1.2 (hφ _) (one _) (hφ _) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
    exact ⟨w595319 B i.1.2 j.1.2 (hφ i.2) (one i.2) w573381 (.inl (by simp [h, hij])),
      w517277 B i.1.2 j.1.2 (hφ i.2) (one i.2) (hφ j.2) (.inl (by simp [h, Ne.symm hij]))⟩
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.w535262
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩

theorem v439092 {𝒦 : Set M.F} (w209780 : w148287 𝒦) (i : ℕ) (hF : ∀ d, ¬ w509259 p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, w736061 p φ → w910661 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : w485894 p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, w736061 p φ → w910661 p i φ → B.H γ φ ∈ 𝒦 := by
  have hS := w986027.v663963 (w309921 w209780) B.φ (B.w553964 Unit) B.φ
    (B.w553964 Unit)
  have key := w986027.all hS B.mass B.mass (w584650 B.B) (w584650 B.B) (i := i)
    (fun φ hφ w096076 => by have := hH φ hφ w096076; rwa [w258478 B w735187] at this)
    (fun d hd => by have := hF d hd; rwa [w830778 B w735187] at this) hγ.w153588
  exact ⟨fun d hd => w830778 B hγ d ▸ key.1 d hd, fun φ hφ w096076 => w258478 B hγ φ ▸ key.2 φ hφ w096076⟩

theorem w156536 {𝒦 : Set M.F} (w209780 : w148287 𝒦) (i : ℕ) (d₀ : v954643 p) (h₀ : d₀ ≠ 0)
    (hi : w509259 p i d₀)
    (hF : ∀ (c : ZMod p) (d : v954643 p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, w736061 p φ → w910661 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : w485894 p γ) : B.F γ d₀ ∈ 𝒦 := by
  have hS := w986027.v663963 (w309921 w209780) B.φ (B.w553964 Unit) B.φ
    (B.w553964 Unit)
  rw [w830778 B hγ]
  exact w986027.v532100 hS B.mass B.mass (w584650 B.B) (w584650 B.B) (i := i)
    (fun φ hφ w096076 => by have := hH φ hφ w096076; rwa [w258478 B w735187] at this) h₀ hi
    (fun c d hd hdi => by have := hF c d hd hdi; rwa [w830778 B w735187] at this) hγ.w153588

theorem w158826 (B' : w052702 p M') {𝒦 : Set (M.F × M'.F)} (w209780 : w123835 𝒦) (g : w921064 p) (i : ℕ)
    (hF : ∀ d, ¬ w509259 p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, w736061 p φ → w910661 p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ}
        (hγ : w485894 p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, w736061 p φ → w910661 p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 := by
  have hS := w986027.v089970 (a := B.a) (b := B'.a)
    (w986027.v663963 (w445494 w209780) B.φ (B.w553964 Unit) B'.φ
      (B'.w553964 Unit)) 1 g
  have key := w986027.all hS B.mass B'.mass (w584650 B.B) (w584650 B'.B)
    (i := i) (fun φ hφ w096076 => by
      have := hH φ hφ w096076
      rw [w258478 B w735187, w258478 B' w735187] at this
      show (_, _) ∈ 𝒦
      rwa [w696799.w312175, v287062.w985462 _ g φ hφ])
    (fun d hd => by
      have w579870 : d ≠ 0 := by rintro rfl; exact hd (by simp)
      have := hF d hd
      rw [w830778 B w735187, w830778 B' w735187] at this
      show (_, _) ∈ 𝒦
      rwa [w696799.w312175, v287062.w062493 _ g d w579870]) hγ.w153588
  exact ⟨fun d hd => by
      rw [w830778 B hγ, w830778 B' hγ]; simpa only [Set.mem_setOf_eq, w696799.w312175, v287062.w062493 _ g d hd] using key.1 d hd,
    fun φ hφ w096076 => by
      rw [w258478 B hγ, w258478 B' hγ]; simpa only [Set.mem_setOf_eq, w696799.w312175, v287062.w985462 _ g φ hφ] using key.2 φ hφ w096076⟩

def w543273 (y : M.F) : Prop := ∀ d φ, w736061 p φ → φ d ≠ 0 → w560912.w746031 (B.F 1 d) (B.H 1 φ) y

private theorem w875103 {n : ℕ} (hn : n ≠ 0) : w736061 p (w864331 p 0 + w864331 p n) := by
  refine ⟨fun h => ?_, Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩⟩
  · have := LinearMap.congr_fun h (e p 0)
    simp [w049190, hn] at this
  · simp [w049190, show (0 : ℕ) ≠ m by omega, show n ≠ m by omega]

private theorem w050119 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {x z : ℕ → X}
    {y : X} {t c : ℝ} (ht : ∀ i, w530770 y (x i) = t) (hc : ∀ k, w225675 (x k) ^ 2 ≤ c)
    (w825371 : ∀ k w, w530770 w (x k) + w530770 w (z k) ≤ 0) (ho : ∀ i k, i < k → w530770 (x i) (z k) = 0) :
    t ≤ 0 := by
  have hx : ∀ k, w530770 (w903466.w502595 x k) (x k) ≤ 0 := fun k => by
    have := w903466.w172238 (z k) x k
    rw [Finset.sum_eq_zero fun i hi => by rw [w044525, ho i k (Finset.mem_range.1 hi)], w044525] at this
    linarith [w825371 k (w903466.w502595 x k)]
  replace hc : ∀ n : ℕ, w225675 (w903466.w502595 x n) ^ 2 ≤ n * c := fun n => by
    induction n with
    | zero => simp [w903466.w502595]
    | succ n ih => rw [w903466.w502595, w909958]; push_cast; linarith [hc n, hx n]
  exact w616788 (C := c) (ξ := y) (fun n => by rw [w889522, mul_comm]; exact hc n)
    fun i => (ht i).ge.trans_eq (w044525 _ _)

private theorem w653986 (B : w052702 p M) {y : M.F} (hy : B.w543273 y) :
    (∀ d : v954643 p, d ≠ 0 → w530770 y (B.F 1 d) = 0) ∧
      (∀ φ : w042895 p, w736061 p φ → w530770 y (B.H 1 φ) = 0) := by
  have hsum : ∀ (d : v954643 p) (φ : w042895 p), w736061 p φ → φ d ≠ 0 →
      w530770 y (B.F 1 d) + w530770 y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((w052702.w224517 B w735187 hφ hd).w584887 y).1 (hy d φ hφ hd)
  set t := w530770 y (B.F 1 (e p 0))
  have hF : ∀ n, w530770 y (B.F 1 (e p n)) = t := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    linarith [hsum (e p 0) _ (w875103 hn.ne') (by simp [w049190, hn.ne']),
      hsum (e p n) _ (w875103 hn.ne') (by simp [w049190, hn.ne])]
  have hH : ∀ n, w530770 y (B.H 1 (w864331 p n)) = -t := fun n => by
    linarith [hsum (e p n) _ (w689043 n) (by simp [w049190]), hF n]
  have hFH : ∀ i k, i ≠ k → w530770 (B.F 1 (e p i)) (B.H 1 (w864331 p k)) = 0 := fun i k hik =>
    w052702.w620473 B w735187 w735187 (w689043 k) (v107074 i)
      (by simp [w049190, hik.symm])
  have w484146 : ∀ k, w225675 (B.F 1 (e p k)) ^ 2 = w225675 (B.F 1 (e p 0)) ^ 2 := fun k => by
    simp only [← w206583, B.w418773 w735187 w735187 (v107074 _)]
  have w274705 : ∀ k, w225675 (B.H 1 (w864331 p k)) ^ 2 = w225675 (B.H 1 (w864331 p 0)) ^ 2 := fun k => by
    simp only [← w206583, B.w317515 w735187 w735187 (w689043 _)]
  have w339905 : ∀ k, w560912.w880964 (B.F 1 (e p k)) (B.H 1 (w864331 p k)) := fun k =>
    w052702.w224517 B w735187 (w689043 k) (by simp [w049190])
  have htF := w050119 hF (fun k => (w484146 k).le) (fun k => (w339905 k).w572674)
    fun i k h => hFH i k h.ne
  have w175679 := w050119 (z := fun k => B.F 1 (e p k)) hH (fun k => (w274705 k).le)
    (fun k w => by linarith [(w339905 k).w572674 w])
    fun i k h => by rw [w044525]; exact hFH k i h.ne'
  have ht : t = 0 := le_antisymm htF (by linarith)
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
    have := hsum d _ (w689043 l) (by simpa [w864331] using hl)
    linarith [hH l]
  · obtain ⟨l, hl⟩ := w736061.w638511 hφ
    linarith [hsum (e p l) φ hφ hl, hF l]

private theorem w846940 {n n' y : M.F} (h : w560912.w880964 n n') (hn : 0 ≤ w530770 y n)
    (hn' : 0 ≤ w530770 y n') : w530770 y n = 0 ∧ w530770 y n' = 0 ∧ w560912.w746031 n n' y := by
  have := h.w572674 y
  exact ⟨by linarith, by linarith, (h.w584887 y).2 (by linarith)⟩

theorem w543273.w740982 {B : w052702 p M} {y : M.F} (h : B.w543273 y) {γ} (hγ : w485894 p γ) :
    (∀ d, d ≠ 0 → w530770 y (B.F γ d) = 0) ∧ (∀ φ, w736061 p φ → w530770 y (B.H γ φ) = 0) ∧
      ∀ d φ, w736061 p φ → φ d ≠ 0 → w560912.w746031 (B.F γ d) (B.H γ φ) y := by
  obtain ⟨w716333, w385406⟩ := w653986 B h
  obtain ⟨hF, hH⟩ := w052702.v439092 B (w932540 (w052702.w948958 B) y) 0
    (fun d hd => (w716333 d fun h0 => hd (by simp [h0, w509259])).ge) (fun φ hφ _ => (w385406 φ hφ).ge) hγ
  have w286148 : ∀ (d : v954643 p) (φ : w042895 p), w736061 p φ → φ d ≠ 0 →
      w530770 y (B.F γ d) = 0 ∧ w530770 y (B.H γ φ) = 0 ∧ w560912.w746031 (B.F γ d) (B.H γ φ) y :=
    fun d φ hφ hd => w846940 (w052702.w224517 B hγ hφ hd)
      (hF d fun h0 => hd (by simp [h0])) (hH φ hφ fun l hl => absurd hl (Nat.not_lt_zero l))
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => (w286148 d φ hφ hd).2.2⟩
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
    exact (w286148 d _ (w689043 l) (by simpa [w864331] using hl)).1
  · obtain ⟨l, hl⟩ := w736061.w638511 hφ
    exact (w286148 _ φ hφ hl).2.1

theorem w095315 {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ w530770 y (B.F 1 d))
    (hH : ∀ φ, w736061 p φ → 0 ≤ w530770 y (B.H 1 φ)) :
    B.w543273 y :=
  fun d φ hφ hd => (w846940 (w052702.w224517 B w735187 hφ hd)
    (hF d fun h => hd (by simp [h])) (hH φ hφ)).2.2

theorem w338977 : w148287 {y | B.w543273 y} := by
  have hK : ∀ (d : v954643 p) (φ : w042895 p) (hφ : w736061 p φ) (hd : φ d ≠ 0),
      w148287 {x | w560912.w746031 (B.F 1 d) (B.H 1 φ) x} := fun d φ hφ hd =>
    w015067 (w052702.w948958 B) (w052702.w224517 B w735187 hφ hd)
  refine ⟨⟨fun d φ hφ hd => (hK d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (hK d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx x' hx' d φ hφ hd => (hK d φ hφ hd).cone.box x (hx d φ hφ hd) x' (hx' d φ hφ hd)⟩,
    ?_, fun N z s hz d φ hφ hd => (hK d φ hφ hd).fib N z s fun v w573381 => hz v w573381 d φ hφ hd⟩
  simp only [w052702.w543273, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ =>
    isClosed_iInter fun hd => (hK d φ hφ hd).closed

def w822224 (l : ℝ≥0) : ℝ :=
  w225675 (v812354 p Finset.univ (fun v => l • B.F 1 (w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
          OnePoint.infty) ^ 2

private theorem w978719 (v : OnePoint (ZMod p)) :
    w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = w924615 v := by
  cases v <;> rfl

private theorem w728365 (B : w052702 p M) (l : ℝ≥0) : B.w822224 l = (l • B.X).v384309 := by
  have h1 : ∀ v, l • B.F 1 (w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      w322504.w842033 B.φ (B.w553964 Unit) ((l • B.X).F (w924615 v)) := by
    intro v
    rw [w978719, B.w029412 (w888454 v)]
    exact (w560912.w188656 _ _ _ l _).symm
  rw [w052702.w822224, funext h1, v287062.v384309, v287062.w725965, w590955, v812354, w761758, w322504.w842033,
    (w560912.w023146 _ _ _ _ 0).2]
  rfl

private theorem w264204 (B : w052702 p M) : w903466.w225675 (B.X.f 0) ^ 2 = B.m.real Set.univ := by
  have h := B.B.w360990 (w354910.const 1) (w354910.const 1)
  rw [v287062.w087324, B.B.one.1, w903466.w206583] at h
  rw [h]
  simp [w354910.const, w052702.m]

theorem w866767 {l : ℝ≥0} (hl : 0 < l) : B.w822224 l =
    (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [w728365, v287062.w849625 B.mass, ← v287062.w210940 B.mass B.X l OnePoint.infty,
    B.B.w757756 B.mass l hl]
  have hf : (l • B.X).f 0 = l • B.X.f 0 := rfl
  rw [hf, w903466.w889675, mul_pow, w264204]
  simp only [w052702.m]; ring

theorem w652058 (B' : w052702 p M') (hm : B.m Set.univ = B'.m Set.univ)
    (h : ∀ l, B.w822224 l ≤ B'.w822224 l) :
    B.m = B'.m := by
  refine w450752 B.B.supp B'.B.supp hm fun l hl => ?_
  have w688553 : B.m.real Set.univ = B'.m.real Set.univ := by
    simp only [measureReal_def, hm]
  have := h l
  rw [w866767 B hl, w866767 B' hl, w688553] at this
  exact (add_le_add_iff_left _).1 this

end w052702

end w357961.w080701
