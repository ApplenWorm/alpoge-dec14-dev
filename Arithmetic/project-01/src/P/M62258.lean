module

public import P.M96696
public import P.M61686

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
open Set w560912.Flat

def w236253 (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem w444751 {R : ℕ} {x : ℝ} {k : ℤ} : k ≤ w236253 R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [w236253, Int.le_floor, le_max_iff, le_min_iff]

theorem w350243 (R : ℕ) (x : ℝ) : w236253 R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨w444751.2 (.inl (by simp)), ?_⟩
  rw [w236253, ← Int.floor_natCast (R := ℝ) R]
  exact Int.floor_mono (max_le (neg_le_self R.cast_nonneg) (min_le_left _ _))

theorem w650401 {R : ℕ} {x : ℝ} (h : |x| ≤ R) : w236253 R x = ⌊x⌋ := by
  rw [w236253, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem w719897 (R : ℕ) : Measurable fun x => (w236253 R x : ℝ) :=
  (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))

variable {K : Type} [Field K] {M : w322504.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : w560912.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

private theorem w707206 (hf : Measurable f) (R : ℕ) : MemLp (fun ω => (w236253 R (f ω) : ℝ)) 2 ν := by
  refine MemLp.of_bound ((w719897 R).comp hf).aestronglyMeasurable R (ae_of_all _ fun ω => ?_)
  have := Finset.mem_Icc.1 (w350243 R (f ω))
  rw [Real.norm_eq_abs, abs_le]
  exact_mod_cast this

theorem w376297 {x : M.F} (hx : Φ.Rep f x) (R : ℕ) : Φ.Rep (fun ω => w236253 R (f ω)) (w381057 R x) := by
  refine w126467 ((w719897 R).comp (Φ.w766448 hx)) (w707206 (Φ.w766448 hx) R) fun a => ?_
  have mem : ∀ ω, ω ∈ (fun ω => (w236253 R (f ω) : ℝ)) ⁻¹' Ici a ↔
      (⌈a⌉ : ℝ) ≤ -R ∨ (⌈a⌉ : ℝ) ≤ R ∧ ⌈a⌉ ≤ f ω := fun ω => by
    rw [mem_preimage, mem_Ici, ← Int.ceil_le, w444751]
  rw [w381057, w560912.w722726, w560912.w664324]
  simp only [sub_zero, div_one, one_mul, zero_add, NNReal.coe_natCast]
  split_ifs with h₁ h₂
  · exact Φ.w528643.congr (eq_univ_of_forall fun ω => (mem ω).2 (.inl h₁)).symm
  · exact (w379873 hx _).congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)
  · exact Φ.w880934.congr (Set.ext fun ω => by simp only [mem, h₁, h₂]; simp)

structure w816164 (Φ : w560912.Flat (M.Sub Unit) ν) (c : w904492.v174840 M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.w820043 {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.w820043 {ω | t ≤ -μ ω} (c.z'.step t)

theorem w924841.w441847 {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : w904492.v174840 M} (h : w924841 n n' κ θ R c) (hn : Φ.Rep f n)
    (hn' : Φ.Rep (fun ω => -f ω) n') : w816164 Φ c fun ω => w236253 R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => w236253 R (κ * f ω + θ)) c.z := h.z ▸ w376297 (v933416 (Φ.smul κ hn) θ) R
  obtain ⟨y, hy⟩ := Φ.ex (Φ.w766448 hz).neg (Φ.memLp hz).neg
  exact ⟨w379873 hz, h.w241455 (w560912.Flat.w224517 hz hy) (w560912.Flat.w990904 hn hn' hy) ▸ w379873 hy⟩

variable {e c c' : w904492.v174840 M} {μ φ ψ : Ω → ℤ}
theorem w816164.w189907 (h : w816164 Φ e μ) (m : ℤ) : Φ.w820043 {ω | μ ω = m} (w189907 e m) :=
  ((h.z m).v467638 (h.z' (-m))).congr (Set.ext fun ω => by simp [le_antisymm_iff, and_comm])

omit [IsFiniteMeasure ν] in
theorem w816164.shift (h : w816164 Φ c φ) (k : ℤ) : w816164 Φ (w248739 c k) fun ω => φ ω + k :=
  ⟨fun t => (h.z (t - k)).congr (Set.ext fun ω => by simp),
    fun t => (h.z' (t - -k)).congr (Set.ext fun ω => by simp only [mem_ofPred_eq, Int.cast_add]; constructor <;>
      (intro; linarith))⟩

theorem w352155.w441847 {cs : ℤ → w904492.v174840 M} (h : w352155 e c cs) (he : w816164 Φ e μ) (hμ : ∀ ω, μ ω ∈ w370625 e) {φ : ℤ → Ω → ℤ}
    (hcs : ∀ m, w816164 Φ (cs m) (φ m)) : w816164 Φ c fun ω => φ (μ ω) ω := by
  have glue : ∀ {S : M.Sub Unit} {T : ℤ → M.Sub Unit} {E : ℤ → Set Ω}, w560912.w911999 e.z e.z' S →
      (∀ m, S ⊓ w189907 e m = T m ⊓ w189907 e m) → (∀ m, Φ.w820043 (E m) (T m)) → Φ.w820043 {ω | ω ∈ E (μ ω)} S :=
    fun {S T E} hS eq hE => by
      rw [w036670 hS]
      simp only [eq]
      refine (w820043.v109439 _ fun m _ => (hE m).v467638 (he.w189907 m)).congr (Set.ext fun ω => ?_)
      simp [hμ]
  exact ⟨fun t => glue (h.w990904.1 t) (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => glue (h.w990904.2 t) (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem w816164.w579330 [Infinite K] {Λ : w143928 K} (h : w816164 Φ c φ) (h' : w816164 Φ c' ψ) {B : Set Ω} (hB : MeasurableSet B)
    (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : w628217 Λ M) (j : ℕ) (s : OnePoint K) (a : ℝ) :
    w919496.v560712 ((ξ.w467236 j s c).step a) ((ξ.w467236 j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.w380268 hB
  obtain ⟨T, hT⟩ := Φ.w380268 hB.compl
  have split : ∀ {E U}, Φ.w820043 E U → v149832 T S U := fun hU => (hS.split hT hU).trans (sup_comm _ _)
  rw [← hS.v994837]
  refine ξ.w822391 j s c c' (hS.v538817 hT).symm
    (fun a => ⟨split (h.z a), split (h.z' a), split (h'.z a), split (h'.z' a)⟩) (fun a => ⟨?_, ?_⟩) a
  · refine ((h.z a).v467638 hT).v633342 (((h'.z a).v467638 hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]
  · refine ((h.z' a).v467638 hT).v633342 (((h'.z' a).v467638 hT).congr (Set.ext fun ω => and_congr_left fun hω => ?_))
    simp only [mem_ofPred_eq, eq ω hω]

end w357961.w080701
