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

theorem w444751 {R : ℕ} {x : ℝ} {k : ℤ} :
    k ≤ w236253 R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [w236253, Int.le_floor, le_max_iff, le_min_iff]

theorem w350243 (R : ℕ) (x : ℝ) : w236253 R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨w444751.2 (.inl (by simp)), ?_⟩
  rw [w236253, Int.floor_le_iff]
  push_cast
  exact (max_le (by linarith [R.cast_nonneg (α := ℝ)]) (min_le_left _ x)).trans_lt (lt_add_one _)

theorem w650401 {R : ℕ} {x : ℝ} (h : |x| ≤ R) : w236253 R x = ⌊x⌋ := by
  rw [w236253, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem w719897 (R : ℕ) : Measurable fun x => (w236253 R x : ℝ) :=
  measurable_from_top.comp (measurable_const.max (measurable_const.min measurable_id)).floor

variable {K : Type} [Field K] {M : w322504.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  [IsFiniteMeasure ν] {Φ : w560912.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

theorem w376297 {x : M.F} (hx : Φ.Rep f x) (R : ℕ) :
    Φ.Rep (fun ω => w236253 R (f ω)) (w381057 R x) := by
  have hm := (w719897 R).comp (Φ.w766448 hx)
  refine w126467 hm (.of_bound hm.aestronglyMeasurable R (ae_of_all _ fun ω => ?_)) fun a => ?_
  · rw [Real.norm_eq_abs]
    exact_mod_cast abs_le.2 (Finset.mem_Icc.1 (w350243 R (f ω)))
  simp only [w381057, w560912.w722726, w560912.w664324, zero_add, one_mul, sub_zero, div_one,
    NNReal.coe_natCast]
  split_ifs with h₁ h₂ <;> [refine Φ.w528643.congr ?_; refine (w379873 hx _).congr ?_;
    refine Φ.w880934.congr ?_] <;> ext <;> simp [*, ← Int.ceil_le, w444751]

structure w816164 (Φ : w560912.Flat (M.Sub Unit) ν) (c : w904492.v174840 M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.w820043 {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.w820043 {ω | t ≤ -μ ω} (c.z'.step t)

theorem w924841.w441847 {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : w904492.v174840 M}
    (h : w924841 n n' κ θ R c) (hn : Φ.Rep f n) (hn' : Φ.Rep (fun ω => -f ω) n') :
    w816164 Φ c fun ω => w236253 R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => w236253 R (κ * f ω + θ)) c.z := by
    rw [h.z]
    exact w376297 (w560912.Flat.v933416 (Φ.smul κ hn) θ) R
  obtain ⟨u, hu⟩ := Φ.ex (Φ.w766448 hz).neg (Φ.memLp hz).neg
  have hz' : c.z' = u := h.w241455 (w560912.Flat.w224517 hz hu) (w560912.Flat.w990904 hn hn' hu)
  exact ⟨w560912.Flat.w379873 hz, fun t => hz' ▸ w560912.Flat.w379873 hu t⟩

variable {e c c' : w904492.v174840 M} {μ φ ψ : Ω → ℤ}
theorem w816164.w189907 (h : w816164 Φ e μ) (m : ℤ) : Φ.w820043 {ω | μ ω = m} (w189907 e m) := by
  refine ((h.z m).v467638 (h.z' (-m))).congr ?_
  ext
  simp [le_antisymm_iff, and_comm]

omit [IsFiniteMeasure ν] in
theorem w816164.shift (h : w816164 Φ c φ) (k : ℤ) : w816164 Φ (w248739 c k) fun ω => φ ω + k := by
  refine ⟨fun t => (h.z _).congr ?_, fun t => (h.z' _).congr ?_⟩ <;>
    ext <;> simp only [mem_ofPred_eq] <;> push_cast <;> constructor <;> intro <;> linarith

private theorem w195109 (he : w816164 Φ e μ) (hμ : ∀ ω, μ ω ∈ w370625 e) {x : M.F} {xs : ℤ → M.F}
    (hx : w560912.w746031 e.z e.z' x) {t : ℝ} (eq : ∀ m, x.step t ⊓ w189907 e m = (xs m).step t ⊓ w189907 e m)
    {g : ℤ → Ω → ℝ} (hg : ∀ m, Φ.w820043 {ω | t ≤ g m ω} ((xs m).step t)) :
    Φ.w820043 {ω | t ≤ g (μ ω) ω} (x.step t) := by
  rw [w036670 (hx t), Finset.sup_congr rfl fun m _ => eq m]
  refine (w820043.v109439 _ fun m _ => (hg m).v467638 (he.w189907 m)).congr ?_
  ext ω
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨m, _, h₁, h₂⟩ => h₂ ▸ h₁, fun h₁ => ⟨μ ω, hμ ω, h₁, rfl⟩⟩

theorem w352155.w441847 {cs : ℤ → w904492.v174840 M} (h : w352155 e c cs) (he : w816164 Φ e μ) (hμ : ∀ ω, μ ω ∈ w370625 e)
    {φ : ℤ → Ω → ℤ} (hcs : ∀ m, w816164 Φ (cs m) (φ m)) : w816164 Φ c fun ω => φ (μ ω) ω :=
  ⟨fun t => w195109 he hμ h.w990904.1 (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => w195109 he hμ h.w990904.2 (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem w816164.w579330 [Infinite K] {Λ : w143928 K} (h : w816164 Φ c φ) (h' : w816164 Φ c' ψ) {B : Set Ω}
    (hB : MeasurableSet B) (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : w628217 Λ M) (j : ℕ) (s : OnePoint K)
    (a : ℝ) : w919496.v560712 ((ξ.w467236 j s c).step a) ((ξ.w467236 j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.w380268 hB.compl
  obtain ⟨T, hT⟩ := Φ.w380268 hB
  have hT' : Φ.w820043 Bᶜᶜ T := hT.congr (compl_compl B).symm
  have off : ∀ {t : ℝ} {u v : Ω → ℝ} {U V}, Φ.w820043 {ω | t ≤ u ω} U → Φ.w820043 {ω | t ≤ v ω} V →
      (∀ ω ∉ B, u ω = v ω) → U ⊓ S = V ⊓ S := fun hU hV huv =>
    (hU.v467638 hS).v633342 ((hV.v467638 hS).congr (by ext ω; simp +contextual [huv ω]))
  refine (ξ.w822391 j s c c' (hS.v538817 hT') (fun a => ?_) (fun a => ?_) a).trans_eq ?_
  · exact ⟨hS.split hT' (h.z a), hS.split hT' (h.z' a), hS.split hT' (h'.z a),
      hS.split hT' (h'.z' a)⟩
  · exact ⟨off (h.z a) (h'.z a) fun ω hω => by simp [eq ω hω],
      off (h.z' a) (h'.z' a) fun ω hω => by simp [eq ω hω]⟩
  · rw [← w322504.w230914, hT.v994837]

end w357961.w080701
