module

public import P.M46001
public import P.M00188

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {M N : w322504.{0} K}

structure w924841 (n n' : M.F) (κ : ℝ≥0) (θ : ℝ) (R : ℕ) (c : w904492.v174840 M) : Prop where
  w224517 : w560912.w880964 n n'
  range : c.R = R
  z : c.z = w381057 R ((κ • n).v933416 θ)
  w625158 : ∀ S, w560912.w911999 n n' S → w560912.w911999 c.z c.z' S

theorem w744628 {n n' : M.F} (h : w560912.w880964 n n') {κ : ℝ≥0} (hκ : κ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c, w924841 n n' κ θ R c := by
  obtain ⟨c, h₁, h₂, h₃⟩ := w957648 h (inv_ne_zero hκ) θ R
  exact ⟨c, h, h₁, by rwa [inv_inv] at h₂, h₃⟩

theorem w842200 (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : w560912.w880964 n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) :
    w924841 n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (w231339 p h j θ ϱ) := by
  obtain ⟨h₁, h₂, h₃⟩ := (w957648 h (w206656 p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, h₁, h₂.trans (by rw [inv_inv]), h₃⟩

theorem w211425 (f : M.Sub Unit →o N.Sub Unit) (w573381 ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ) (n : M.F) :
    w560912.v470658 f w573381 ht (w381057 R ((κ • n).v933416 θ)) = w381057 R ((κ • w560912.v470658 f w573381 ht n).v933416 θ) := by
  rw [← w560912.w903514]
  exact congrArg (w560912.v189190 1 0 one_pos) (w560912.w444383 f w573381 ht R ((κ • n).v933416 θ))

namespace w924841
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : w904492.v174840 M} (h : w924841 n n' κ θ R c)
include h
theorem w990904 {x} (hx : w560912.w746031 n n' x) : w560912.w746031 c.z c.z' x := fun a => h.w625158 _ (hx a)

theorem w403448 : w560912.w746031 n n' c.z ∧ w560912.w746031 n n' c.z' :=
  h.w224517.w982359 c.w224517 (h.w990904 h.w224517.w472739) (h.w990904 h.w224517.w190929)

theorem w355681 {u u'} (hu : w560912.w880964 u u') (h₁ : w560912.w746031 u u' n) (h₂ : w560912.w746031 u u' n') :
    w560912.w746031 u u' c.z ∧ w560912.w746031 u u' c.z' :=
  have := h.w224517.w982359 hu h₁ h₂
  hu.w982359 c.w224517 (h.w990904 this.1) (h.w990904 this.2)

theorem w241455 {y} (hy : w560912.w880964 c.z y) (hk : w560912.w746031 n n' y) : c.z' = y := (c.w224517.w219155 hy (h.w990904 hk)).symm

theorem w607080 (hκ : κ ≠ 0) (a : ℝ) : c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, w381057, w560912.w722726, w560912.w664324]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, w560912.w927538 hκ _ _⟩), .inr (.inl rfl)]

theorem v591684 (hM : M.v296260 = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.v311397 ϱ) + 2 / κ ∧ dist (κ⁻¹ • c.z') n' ≤ dist n (n.v311397 ϱ) + 2 / κ := by
  have hM' : v296260 (M.Sub Unit) = 1 := hM
  have e : dist (κ⁻¹ • c.z') n' = dist (κ⁻¹ • c.z) n := by
    refine w560912.w880964.v930172 (w586972 c.w224517 _) h.w224517 ((h.w224517.w584887 _).2 ?_) fun a => ?_
    · exact w478944.smul ((h.w224517.w584887 _).1 h.w403448.2) _
    · exact (h.w990904 h.w224517.w472739 a).smul _
  rw [e, and_self]
  have h₁ : dist c.z (((κ • n).v933416 θ).v311397 R) ≤ 1 := by
    simpa only [h.z, w381057, hM', Real.sqrt_one, mul_one, dist_comm] using
      w560912.w756577 (θ := 0) one_pos (((κ • n).v933416 θ).v311397 R)
  have h₂ : dist (((κ • n).v933416 θ).v311397 R) ((κ • n).v311397 R) ≤ 1 := by
    refine ((w560912.w743507 _).dist_le_mul _ _).trans ?_
    rwa [w560912.w287306 hM', NNReal.coe_one, one_mul]
  have h₃ : dist ((κ • n).v311397 R) (κ • n) = κ * dist n (n.v311397 ϱ) := by
    rw [hR, w560912.w936414 hκ, w903466.v039638, dist_comm]
  have h₄ := dist_triangle4 c.z (((κ • n).v933416 θ).v311397 R) ((κ • n).v311397 R) (κ • n)
  have hκ' : (0 : ℝ) < κ := by positivity
  calc dist (κ⁻¹ • c.z) n = dist (κ⁻¹ • c.z) (κ⁻¹ • κ • n) := by rw [← mul_smul, inv_mul_cancel₀ hκ, one_smul]
    _ = dist c.z (κ • n) / κ := by rw [w903466.v039638, NNReal.coe_inv, inv_mul_eq_div]
    _ ≤ (κ * dist n (n.v311397 ϱ) + 2) / κ := by gcongr; linarith
    _ = _ := by field_simp
end w924841

section w552853
variable (e : w904492.v174840 M) {x : ℤ → M.F} {R : ℕ}

private theorem w391214 (hx : ∀ m, w327685 (x m) R) : ∃ y : M.F, w327685 y R ∧ w560912.w746031 e.z e.z' y ∧
    ∀ m t, y.step t ⊓ w189907 e m = (x m).step t ⊓ w189907 e m := by
  have int : ∀ a : ℝ, ((w370625 e).sup fun m => (x m).step a ⊓ w189907 e m) =
      (w370625 e).sup fun m => (x m).step (⌈a⌉ : ℤ) ⊓ w189907 e m := fun a => by simp only [← (hx _).1 a]
  have low : ((w370625 e).sup fun m => (x m).step (-R) ⊓ w189907 e m) = ⊤ := by
    simp only [(hx _).2.1, top_inf_eq]
    exact w161889 e
  have high : ((w370625 e).sup fun m => (x m).step (R + 1) ⊓ w189907 e m) = ⊥ := by simp [(hx _).2.2]
  have w392085 : w023178 fun a : ℝ => (w370625 e).sup fun m => (x m).step a ⊓ w189907 e m := by
    refine .v415705 (fun a b h => Finset.sup_mono_fun fun m _ => inf_le_inf_right _ ((x m).anti h))
      (fun a => ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩) ⟨-R, low⟩ ⟨R + 1, high⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    rw [int s, int a, this]
  refine ⟨w392085.w392085, ⟨int, low, high⟩, fun a => ?_, fun m t => ?_⟩
  · rw [w023178.w120855]
    exact w651417 _ fun m => inf_le_right
  rw [w023178.w120855, w116263 _ fun m => inf_le_right]
  split_ifs with hm
  · rfl
  · rw [w632778 hm, inf_bot_eq]

theorem w177112 (cs : ℤ → w904492.v174840 M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, w560912.w746031 e.z e.z' (cs m).z ∧ w560912.w746031 e.z e.z' (cs m).z') : ∃ c, w352155 e c cs := by
  obtain ⟨y, int, w983981, hy⟩ := w391214 e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', hy'⟩ := w391214 e fun m => (cs m).w318804.mono (hR m)
  refine ⟨⟨y, y', R, w560912.w700465 (fun a b hab => ?_) ?_, int⟩, ⟨w983981, ky'⟩, fun m t => ⟨hy m t, hy' m t⟩⟩
  · refine w343562 (e.w224517.w953082 (w983981 a) (ky' b)).2 (w560912.w742688 _ _) fun m _ => ?_
    rw [inf_inf_distrib_right, hy, hy', ← inf_inf_distrib_right, (cs m).w224517.w342281 hab]
  · have mean : ∀ {u : M.F}, w560912.w746031 e.z e.z' u → u.v463997 = ∑ m ∈ w370625 e, w530770 (w560912.v777704 (w189907 e m)) u := fun hu => by
      simpa [w560912.w226703, w560912.w120078] using w123922 e.w224517.w959651 hu
    rw [mean w983981, mean ky', ← Finset.sum_add_distrib]
    refine (Finset.sum_eq_zero fun m _ => ?_).ge
    have swap := (cs m).w224517.w982359 e.w224517 (hk m).1 (hk m).2
    rw [w929716 (hy m), w929716 (hy' m)]
    exact w547701 (cs m).w224517 swap.1 swap.2 m
end w552853

def w248739 (c : w904492.v174840 M) (k : ℤ) : w904492.v174840 M :=
  ⟨c.z.v933416 k, c.z'.v933416 (-k), c.R + k.natAbs, c.w224517.v933416 k, c.int.v933416 k⟩

theorem w005343 {c : w904492.v174840 M} {n n' : M.F} (h : w560912.w746031 n n' c.z ∧ w560912.w746031 n n' c.z') (k : ℤ) :
    w560912.w746031 n n' (w248739 c k).z ∧ w560912.w746031 n n' (w248739 c k).z' :=
  ⟨fun _ => h.1 _, fun _ => h.2 _⟩

end w357961.w080701
