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
  obtain ⟨c, hR, hz, hk⟩ := w957648 h (inv_ne_zero hκ) θ R
  exact ⟨c, h, hR, by rw [hz, inv_inv], hk⟩
theorem w842200 (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : w560912.w880964 n n') (j : ℕ) (θ : ℝ)
    (ϱ : ℕ) : w924841 n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (w231339 p h j θ ϱ) := by
  obtain ⟨hR, hz, hk⟩ := (w957648 h (w206656 p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, hR, hz.trans (by rw [inv_inv]), hk⟩
theorem w211425 (f : M.Sub Unit →o N.Sub Unit) (w573381 ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ)
    (n : M.F) : w560912.v470658 f w573381 ht (w381057 R ((κ • n).v933416 θ)) =
      w381057 R ((κ • w560912.v470658 f w573381 ht n).v933416 θ) := by
  rw [w381057, w381057, ← w560912.w903514]
  ext a
  simp only [w560912.w040377, w560912.w722726, w560912.w664324, w560912.w328518, apply_ite f, ht,
    w560912.w309117 f w573381]
namespace w924841
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : w904492.v174840 M} (h : w924841 n n' κ θ R c)
include h
theorem w990904 {x} (hx : w560912.w746031 n n' x) : w560912.w746031 c.z c.z' x := fun a => h.w625158 _ (hx a)
theorem w403448 : w560912.w746031 n n' c.z ∧ w560912.w746031 n n' c.z' :=
  h.w224517.w982359 c.w224517 (h.w990904 h.w224517.w472739) (h.w990904 h.w224517.w190929)
theorem w355681 {u u'} (hu : w560912.w880964 u u') (h₁ : w560912.w746031 u u' n) (h₂ : w560912.w746031 u u' n') :
    w560912.w746031 u u' c.z ∧ w560912.w746031 u u' c.z' :=
  (fun k => hu.w982359 c.w224517 (h.w990904 k.1) (h.w990904 k.2)) (h.w224517.w982359 hu h₁ h₂)
theorem w241455 {y} (hy : w560912.w880964 c.z y) (hk : w560912.w746031 n n' y) : c.z' = y :=
  (c.w224517.w219155 hy (h.w990904 hk)).symm
theorem w607080 (hκ : κ ≠ 0) (a : ℝ) :
    c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, w381057, w560912.w722726, w560912.w664324]
  split_ifs
  exacts [Or.inl rfl, Or.inr (Or.inr ⟨_, by rw [w560912.w328518, w560912.w927538 hκ]⟩),
    Or.inr (Or.inl rfl)]
theorem v591684 (hM : M.v296260 = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.v311397 ϱ) + 2 / κ ∧
      dist (κ⁻¹ • c.z') n' ≤ dist n (n.v311397 ϱ) + 2 / κ := by
  have hm : w357961.v296260 (M.Sub Unit) = 1 := hM
  have hκ' : (0 : ℝ) < κ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hκ)
  have r : dist c.z (((κ • n).v933416 θ).v311397 R) ≤ 1 := by
    have := w560912.w756577 (θ := 0) one_pos (((κ • n).v933416 θ).v311397 R)
    rwa [hm, Real.sqrt_one, mul_one, dist_comm, ← w381057, ← h.z] at this
  have hc : (κ • n).v311397 R = κ • n.v311397 ϱ := by rw [hR, w560912.w936414 hκ]
  have l := (w560912.w743507 (L := M.Sub Unit) R).dist_le_mul ((κ • n).v933416 θ) (κ • n)
  have t := dist_triangle4 c.z (((κ • n).v933416 θ).v311397 R) ((κ • n).v311397 R) (κ • n)
  rw [NNReal.coe_one, one_mul, w560912.w287306 hm, hc] at l
  rw [hc, w903466.v039638] at t
  refine ⟨?_, ((c.w224517.smul κ⁻¹).v930172 h.w224517 (h.w224517.w426290 h.w403448.2 κ⁻¹)
    fun a => (h.w990904 h.w224517.w472739 a).smul κ⁻¹).trans_le ?_⟩
  all_goals
    rw [← inv_smul_smul₀ hκ n, w903466.v039638, inv_smul_smul₀ hκ n, NNReal.coe_inv,
      ← div_eq_inv_mul, div_le_iff₀ hκ', add_mul, div_mul_cancel₀ _ hκ'.ne']
    have := t.trans (add_le_add_left (add_le_add r (l.trans hθ)) _)
    rw [dist_comm (n.v311397 ϱ) n] at this
    linarith
end w924841

section w552853
variable (e : w904492.v174840 M) {x : ℤ → M.F} {R : ℕ}
private theorem w391214 (hx : ∀ m, w327685 (x m) R) : ∃ y : M.F, w327685 y R ∧
    w560912.w746031 e.z e.z' y ∧ ∀ m t, y.step t ⊓ w189907 e m = (x m).step t ⊓ w189907 e m := by
  set s : ℝ → M.Sub Unit := fun a => (w370625 e).sup fun m => w189907 e m ⊓ (x m).step a
  have w883994 : ∀ a, val (s a) = ∑ m ∈ w370625 e, val (w189907 e m ⊓ (x m).step a) :=
    fun a => w901689 _ fun _ => inf_le_left
  have top : ∀ a ≤ -(R : ℝ), s a = ⊤ := fun a ha => (Finset.sup_congr rfl fun m _ => by
    rw [top_unique ((hx m).2.1.ge.trans ((x m).anti ha)), inf_top_eq]).trans (w161889 e)
  have bot : ∀ a ≥ (R : ℝ) + 1, s a = ⊥ := fun a ha => (Finset.sup_eq_bot_iff _ _).2 fun m _ =>
    le_bot_iff.1 (inf_le_right.trans (((x m).anti ha).trans (hx m).2.2.le))
  have int : ∀ a, s a = s (⌈a⌉ : ℤ) := fun a => Finset.sup_congr rfl fun m _ => by
    rw [(hx m).1 a]
  refine ⟨w560912.v376620 s (w560912.w804951 (fun j : w370625 e => x j)
    (fun a b hab => Finset.sup_mono_fun fun m _ => inf_le_inf_left _ ((x m).anti hab))
    (fun a b hab => ?_) (fun a => ?_) (fun a => ?_)), ⟨int, top _ le_rfl, bot _ le_rfl⟩,
    fun a => w651417 (w370625 e) fun m => inf_le_left, fun m t => ?_⟩
  · simp only [Finset.sum_coe_sort (w370625 e) fun m => val ((x m).step a) - val ((x m).step b)]
    rw [w883994, w883994, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun m _ => w919496.w181751 _ ((x m).anti hab)
  · simp only [Finset.sum_coe_sort (w370625 e) fun m => val ((x m).step a)]
    rw [w883994]
    exact Finset.sum_le_sum fun m _ => w919496.w472769 inf_le_right
  · have := Finset.sum_le_sum fun m (_ : m ∈ w370625 e) =>
      w919496.w181751 (w189907 e m) (le_top : (x m).step a ≤ ⊤)
    rw [Finset.sum_sub_distrib, ← w883994] at this
    simp only [inf_top_eq] at this
    rw [← w901689 _ fun _ => le_rfl, w161889] at this
    simp only [Finset.sum_coe_sort (w370625 e) fun m => v296260 (M.Sub Unit) - val ((x m).step a)]
    exact this
  · rw [w116263 (w370625 e) (A := fun m => w189907 e m ⊓ (x m).step t) (fun m => inf_le_left)]
    split_ifs with hm
    · exact inf_comm _ _
    · rw [w632778 hm, inf_bot_eq]
theorem w177112 (cs : ℤ → w904492.v174840 M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, w560912.w746031 e.z e.z' (cs m).z ∧ w560912.w746031 e.z e.z' (cs m).z') :
    ∃ c, w352155 e c cs := by
  obtain ⟨y, hy, w983981, w978985⟩ := w391214 e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', w781284⟩ := w391214 e fun m => (cs m).w318804.mono (hR m)
  have w224517 : w560912.w880964 y y' := by
    refine w560912.w700465 (fun a b hab => ?_) ?_
    · refine w343562 (e.w224517.w953082 (w983981 a) (ky' b)).2 (w560912.w742688 _ _)
        fun m _ => ?_
      rw [bot_inf_eq, inf_inf_distrib_right, w978985, w781284, ← inf_inf_distrib_right,
        (cs m).w224517.w342281 hab, bot_inf_eq]
    · rw [← w560912.w259590, ← w560912.w259590, w123922 e.w224517.w959651 w983981,
        w123922 e.w224517.w959651 ky', ← Finset.sum_add_distrib]
      refine (Finset.sum_eq_zero fun m _ => ?_).ge
      have w484959 := (cs m).w224517.w982359 e.w224517 (hk m).1 (hk m).2
      rw [top_inf_eq, w929716 (w978985 m), w929716 (w781284 m)]
      exact w547701 (cs m).w224517 w484959.1 w484959.2 m
  exact ⟨⟨y, y', R, w224517, hy⟩, ⟨w983981, ky'⟩, fun m t => ⟨w978985 m t, w781284 m t⟩⟩
end w552853
def w248739 (c : w904492.v174840 M) (k : ℤ) : w904492.v174840 M :=
  ⟨c.z.v933416 k, c.z'.v933416 (-k), c.R + k.natAbs, c.w224517.v933416 k, c.int.v933416 k⟩
theorem w005343 {c : w904492.v174840 M} {n n' : M.F}
    (h : w560912.w746031 n n' c.z ∧ w560912.w746031 n n' c.z') (k : ℤ) :
    w560912.w746031 n n' (w248739 c k).z ∧ w560912.w746031 n n' (w248739 c k).z' :=
  ⟨fun a => h.1 (a - k), fun a => h.2 (a - -k)⟩
end w357961.w080701
