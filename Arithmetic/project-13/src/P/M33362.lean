import P.M60356
import P.M31360
import P.M99968
import P.M44548
import Mathlib.RingTheory.WittVector.TeichmullerSeries

section

open Filter Topology
noncomputable section
namespace w439130.w906888
open w357961 w357961.w560388

namespace w521680
variable {L : Type} [w694147 L]

theorem w192371 {x y : w560912 L} {δ : ℝ} (hδ : 0 ≤ δ) (h : w623087 x y δ) : dist x y ≤
    δ * √(v296260 L) :=
  w560912.w363269 hδ (fun a => h.1 a) fun a => h.2 a

theorem w495675 (x : w560912 L) (δ : ℝ) : IsClosed {z : w560912 L | w623087 x z δ} := by
  have eq : {z : w560912 L | w623087 x z δ} = {z | x.v933416 (-δ) ≤ z} ∩ {z | z ≤ x.v933416 δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [w560912.w328518, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [w560912.w328518, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (w560912.v826455.preimage (continuous_const.prodMk continuous_id)).inter
    (w560912.v826455.preimage (continuous_id.prodMk continuous_const))

theorem w705962 (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem w517104 (p : ℕ) [Fact p.Prime] {y y' : w560912 L} {c : ℝ}
    (h : ∀ᶠ D in atTop, w623087 y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (w705962 p |c|).mul_const √(v296260 L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact w192371 (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end w521680

open w521680 in
theorem w373451 : w521680 := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D :=
        fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have w257306 : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((w705962 p |c|).mul_const √(v296260 (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (w192371 (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := w560912.v452909 (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete w257306
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (w495675 (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine w517104 p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := w192371 hc h
    rwa [show v296260 (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end w439130.w906888

end

end

noncomputable section
namespace w439130.w906888
namespace w434613

open w357961.w080701 (w702044)

variable {p : ℕ} [Fact p.Prime]

theorem w193823 {A σ : Type} [Fintype A] (w : Matrix σ A (v608917 p)) (hw : w012146 w) :
    ∃ (i : σ ↪ A) (v : A → A → w702044 p), LinearIndependent (w702044 p) v ∧ ∀ α l, v (i α) l =
        (w α l).coeff 0 := by
  let r : σ → A → w702044 p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (w702044 p) r := hw
  have hs : LinearIndepOn (w702044 p) id (Set.range r) :=
      (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (w702044 p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h =>
        hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → w702044 p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem w809556 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (v608917 p))
    (v : A → A → w702044 p)
    (w573381 : LinearIndependent (w702044 p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have w428092 : (WittVector.constantCoeff : v608917 p →+* w702044 p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have w557112 : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← w428092, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [w557112]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp w573381)).ne_zero

theorem w516788 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (v608917 p))
    (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : v608917 p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (v608917 p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : v608917 p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0
      (Matrix.of fun _ _ => (↑hu.unit⁻¹ : v608917 p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : v608917 p))]
  exact hu.mul_val_inv

end w434613

open w434613 in
theorem w607613 : w434613 := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, w573381, hvw⟩ := w193823 w hw
  let h : Matrix A A (v608917 p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have w908846 : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [w908846, hvw]
    · simp [h, hx]
  have hu := w809556 h v w573381 hres
  exact ⟨i, _, w516788 h hu, fun α => ⟨rfl, fun l => w908846 α l⟩⟩

end w439130.w906888

end

section

open Filter
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w903466 w357961.w560388 w357961.w560388.w248723
open w357961.w080701 (w702044 w617383)

variable {p : ℕ} [Fact p.Prime]

private theorem w519204 (D e : ℕ) (t : w702044 p) : w945090 (D + e) t ^ p ^ e =
    w945090 D t := by
  apply (iterateFrobeniusEquiv (w702044 p) p D).injective
  conv_rhs => rw [w945090, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (w702044 p) p (D + e)).apply_symm_apply t]
  simp only [w945090, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add,
      add_comm e D]

private theorem w996419 (D e : ℕ) (a : ℝ) :
    w037675 p (D + e) (a + 1 / (p : ℝ) ^ D) = w037675 p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold w037675
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def w952829 {K : Type} [Field K] {M : w322504.{0} K} (N : w816164 M) (p D : ℕ)
    (u : (v879065 M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, w481656 φ ∧ w949109 p D φ ∧ u.1 = N.v688623 fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : w322504.{0} K} {N : w816164 M} {D : ℕ}

omit [Fact p.Prime] in
private theorem w952829.v308409 {u : (v879065 M)ˣ} (h : w952829 N p D u) :
    w952829 N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a],
      Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, w816164.v688623, w816164.v688623, ← w409202 (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← w165171 (C := N.v205952)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem w952829.w305471 {u : (v879065 M)ˣ} (h : w952829 N p D u) {c : ℝ} {y : M.F}
    (hy : N.v286093 p D c y) :
    w623087 (w287216 u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', w229796, hu'⟩ := w952829.v308409 ⟨φ, hs, hper, hu⟩
  refine w117696.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [w229796 a]
end Periodic

section w731238
variable {m : ℕ} {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

private theorem w704034 (D e : ℕ) (s : (w702044 p)ˣ) :
    w952829 (X.w110838 0) p D (((X.w110838 0).tor p D (s ^ p ^ e))⁻¹ * (X.w110838 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (w037675 p (D + e) a - ((p ^ e : ℕ) : ℤ) * w037675 p D a),
    ((w481656.v902640 (measurable_id.mul_const _).floor).map₂
        (w481656.v902640 (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := w996419 (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [w996419, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, w816164.w808315, w816164.w808315, w816164.v688623, w816164.v688623, ← w409202]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (w481656.v902640 (measurable_id.mul_const _).floor).map _
    · exact (w481656.v902640 (measurable_id.mul_const _).floor).map _

private theorem w124591 (D e : ℕ) (w : w617383 p m) (t : w702044 p) : ∃ u : (v879065 Ω)ˣ,
    w952829 (X.w110838 0) p D u ∧
    X.w868153 0 w (D + e) (w945090 (D + e) t) =
        w287216 u⁻¹ * X.w868153 0 w D (w945090 D t) * w287216 u := by
  by_cases ht : w945090 (D + e) t = 0
  · have ht' : w945090 D t = 0 := by rw [← w519204 D e, ht,
                                          zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, w481656.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (w165171 (C := (X.w110838 0).v205952)).symm
    · rw [ht, ht', w951076, w951076, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : w945090 D t ≠ 0 := by
      rw [← w519204 D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, w519204])
    refine ⟨_, w704034 X D e s, ?_⟩
    simp only [w248723.w868153, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem w922997 (D : ℕ) (l : w617383 p m × w702044 p) (u : List (w617383 p m × w702044 p)) :
    X.w857491 D (w270168 D (l :: u)) = X.w868153 0 l.1 D (w945090 D l.2) • X.w857491 D (w270168 D u) := by
  simp only [w857491, w942977, w270168, List.map_cons, List.prod_cons, mul_smul]

private theorem w518505 (u : List (w617383 p m × w702044 p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.w110838 0).v286093 p D c (X.w857491 D (w270168 D u)) := by
  obtain ⟨c, hc⟩ := X.w557718 (u.map fun l => (l.1, fun k : ℕ => w945090 k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.v662648 (u.map fun l => (l.1, fun k : ℕ => w945090 k l.2)) D D =
      X.w857491 D (w270168 D u) := by
    simp only [v662648, w351584.at, w270168, List.map_map]
    rfl
  exact e ▸ hD D

private theorem w560925 : w909774 X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact w623087.v419109 _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := w518505 X u
    obtain ⟨c₂, h₂⟩ := w518505 X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, w573381, hg⟩ := w124591 X D e l.1 l.2
    rw [w922997] at h₂ ⊢
    rw [w922997, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (w573381.w305471 (h₁.w305471 hxy)).trans hxy.symm
    have n₃ : w623087 (X.w868153 0 l.1 D (w945090 D l.2) • w287216 v • X.w857491 (D + e) (w270168 (D + e) u))
        (X.w868153 0 l.1 D (w945090 D l.2) • X.w857491 D (w270168 D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := w573381.v308409.w305471 (h₂.w305471 n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end w731238

theorem w258775 : w398661 := fun _ _ _ _ _ X _ => w560925 X

end w439130.w906888.w565755

end

end

noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044)

def w327954 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : v608917 p), ∃ t : ℕ → w702044 p,
  (p : v608917 p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : v608917 p) ^ c * WittVector.teichmuller p (t c)

end w439130.w906888.w565755

end

noncomputable section
namespace w439130.w906888.w565755
open w357961.w560388
open w357961.w080701 (w702044)

theorem w320743 : w327954 := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((_root_.frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end w439130.w906888.w565755

end
