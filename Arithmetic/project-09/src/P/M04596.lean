module

public import P.M89266
public import P.M90152
import P.M14438

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace w357961.w080701.w011453
open w903466 w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w834225 (x y y' : w559729 M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using w933315 x y x y'

theorem w823451 {S : w968921 M} {y : w559729 M} (hy : ∀ a, S.v240138 (y.step a)) {c : ℝ≥0} (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.v240138 ((w381057 R (c • y)).step a) := by
  rw [w381057, w560912.w722726, w560912.w664324, w560912.w927538 hc]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact hy _
  · exact ⟨fun _ => (v747052.Sub.w257148 _).le, fun _ => ⟨(v747052.Sub.w257148 _).le, (v747052.Sub.w257148 _).le⟩⟩

theorem w499979 (z : w559729 M) : ∀ᶠ R : ℕ in atTop, dist z (w381057 R z) ≤ 1 + √M.v296260 := by
  have lim := (z.w805022.comp tendsto_natCast_atTop_atTop).eventually (Metric.closedBall_mem_nhds z one_pos)
  filter_upwards [lim] with R hR
  refine (dist_triangle _ (z.v311397 R) _).trans (add_le_add (dist_comm z _ ▸ hR) ?_)
  exact (w560912.w756577 one_pos _).trans_eq (one_mul _)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem w364917 (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = (p : ℝ≥0) ^ e * ω v := ⟨_, rfl⟩
  have h₁ : ((⌊t / 2⌋₊ : ℝ≥0) : ℝ) ≤ (t / 2 : ℝ≥0) := NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  have h₂ : ((t / 2 : ℝ≥0) : ℝ) < (⌊t / 2⌋₊ + 1 : ℝ≥0) := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [wt, ← ht, abs_le]
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith

theorem v743481 {X : Type*} [MetricSpace X] [w903466 X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, w225675 (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (w814347 : ∀ e, w912014 (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((w203314 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (w689577 (f e) (g e) s)) atTop (𝓝 (w322081 C ω • x (w827764 C ω s))) := by
  obtain ⟨w938749, val⟩ := w170236 C ω f g w814347
  have coef : Tendsto (fun e => ((p : ℝ≥0) ^ e)⁻¹ * ((w203314 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (w322081 C ω)) := by
    refine NNReal.tendsto_coe.1 (w938749.congr fun e => ?_)
    obtain ⟨f₀, g₀, w718650, nonneg⟩ := w686564 (wt p ω e) (fun v => even_two_mul _) C
    have cast : ((w203314 (wt p ω e) C (f e) (g e)).toNat : ℝ) = w203314 (wt p ω e) C (f e) (g e) := by
      exact_mod_cast Int.toNat_of_nonneg (nonneg.trans ((w814347 e).2 f₀ g₀ w718650.1))
    push_cast
    rw [cast, div_eq_inv_mul]
  rcases (zero_le (a := w322081 C ω)).eq_or_lt with zero | pos
  · rw [← zero, w903466.v720974, tendsto_iff_dist_tendsto_zero]
    have := (NNReal.tendsto_coe.2 coef).mul_const r
    rw [← zero, NNReal.coe_zero, zero_mul] at this
    exact this.congr fun e => by rw [← hx (w689577 (f e) (g e) s), ← w889675, w225675]
  · have := (w903466.v984805.tendsto (w322081 C ω, x (w827764 C ω s))).comp (coef.prodMk_nhds tendsto_const_nhds)
    exact this.congr' ((val pos).mono fun e he => by simp only [he, Function.comp_apply])

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : w366606 M} {m : ℕ} (hS : S.tow067741.w083006 m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → w559729 M} (hy : ∀ v ∈ C, ∀ a, S.v240138 ((y (v343061 p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (v343061 p v) = ω v) (s : OnePoint (ZMod p))
include hS hy hw

theorem w903768 (e : ℕ) {f g : (ZMod p)[X]} (w814347 : w912014 (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • w926984 p (C.map (v343061 p)) (fun v => w v • S.w132972 v ⊞₂ y v) (v343061 p s))
      (((w203314 (wt p ω e) C f g).toNat : ℝ≥0) • S.w132972 (v343061 p (w689577 f g s)) ⊞₂
        (p : ℝ≥0) ^ e • w926984 p (C.map (v343061 p)) y (v343061 p s)) ≤
      C.card * (2 * w225675 S.tow067741.v204373 + 2 * (1 + √M.v296260)) := by
  have w828684 : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨R, hR⟩ := (((C.map (v343061 p)).eventually_all).2 fun v _ =>
    w499979 ((p : ℝ≥0) ^ e • y v)).exists
  obtain ⟨z, hz⟩ : ∃ z : OnePoint K → w559729 M, z = fun v => w381057 R ((p : ℝ≥0) ^ e • y v) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : OnePoint K → ℕ, ∀ v, a (v343061 p v) = wt p ω e v :=
    ⟨Function.extend (v343061 p) (wt p ω e) 0, (v343061 p).injective.extend_apply _ _⟩
  have exact := w496992 p hS C w814347 (z := z) (z' := fun v => (a v : ℝ≥0) • S.w132972 v ⊞₂ z v)
    (fun v _ => ⟨R, hz ▸ w179018 R _⟩) (fun v w573381 => hz ▸ w823451 (hy v w573381) w828684 R)
    (fun v _ => by rw [ha, wt]) s
  have scale : ∀ x : OnePoint K → w559729 M, (p : ℝ≥0) ^ e • w926984 p (C.map (v343061 p)) x (v343061 p s) =
      w926984 p (C.map (v343061 p)) (fun v => (p : ℝ≥0) ^ e • x v) (v343061 p s) := fun x => by
    rw [← w878228, (w314239 p e s).1]
  have w305471 : ∀ v ∈ C, dist ((p : ℝ≥0) ^ e • y (v343061 p v)) (z (v343061 p v)) ≤ 1 + √M.v296260 := fun v w573381 =>
    hz ▸ hR _ (Finset.mem_map_of_mem _ w573381)
  have h₁ := w228926 p (C.map (v343061 p)) (fun v => (p : ℝ≥0) ^ e • (w v • S.w132972 v ⊞₂ y v))
    (fun v => (a v : ℝ≥0) • S.w132972 v ⊞₂ z v) (v343061 p s)
  have h₂ := w228926 p (C.map (v343061 p)) (fun v => (p : ℝ≥0) ^ e • y v) z (v343061 p s)
  rw [Finset.sum_map] at h₁ h₂
  replace h₂ := h₂.trans (Finset.sum_le_card_nsmul C _ _ w305471)
  replace h₁ := h₁.trans (Finset.sum_le_card_nsmul C _ (2 * w225675 S.tow067741.v204373 + (1 + √M.v296260)) fun v w573381 => by
    rw [w658576, ← mul_smul, hw v w573381, ha]
    refine (w933315 _ _ _ _).trans (add_le_add ?_ (w305471 v w573381))
    rw [w373261, ← w225675, w894768]
    exact mul_le_mul_of_nonneg_right (w364917 p ω e v) (w603083 _))
  rw [exact, nsmul_eq_mul] at h₁
  rw [scale, scale]
  refine (dist_triangle _ _ _).trans ((add_le_add h₁ (w834225 _ _ _)).trans ?_)
  rw [nsmul_eq_mul, dist_comm] at h₂
  linarith

theorem w393560 : w926984 p (C.map (v343061 p)) (fun v => w v • S.w132972 v ⊞₂ y v) (v343061 p s) =
    w322081 C ω • S.w132972 (v343061 p (w827764 C ω s)) ⊞₂ w926984 p (C.map (v343061 p)) y (v343061 p s) := by
  choose f g w814347 _ using fun e => w686564 (wt p ω e) (fun v => even_two_mul _) C
  have star := v743481 p (fun l => S.w132972 (v343061 p l)) (fun l => w894768 S _) C ω w814347 s
  have sum := (w327532.tendsto (_, w926984 p (C.map (v343061 p)) y (v343061 p s))).comp
    (star.prodMk_nhds tendsto_const_nhds)
  have small : Tendsto (fun e : ℕ => ((p : ℝ) ^ e)⁻¹ * (C.card * (2 * w225675 S.tow067741.v204373 + 2 * (1 + √M.v296260)))) atTop
      (𝓝 0) := by
    have one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small))
    sum
  have w828684 : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := mul_le_mul_of_nonneg_left (w903768 p hS C hy hw s e (w814347 e)) (((p : ℝ≥0) ^ e)⁻¹).coe_nonneg
  rw [← w903466.v039638, w658576, inv_smul_smul₀ w828684, inv_smul_smul₀ w828684, ← mul_smul, dist_comm] at this
  simpa using this

end w357961.w080701.w011453
