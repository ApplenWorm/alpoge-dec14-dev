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

theorem w834225 (x y y' : w559729 M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using w903466.w933315 x y x y'

theorem w823451 {S : w968921 M} {y : w559729 M} (hy : ∀ a, S.v240138 (y.step a)) {c : ℝ≥0}
    (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.v240138 ((w381057 R (c • y)).step a) := by
  have top : S.v240138 ⊤ := ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  have bot : S.v240138 ⊥ :=
    ⟨fun _ => (v747052.Sub.w257148 _).le, fun _ =>
        ⟨(v747052.Sub.w257148 _).le, (v747052.Sub.w257148 _).le⟩⟩
  simp only [w904492.w381057, w560912.w722726, w560912.w664324]
  split_ifs
  · exact top
  · rw [w560912.w927538 hc]
    exact hy _
  · exact bot

theorem w499979 (z : w559729 M) : ∀ᶠ R : ℕ in atTop, dist z (w381057 R z) ≤
    1 + √M.v296260 := by
  have w305471 := ((w560912.w805022 z).comp tendsto_natCast_atTop_atTop).eventually
      (Metric.ball_mem_nhds z one_pos)
  filter_upwards [w305471] with R hR
  have clip : dist z (w560912.v311397 (R : ℝ≥0) z) ≤ 1 := by
    rw [dist_comm]
    exact (Metric.mem_ball.1 hR).le
  have round := w560912.w756577 (θ := 0) one_pos (w560912.v311397 (R : ℝ≥0) z)
  rw [one_mul, w322504.w948958] at round
  exact (dist_triangle _ _ _).trans (add_le_add clip round)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem w364917 (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  have lo := NNReal.coe_le_coe.2 (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2))
  have hi := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  have hw : ((wt p ω e v : ℝ≥0) : ℝ) = 2 * ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) := by simp [wt]
  rw [hw, abs_le]
  push_cast at lo hi ⊢
  constructor <;> linarith

theorem v743481 {X : Type*} [MetricSpace X] [w903466 X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, w225675 (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (w814347 : ∀ e, w912014 (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((w203314 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (w689577 (f e) (g e) s)) atTop (𝓝 (w322081 C ω • x (w827764 C ω s))) := by
  obtain ⟨w938749, val⟩ := w170236 C ω f g w814347
  have cut : ∀ e, ((((p : ℝ≥0) ^ e)⁻¹ *
      ((w203314 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0) : ℝ≥0) : ℝ) =
      max ((w203314 (wt p ω e) C (f e) (g e) : ℝ) / p ^ e) 0 := by
    intro e
    have hp : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e
    rcases le_total (w203314 (wt p ω e) C (f e) (g e)) 0 with h | h
    · rw [Int.toNat_of_nonpos h, max_eq_right
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hp.le)]
      simp
    · have hn : (((w203314 (wt p ω e) C (f e) (g e)).toNat : ℕ) : ℝ) =
        (w203314 (wt p ω e) C (f e) (g e) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h
      rw [max_eq_left (div_nonneg (by exact_mod_cast h) hp.le)]
      push_cast
      rw [hn, div_eq_inv_mul]
  have w836529 : Tendsto (fun e =>
      ((p : ℝ≥0) ^ e)⁻¹ * ((w203314 (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (w322081 C ω)) := by
    have := w938749.max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [max_eq_left (w322081 C ω).coe_nonneg] at this
    exact NNReal.tendsto_coe.1 (this.congr fun e => (cut e).symm)
  rcases (zero_le : (0 : ℝ≥0) ≤ w322081 C ω).eq_or_lt with h0 | h0
  ·
    rw [← h0, w903466.v720974, tendsto_iff_dist_tendsto_zero]
    rw [← h0] at w836529
    have := (NNReal.tendsto_coe.2 w836529).mul_const r
    rw [NNReal.coe_zero, zero_mul] at this
    refine this.congr fun e => ?_
    show _ = w225675 _
    rw [w903466.w889675, hx]
  ·
    refine ((w903466.v984805.tendsto _).comp
        (w836529.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [val h0] with e he
    simp only [Function.comp_apply, he]

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : w366606 M} {m : ℕ} (hS : S.tow067741.w083006 m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → w559729 M}
      (hy : ∀ v ∈ C, ∀ a, S.v240138 ((y (v343061 p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (v343061 p v) = ω v)
      (s : OnePoint (ZMod p))
include hS hy hw

theorem w903768 (e : ℕ) {f g : (ZMod p)[X]} (w814347 : w912014 (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • w926984 p (C.map (v343061 p)) (fun v => w v • S.w132972 v ⊞₂ y v) (v343061 p s))
      (((w203314 (wt p ω e) C f g).toNat : ℝ≥0) • S.w132972 (v343061 p (w689577 f g s)) ⊞₂
        (p : ℝ≥0) ^ e • w926984 p (C.map (v343061 p)) y (v343061 p s)) ≤
      C.card * (2 * w225675 S.tow067741.v204373 + 2 * (1 + √M.v296260)) := by
  have hq : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have w942729 : ∀ x : OnePoint K → w559729 M, (p : ℝ≥0) ^ e • w926984 p (C.map (v343061 p)) x (v343061 p s) =
      w926984 p (C.map (v343061 p)) (fun u => (p : ℝ≥0) ^ e • x u) (v343061 p s) := fun x => by
    rw [← w878228 p x (v343061 p s) C e, (w314239 (K := K) p e s).1]
  have w305471 : ∀ v ∈ C, ∀ᶠ R : ℕ in atTop, dist ((p : ℝ≥0) ^ e • y (v343061 p v))
      (w381057 R ((p : ℝ≥0) ^ e • y (v343061 p v))) ≤ 1 + √M.v296260 := fun v _ =>
          w499979 _
  obtain ⟨R, hR⟩ := ((Filter.eventually_all_finset C).2 w305471).exists
  obtain ⟨z', hz'⟩ : ∃ z' : OnePoint K → w559729 M, ∀ v, z' (v343061 p v) =
      ((2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℕ) : ℝ≥0) • S.w132972 (v343061 p v) ⊞₂ w381057 R
          ((p : ℝ≥0) ^ e • y (v343061 p v)) :=
    ⟨Function.extend (v343061 p) _ 0, fun v => (v343061 p).injective.extend_apply _ _ v⟩
  have w499190 := w496992 p hS C (n := fun v => ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊) w814347
    (z := fun u => w381057 R ((p : ℝ≥0) ^ e • y u)) (z' := z')
        (fun v _ => ⟨R, w904492.w179018 R _⟩)
    (fun v w573381 a => w823451 (hy v w573381) hq R a) (fun v _ => hz' v) s
  have w278090 : dist (w926984 p (C.map (v343061 p))
      (fun u => (p : ℝ≥0) ^ e • (w u • S.w132972 u ⊞₂ y u)) (v343061 p s))
      (w926984 p (C.map (v343061 p)) z' (v343061 p s)) ≤ C.card * (2 * w225675 S.tow067741.v204373 + (1 + √M.v296260)) := by
    refine (w228926 p _ _ _ _).trans ?_
    rw [Finset.sum_map]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v w573381 => ?_).trans_eq (nsmul_eq_mul _ _)
    show dist ((p : ℝ≥0) ^ e • (w (v343061 p v) • S.w132972 (v343061 p v) ⊞₂ y (v343061 p v))) (z' (v343061 p v)) ≤ _
    rw [hz', w903466.w658576, ← mul_smul, hw v w573381]
    refine (w903466.w933315 _ _ _ _).trans (add_le_add ?_ (hR v w573381))
    have w085426 : |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ)
        - (((2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℕ) : ℝ≥0) : ℝ)| ≤ 2 :=
      w364917 p ω e v
    rw [w903466.w373261, ← w894768 S (v343061 p v)]
    exact mul_le_mul_of_nonneg_right w085426 dist_nonneg
  have round : dist (w926984 p (C.map (v343061 p)) (fun u => w381057 R ((p : ℝ≥0) ^ e • y u)) (v343061 p s))
      (w926984 p (C.map (v343061 p)) (fun u => (p : ℝ≥0) ^ e • y u) (v343061 p s)) ≤
          C.card * (1 + √M.v296260) := by
    refine (w228926 p _ _ _ _).trans ?_
    rw [Finset.sum_map]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v w573381 => ?_).trans_eq (nsmul_eq_mul _ _)
    rw [dist_comm]
    exact hR v w573381
  have mid : dist (w926984 p (C.map (v343061 p)) z' (v343061 p s))
      (((w203314 (wt p ω e) C f g).toNat : ℝ≥0) • S.w132972 (v343061 p (w689577 f g s)) ⊞₂
        w926984 p (C.map (v343061 p)) (fun u => (p : ℝ≥0) ^ e • y u) (v343061 p s)) ≤
            C.card * (1 + √M.v296260) := by
    rw [w499190]
    exact (w834225 _ _ _).trans round
  rw [w942729, w942729]
  exact (dist_triangle _ _ _).trans ((add_le_add w278090 mid).trans_eq (by ring))

theorem w393560 : w926984 p (C.map (v343061 p)) (fun v => w v • S.w132972 v ⊞₂ y v) (v343061 p s) =
    w322081 C ω • S.w132972 (v343061 p (w827764 C ω s)) ⊞₂ w926984 p (C.map (v343061 p)) y (v343061 p s) := by
  choose f g w814347 _ using fun e => w686564 (wt p ω e) (fun v => even_two_mul _) C
  have hq : ∀ e : ℕ, ((p : ℝ≥0) ^ e) ≠ 0 := fun e =>
      pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have star := v743481 p (fun l => S.w132972 (v343061 p l)) (fun l => w894768 S (v343061 p l)) C ω w814347 s
  have lim := (w903466.w327532.tendsto _).comp
    (star.prodMk_nhds (tendsto_const_nhds (x := w926984 p (C.map (v343061 p)) y (v343061 p s))))
  have small : Tendsto (fun e : ℕ => ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) *
      (C.card * (2 * w225675 S.tow067741.v204373 + 2 * (1 + √M.v296260)))) atTop (𝓝 0) := by
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp)).mul_const
      ((C.card : ℝ) * (2 * w225675 S.tow067741.v204373 + 2 * (1 + √M.v296260)))
    rw [zero_mul] at this
    exact this.congr fun e => by simp
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small)) lim
  dsimp only [Function.comp_apply]
  rw [dist_comm, ← one_smul ℝ≥0 (w926984 p (C.map (v343061 p)) (fun v => w v • S.w132972 v ⊞₂ y v) (v343061 p s)),
    ← one_smul ℝ≥0 (w926984 p (C.map (v343061 p)) y (v343061 p s)), ← inv_mul_cancel₀ (hq e), mul_smul,
        mul_smul, mul_smul,
    ← w903466.w658576, w903466.v039638]
  exact mul_le_mul_of_nonneg_left (w903768 p hS C hy hw s e (w814347 e)) (NNReal.coe_nonneg _)

end w357961.w080701.w011453
