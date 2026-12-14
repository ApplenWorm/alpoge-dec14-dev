module

public import P.M81604
public import P.M74278
public import P.M34042

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w280853
open w903466 v767560 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

section w739280
omit [CharP K p] [IsAlgClosed K]
theorem w291200 : v343061 (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
theorem w723175 : v343061 (K := K) p (1 : ZMod p) = (1 : K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
theorem w221422 : v343061 (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def v259673 : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem w612760 : (v259673 p).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨(0 : ZMod p), (1 : ZMod p), _, by simp, OnePoint.coe_ne_infty _,
    OnePoint.coe_ne_infty _, by unfold v259673; congr⟩

open Classical in
theorem w991588 : (v259673 p).map (v343061 (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  ext v
  simp only [v259673, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    w291200, w723175, w221422, eq_comm]
end w739280

theorem w054174 {L : OnePoint K → w559729 M} (hL : w182691 p L) (ha : w471880 p L) (j : ℕ) :
    ∃ S : w366606 M, (∀ y, w105516 L y → ∀ a, S.v240138 (y.step a)) ∧
      (∀ i : ℤ, S.tow067741.v494659 i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.tow067741.v494659 i).v945542 (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.tow067741.v269580 i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have pos : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have w737203 : w560912.w880964 (L (0 : K)) (L OnePoint.infty) :=
    w291200 (K := K) p ▸ hL.w224517 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ : w560912.w880964 (L (1 : K)) (L OnePoint.infty) :=
    w723175 (K := K) p ▸ hL.w224517 (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₂ : w560912.w880964 (L (1 : K)) (L (0 : K)) :=
    w723175 (K := K) p ▸ w291200 (K := K) p ▸ hL.w224517 (1 : ZMod p) (0 : ZMod p) (by simp)
  have a₀ : ∀ a, (L (0 : K)).v008408 {a} = 0 := w291200 (K := K) p ▸ ha (0 : ZMod p)
  have a₁ : ∀ a, (L (1 : K)).v008408 {a} = 0 := w723175 (K := K) p ▸ ha (1 : ZMod p)
  obtain ⟨G, ge, lt, w006465⟩ := w931247 w737203 (inv_pos.2 pos)
  simp only [← div_eq_mul_inv, a₀, forall_const] at ge lt
  have ge' : ∀ i : ℤ, G.v494659 (-i) = (L (0 : K)).step (-(i / p ^ j)) := fun i => by rw [ge, Int.cast_neg, neg_div]
  let P : ℤ → v885827 M := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := fun i i' h => (L (1 : K)).anti (div_le_div_of_nonneg_right (Int.cast_le.2 h) pos.le)
  obtain ⟨k₁, k₂⟩ := w583481 G P anti fun n i => by
    simpa only [P, Int.cast_sub, Int.cast_natCast, sub_div] using
      hL.w161648 p ha j G (fun i => ⟨ge i, lt i⟩) n (i / p ^ j)
  obtain ⟨S, rfl, flag, w050415⟩ := w737912 G P anti (fun i => lt i ▸ o₁.v538817 (a₁ _))
    (fun i => ge' i ▸ o₂.v538817 (a₁ _)) k₁ k₂
  obtain ⟨S, rfl⟩ := S.w178421
  refine ⟨S, fun y hy a => w050415 _ (w006465 _ (hy.2.1 a)) (fun i => ?_) fun i => ?_, ge, flag, lt⟩
  · rw [lt]
    exact (o₁.w023243 _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge']
    exact (o₂.w023243 _).1 (hy.1 a).symm _ (a₁ _)

theorem w065423 {L : Type*} [w694147 L] {x w : w560912 L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(v296260 L) / Q := by
  have pos : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [w560912.w927538 (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  rw [mul_div_right_comm]
  refine w560912.w363269 (by positivity) (fun a => ?_) fun a => ?_
  · rw [step, w560912.w328518]
    refine x.anti ?_
    rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    exact Int.le_ceil _
  · rw [w560912.w328518, step]
    refine x.anti ?_
    rw [div_le_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith [Int.ceil_lt_add_one (a * Q - 1 / 2 - 1 / 2)]

omit [IsAlgClosed K] in
theorem w560713 (S : w968921 M) (a : ℝ) : S.v240138 ((0 : w559729 M).step a) := by
  rw [w560912.w767154]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact ⟨fun _ => (v747052.Sub.w257148 _).le, fun _ => ⟨(v747052.Sub.w257148 _).le, (v747052.Sub.w257148 _).le⟩⟩

theorem w513787 (S : w366606 M) (s : OnePoint (ZMod p)) :
    w926984 p ((v259673 p).map (v343061 p)) S.w132972 (v343061 p s) = S.w132972 (v343061 p s) := by
  obtain ⟨w938749, line⟩ := w864151 (v259673 p) 1 (by norm_num [w612760]) le_rfl
  have one : w964486 (v259673 p) 1 = 1 := NNReal.eq (by rw [w938749, w612760]; norm_num)
  have := S.w133974 p (v259673 p) (fun _ => 0) (fun _ _ => w560713 _) (fun _ => 1) (fun _ => 1) (fun _ _ => rfl) s
  rw [show w322081 _ _ = 1 from one, show w827764 _ _ = id from line (one_pos.trans_eq one.symm), w686456] at this
  simpa using this

theorem w756036 (S : w366606 M) (j : ℕ) (s : OnePoint (ZMod p)) :
    w926984 p ((v259673 p).map (v343061 p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.w132972 v) (v343061 p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.w132972 (v343061 p s) := by
  have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := w878228 p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.w132972 v) (v343061 p s) (v259673 p) j
  simp only [(w314239 p j s).1, smul_smul, mul_inv_cancel₀ ne, one_smul] at this
  rw [← w513787 p S s, this, smul_smul, inv_mul_cancel₀ ne, one_smul]

theorem w178421 {L : OnePoint K → w559729 M} (hL : w182691 p L) (ha : w471880 p L) (j : ℕ) :
    ∃ S : w366606 M, (∀ y, w105516 L y → ∀ a, S.v240138 (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.w132972 (v343061 p s)) (L (v343061 p s)) ≤ 3 / 2 * √M.v296260 / p ^ j := by
  obtain ⟨S, w050415, f₀, f₁, f₂⟩ := w054174 p hL ha j
  have pos : (0 : ℝ≥0) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have w305471 : ∀ v ∈ (v259673 p).map (v343061 (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.w132972 v) (L v) ≤ 1 / 2 * √M.v296260 / p ^ j := fun v w573381 => by
    refine (w065423 pos fun a => ?_).trans_eq (by simp [w322504.w948958])
    simp only [w991588, Finset.mem_insert, Finset.mem_singleton] at w573381
    push_cast
    rcases w573381 with rfl | rfl | rfl
    · rw [S.w209998, w067741.w453511, f₀]
    · rw [S.w903118, f₁]
    · rw [S.w610117, w067741.w290717, f₂, Int.cast_neg, neg_div, neg_neg]
  refine ⟨S, w050415, fun s => ?_⟩
  rw [← w756036, ← hL.w368210 s, ← w991588 p]
  refine (w228926 p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ w305471).trans_eq ?_)
  rw [Finset.card_map, w612760, nsmul_eq_mul]
  push_cast
  ring
end w357961.w080701.w280853
