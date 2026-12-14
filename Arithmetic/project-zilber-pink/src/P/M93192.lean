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
theorem w291200 : v343061 (K := K) p (0 : ZMod p) = (0 : K) :=
  congrArg _ (map_zero _)
theorem w723175 : v343061 (K := K) p (1 : ZMod p) = (1 : K) :=
  congrArg _ (map_one _)
theorem w221422 : v343061 (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def v259673 : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem w612760 : (v259673 p).card = 3 := by
  simp [v259673]

open Classical in
theorem w991588 : (v259673 p).map (v343061 (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  simp [v259673, w291200, w723175, w221422]
end w739280

theorem w054174 {L : OnePoint K → w559729 M} (hL : w182691 p L) (ha : w471880 p L) (j : ℕ) :
    ∃ S : w366606 M, (∀ y, w105516 L y → ∀ a, S.v240138 (y.step a)) ∧
      (∀ i : ℤ, S.tow067741.v494659 i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.tow067741.v494659 i).v945542 (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.tow067741.v269580 i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have a₀ := w291200 (K := K) p ▸ ha (0 : ZMod p)
  have a₁ := w723175 (K := K) p ▸ ha (1 : ZMod p)
  have w737203 := w291200 (K := K) p ▸ hL.w224517 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ := w723175 (K := K) p ▸ hL.w224517 (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have w026633 := w291200 (K := K) p ▸ w723175 (K := K) p ▸ hL.w224517 (1 : ZMod p) (0 : ZMod p) (by simp)
  obtain ⟨G, ge, lt, w006465⟩ := w931247 w737203
    (one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j))
  simp only [mul_one_div] at ge lt
  have w815567 := fun i : ℤ => lt i (a₀ _)
  let P : ℤ → M.Sub Unit := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := (L (1 : K)).anti.comp_monotone fun _ _ h => by gcongr
  have k := hL.w161648 p ha j G fun i => ⟨ge i, w815567 i⟩
  obtain ⟨k₁, k₂⟩ := w583481 G P anti fun n i => by
    simpa [P, sub_div] using k n (i / p ^ j)
  obtain ⟨S, w903318, hu, hst⟩ := w737912 G P anti (fun i => by rw [w815567]; exact o₁.v538817 (a₁ _))
    (fun i => by rw [ge, Int.cast_neg, neg_div]; exact w026633.v538817 (a₁ _)) k₁ k₂
  obtain ⟨S', rfl⟩ := S.w178421
  subst w903318
  refine ⟨S', fun y hy a => hst _ (fun i => w006465 _ (hy.2.1 a) i) (fun i => ?_) (fun i => ?_), ge, hu, w815567⟩
  · rw [w815567]
    exact (o₁.w023243 _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge, Int.cast_neg, neg_div]
    exact (w026633.w023243 _).1 (hy.1 a).symm _ (a₁ _)

theorem w065423 {L : Type*} [w694147 L] {x w : w560912 L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(v296260 L) / Q := by
  have hQ' : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [w560912.w927538 (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  have e : ∀ a : ℝ, (a - 1 / (2 * Q)) * Q = a * Q - 1 / 2 := fun a => by field_simp
  refine (w560912.w363269 (δ := 1 / (2 * Q)) (by positivity) (fun a => ?_) (fun a => ?_)).trans_eq (by ring)
  all_goals simp only [step, w560912.w328518]
  · refine x.anti ((le_div_iff₀ hQ').2 ?_)
    linarith [e a, Int.le_ceil (a * Q - 1 / 2)]
  · refine x.anti ((div_le_iff₀ hQ').2 ?_)
    linarith [e a, Int.ceil_lt_add_one ((a - 1 / (2 * Q)) * Q - 1 / 2)]

omit [IsAlgClosed K] in
theorem w560713 (S : w968921 M) (a : ℝ) : S.v240138 ((0 : w559729 M).step a) := by
  rw [w560912.w767154]
  split_ifs <;> simp [w968921.v240138, Stab, v747052.Sub.w257148]

theorem w513787 (S : w366606 M) (s : OnePoint (ZMod p)) :
    w926984 p ((v259673 p).map (v343061 p)) S.w132972 (v343061 p s) = S.w132972 (v343061 p s) := by
  have h := S.w133974 p (v259673 p) (fun _ => 0) (fun _ _ a => w560713 S.tow968921 a) (fun _ => 1) (fun _ => 1)
    (fun _ _ => rfl) s
  obtain ⟨d, φ⟩ := w864151 (v259673 p) 1 (by norm_num [w612760]) le_rfl
  have d₁ : w322081 (v259673 p) (fun _ => (1 : ℝ≥0)) = 1 := by norm_num [w612760] at d; exact d
  rw [d₁, show w827764 (v259673 p) (fun _ => (1 : ℝ≥0)) = id from
    φ (by rw [show w964486 (v259673 p) 1 = 1 from d₁]; exact one_pos)] at h
  simpa only [one_smul, w360789, w686456, id_eq] using h

theorem w756036 (S : w366606 M) (j : ℕ) (s : OnePoint (ZMod p)) :
    w926984 p ((v259673 p).map (v343061 p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.w132972 v) (v343061 p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.w132972 (v343061 p s) := by
  have hq : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h := w878228 p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.w132972 v) (v343061 p s) (v259673 p) j
  simp only [smul_inv_smul₀ hq, (w314239 p j s).1, w513787] at h
  rw [h, inv_smul_smul₀ hq]

theorem w178421 {L : OnePoint K → w559729 M} (hL : w182691 p L) (ha : w471880 p L) (j : ℕ) :
    ∃ S : w366606 M, (∀ y, w105516 L y → ∀ a, S.v240138 (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.w132972 (v343061 p s)) (L (v343061 p s)) ≤ 3 / 2 * √M.v296260 / p ^ j := by
  obtain ⟨S, w050415, ge, u, lt⟩ := w054174 p hL ha j
  refine ⟨S, w050415, fun s => ?_⟩
  have flag : ∀ x w : w559729 M, (∀ a, w.step a = x.step (⌈a - 1 / 2⌉ / p ^ j)) →
      dist (((p : ℝ≥0) ^ j)⁻¹ • w) x ≤ 1 / 2 * √M.v296260 / p ^ j := fun x w hw => by
    have := w065423 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) fun a => by simpa using hw a
    rwa [show v296260 (v885827 M) = M.v296260 from w322504.w948958, NNReal.coe_pow, NNReal.coe_natCast] at this
  have node : ∀ v ∈ (v259673 p).map (v343061 (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.w132972 v) (L v) ≤ 1 / 2 * √M.v296260 / p ^ j := fun v w573381 => by
    simp only [w991588, Finset.mem_insert, Finset.mem_singleton] at w573381
    rcases w573381 with rfl | rfl | rfl <;> refine flag _ _ fun a => ?_
    · rw [S.w209998]; exact ge _
    · rw [S.w903118, u]
    · rw [S.w610117]
      show S.tow067741.v269580 (-⌈a - 1 / 2⌉) = _
      rw [lt, Int.cast_neg, neg_div, neg_neg]
  have e₂ := hL.w368210 s
  rw [← w991588 (K := K) p] at e₂
  rw [← w756036, ← e₂]
  refine (w228926 p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ node).trans_eq ?_)
  rw [Finset.card_map, w612760, nsmul_eq_mul]
  push_cast
  ring
end w357961.w080701.w280853
