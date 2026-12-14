module
public import P.M44549
public import P.M64211

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace w357961
namespace v767560
variable {ι G : Type*} [Group G] {X : ι → Type*} [∀ a, MetricSpace (X a)] [∀ a, v767560 (X a)]
  [∀ a, MulAction G (X a)] [∀ a, IsIsometricSMul G (X a)]

private theorem w717744 {κ : Type*} [Fintype κ] {Y : κ → Type*} [∀ a, MetricSpace (Y a)]
    (p q : PiLp 2 Y) : dist p q ^ 2 = ∑ a, dist (p.ofLp a) (q.ofLp a) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

theorem w453782 [Fintype ι] {w : ι → ℝ} (hw : ∀ a, 0 < w a) {K : ∀ a, Set (X a)} (hK : ∀ a, w248633 (K a))
    (x : ∀ a, X a) (hx : ∀ (g : G) a, g • x a ∈ K a) {r : ℝ}
    (hr : ∀ g : G, ∑ a, w a * dist (g • x a) (x a) ^ 2 ≤ r) :
    ∃ p : ∀ a, X a, (∀ a, p a ∈ K a) ∧ (∀ (g : G) a, g • p a = p a) ∧ ∑ a, w a * dist (p a) (x a) ^ 2 ≤ r := by
  classical
  have hr0 : 0 ≤ r := by simpa using hr 1
  have hx1 : ∀ a, x a ∈ K a := fun a => by simpa using hx 1 a
  let c : ι → {c : ℝ // 0 < c} := fun a => ⟨√(w a), Real.sqrt_pos.2 (hw a)⟩
  let Y := PiLp 2 fun a => w016305 (c a) (X a)
  let pr : ∀ a, Y → X a := fun a p => p.ofLp a
  let up : ∀ a, X a → w016305 (c a) (X a) := fun _ y => y
  have hd : ∀ p q : Y, dist p q ^ 2 = ∑ a, w a * dist (pr a p) (pr a q) ^ 2 := by
    intro p q
    rw [w717744]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (√(w a) * dist (pr a p) (pr a q)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (hw a).le]
  let _ : MulAction G Y :=
    { smul := fun g p => WithLp.toLp 2 fun a => up a (g • pr a p)
      one_smul := fun p => PiLp.ext fun a => one_smul G (pr a p)
      mul_smul := fun g h p => PiLp.ext fun a => mul_smul g h (pr a p) }
  have _ : IsIsometricSMul G Y := ⟨fun g => Isometry.of_dist_eq fun p q => by
    refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
    rw [hd, hd]
    exact Finset.sum_congr rfl fun a _ => congrArg (w a * · ^ 2) (dist_smul g (pr a p) (pr a q))⟩
  have hcont : ∀ a, Continuous (pr a) := by
    intro a
    have hs : 0 < √(w a) := Real.sqrt_pos.2 (hw a)
    refine (LipschitzWith.of_dist_le_mul (K := ⟨(√(w a))⁻¹, inv_nonneg.2 hs.le⟩) fun p q => ?_).continuous
    have h1 : (√(w a) * dist (pr a p) (pr a q)) ^ 2 ≤ dist p q ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hw a).le, hd]
      exact Finset.single_le_sum (f := fun b => w b * dist (pr b p) (pr b q) ^ 2)
        (fun b _ => mul_nonneg (hw b).le (sq_nonneg _)) (Finset.mem_univ a)
    have h2 := (pow_le_pow_iff_left₀ (by positivity) dist_nonneg two_ne_zero).1 h1
    change _ ≤ (√(w a))⁻¹ * _
    rw [inv_mul_eq_div, le_div_iff₀ hs]
    linarith
  let K' : Set Y := ⋂ a, pr a ⁻¹' K a
  let x' : Y := WithLp.toLp 2 fun a => up a (x a)
  have hK' : w248633 K' := by
    refine ⟨isClosed_iInter fun a => (hK a).closed.preimage (hcont a),
      fun p hp q hq t ht => Set.mem_iInter.2 fun a => ?_, ⟨x', Set.mem_iInter.2 fun a => hx1 a⟩⟩
    have hg : pr a (w281695 p q t) = w281695 (pr a p) (pr a q) t := (w879096 p q ht a).trans (w057232 (c a) (X := X a) (pr a p) (pr a q) ht)
    change pr a (w281695 p q t) ∈ K a
    rw [hg]
    exact (hK a).convex _ (Set.mem_iInter.1 hp a) _ (Set.mem_iInter.1 hq a) t ht
  obtain ⟨P, hPK, w005573, w513159⟩ := w545414 (G := G) hK' x' √r
    (fun g => Set.mem_iInter.2 fun a => hx g a) fun g => by
      calc dist (g • x') x' = √(dist (g • x') x' ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √r := Real.sqrt_le_sqrt (by rw [hd]; exact hr g)
  refine ⟨fun a => pr a P, Set.mem_iInter.1 hPK, fun g a => congrArg (pr a) (w005573 g), ?_⟩
  calc ∑ a, w a * dist (pr a P) (x a) ^ 2 = dist P x' ^ 2 := (hd P x').symm
    _ ≤ √r ^ 2 := pow_le_pow_left₀ dist_nonneg w513159 2
    _ = r := Real.sq_sqrt hr0

theorem w950084 (s : Finset ι) {w : ι → ℝ} (hw : ∀ a ∈ s, 0 < w a) {K : ∀ a, Set (X a)}
    (hK : ∀ a, w248633 (K a)) (o : ∀ a, X a) (ho : ∀ (g : G) a, g • o a = o a) (x : ∀ a, X a)
    (hx : ∀ (g : G) a, g • x a ∈ K a) :
    ∃ (p : ∀ a, X a) (g₀ : G), (∀ a, p a ∈ K a) ∧ (∀ g : G, ∀ a ∈ s, g • p a = p a) ∧
      ∑ a ∈ s, w a * dist (p a) (x a) ^ 2 ≤ 2 * ∑ a ∈ s, w a * dist (g₀ • x a) (x a) ^ 2 := by
  classical
  let f : G → ℝ := fun g => ∑ a ∈ s, w a * dist (g • x a) (x a) ^ 2
  have w029106 : ∀ g, 0 ≤ f g := fun g => Finset.sum_nonneg fun a ha => mul_nonneg (hw a ha).le (sq_nonneg _)
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨∑ a ∈ s, w a * (2 * dist (x a) (o a)) ^ 2, ?_⟩
    rintro _ ⟨g, rfl⟩
    refine Finset.sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ 2) (hw a ha).le
    have h := dist_smul g (x a) (o a)
    rw [ho g a] at h
    linarith [dist_triangle (g • x a) (o a) (x a), dist_comm (o a) (x a)]
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, ∀ g, f g ≤ 2 * f g₀ := by
    by_cases hM : 0 < sSup (Set.range f)
    · obtain ⟨_, ⟨g₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f) (half_lt_self hM)
      exact ⟨g₀, fun g => by linarith [le_csSup hbdd ⟨g, rfl⟩]⟩
    · exact ⟨1, fun g => by linarith [le_csSup hbdd ⟨g, rfl⟩, w029106 1]⟩
  obtain ⟨q, w469301, w990613, w146431⟩ := w453782 (ι := s) (X := fun a : s => X a) (w := fun a => w a)
    (fun a => hw a a.2) (K := fun a => K a) (fun a => hK a) (fun a => x a) (fun g a => hx g a)
    (r := 2 * f g₀) fun g => (Finset.sum_coe_sort s _).trans_le (hg₀ g)
  refine ⟨fun a => if h : a ∈ s then q ⟨a, h⟩ else x a, g₀, fun a => ?_, fun g a ha => ?_, ?_⟩
  · by_cases h : a ∈ s
    · simpa [h] using w469301 ⟨a, h⟩
    · simpa [h] using hx 1 a
  · simpa [ha] using w990613 g ⟨a, ha⟩
  · refine le_of_eq_of_le ?_ w146431
    rw [← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun a _ => by simp [a.2]

end v767560
end w357961
