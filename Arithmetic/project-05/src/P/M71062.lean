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

theorem w453782 [Fintype ι] {w : ι → ℝ} (hw : ∀ a, 0 < w a) {K : ∀ a, Set (X a)} (hK : ∀ a, w248633 (K a))
    (x : ∀ a, X a) (hx : ∀ (g : G) a, g • x a ∈ K a) {r : ℝ}
    (hr : ∀ g : G, ∑ a, w a * dist (g • x a) (x a) ^ 2 ≤ r) :
    ∃ p : ∀ a, X a, (∀ a, p a ∈ K a) ∧ (∀ (g : G) a, g • p a = p a) ∧ ∑ a, w a * dist (p a) (x a) ^ 2 ≤ r := by
  let Y : ι → Type _ := fun a => w016305 ⟨√(w a), Real.sqrt_pos.2 (hw a)⟩ (X a)
  let c : PiLp 2 Y → ∀ a, X a := fun p a => p.ofLp a
  have w375710 : ∀ p q : PiLp 2 Y, dist p q ^ 2 = ∑ a, w a * dist (c p a) (c q a) ^ 2 := fun p q => by
    have e : ∑ a, w a * dist (c p a) (c q a) ^ 2 = ∑ a, dist (p.ofLp a) (q.ofLp a) ^ (2 : ℝ) :=
      Finset.sum_congr rfl fun a _ => by
        change _ = (√(w a) * dist (c p a) (c q a)) ^ (2 : ℝ)
        rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hw a).le]
    rw [e, PiLp.dist_eq_sum (by norm_num), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  let : MulAction G (PiLp 2 Y) :=
    { smul := fun g p => WithLp.toLp 2 fun a => (g • c p a : X a)
      one_smul := fun p => congrArg (WithLp.toLp 2) (funext fun a => one_smul G (c p a))
      mul_smul := fun g h p => congrArg (WithLp.toLp 2) (funext fun a => mul_smul g h (c p a)) }
  have smul_apply : ∀ (g : G) (p : PiLp 2 Y) a, c (g • p) a = g • c p a := fun _ _ _ => rfl
  have : IsIsometricSMul G (PiLp 2 Y) := ⟨fun g => Isometry.of_dist_eq fun p q => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w375710, w375710]
    simp only [smul_apply, dist_smul]⟩
  have cont : ∀ a, Continuous fun p => c p a := fun a => by
    refine (LipschitzWith.of_dist_le_mul (K := (√(w a)).toNNReal⁻¹) fun p q => ?_).continuous
    rw [NNReal.coe_inv, Real.coe_toNNReal _ (Real.sqrt_nonneg _), le_inv_mul_iff₀ (Real.sqrt_pos.2 (hw a))]
    exact PiLp.dist_apply_le p q a
  have conv : w248633 {p : PiLp 2 Y | ∀ a, c p a ∈ K a} := by
    refine ⟨?_, fun p hp q hq t ht a => ?_, WithLp.toLp 2 fun a => (hK a).ne.some, fun a => (hK a).ne.some_mem⟩
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun a => (hK a).closed.preimage (cont a)
    · have e : c (w281695 p q t) a = w281695 (c p a) (c q a) t :=
        (w879096 p q ht a).trans (w057232 (X := X a) _ _ _ ht)
      exact e ▸ (hK a).convex _ (hp a) _ (hq a) t ht
  have w575353 : 0 ≤ r := le_trans (Finset.sum_nonneg fun a _ => mul_nonneg (hw a).le (sq_nonneg _)) (hr 1)
  obtain ⟨p, hp, fix, w305471⟩ := w545414 (G := G) conv (WithLp.toLp 2 x) √r hx fun g =>
    Real.le_sqrt_of_sq_le ((w375710 _ _).trans_le (hr g))
  exact ⟨c p, hp, fun g a => congrArg (fun q => c q a) (fix g),
    (w375710 p (WithLp.toLp 2 x)).symm.trans_le ((Real.le_sqrt dist_nonneg w575353).1 w305471)⟩

theorem w950084 (s : Finset ι) {w : ι → ℝ} (hw : ∀ a ∈ s, 0 < w a) {K : ∀ a, Set (X a)}
    (hK : ∀ a, w248633 (K a)) (o : ∀ a, X a) (ho : ∀ (g : G) a, g • o a = o a) (x : ∀ a, X a)
    (hx : ∀ (g : G) a, g • x a ∈ K a) :
    ∃ (p : ∀ a, X a) (g₀ : G), (∀ a, p a ∈ K a) ∧ (∀ g : G, ∀ a ∈ s, g • p a = p a) ∧
      ∑ a ∈ s, w a * dist (p a) (x a) ^ 2 ≤ 2 * ∑ a ∈ s, w a * dist (g₀ • x a) (x a) ^ 2 := by
  classical
  let f : G → ℝ := fun g => ∑ a ∈ s, w a * dist (g • x a) (x a) ^ 2
  have bdd : BddAbove (Set.range f) := by
    refine ⟨∑ a ∈ s, w a * (2 * dist (x a) (o a)) ^ 2, Set.forall_mem_range.2 fun g => ?_⟩
    refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hw a ha).le
    have h := dist_triangle_right (g • x a) (x a) (o a)
    rw [← ho g a, dist_smul, ho g a, ← two_mul] at h
    exact pow_le_pow_left₀ dist_nonneg h 2
  have w305471 : ∃ g₀, ∀ g, f g ≤ 2 * f g₀ := by
    have one : f 1 = 0 := by simp [f]
    rcases (one.ge.trans (le_ciSup bdd 1)).eq_or_lt with h | h
    · exact ⟨1, fun g => by rw [one, mul_zero, h]; exact le_ciSup bdd g⟩
    · obtain ⟨g₀, h₀⟩ := exists_lt_of_lt_ciSup (half_lt_self h)
      exact ⟨g₀, fun g => by linarith [le_ciSup bdd g]⟩
  obtain ⟨g₀, h₀⟩ := w305471
  obtain ⟨p, mem, fix, le⟩ := w453782 (G := G) (X := fun a : s => X a) (w := fun a => w a)
    (fun a => hw a a.2) (fun a => hK a) (fun a => x a) (fun g a => hx g a) (r := 2 * f g₀)
    fun g => (Finset.sum_coe_sort s fun a => w a * dist (g • x a) (x a) ^ 2).trans_le (h₀ g)
  refine ⟨fun a => if h : a ∈ s then p ⟨a, h⟩ else x a, g₀, fun a => ?_, fun g a ha => ?_, le_trans ?_ le⟩
  · dsimp only
    split_ifs with h
    exacts [mem ⟨a, h⟩, by simpa using hx 1 a]
  · simpa only [dite_eq_left ha] using fix g ⟨a, ha⟩
  · rw [← Finset.sum_coe_sort s]
    exact (Finset.sum_congr rfl fun a _ => by simp only [dite_eq_left a.2]).le

end v767560
end w357961
