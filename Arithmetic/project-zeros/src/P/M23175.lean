module

public import P.M89799
public import P.M56433

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology Set

theorem w794710 (f : ℕ → ℝ) :
    ∑' p : Nat.Primes, f p = ∑' n : ℕ, if n.Prime then f n else 0 := by
  rw [show (∑' n : ℕ, if n.Prime then f n else 0) = ∑' n : ℕ, {p : ℕ | p.Prime}.indicator f n from
    tsum_congr fun n => by simp [Set.indicator_apply]]
  exact tsum_subtype {p : ℕ | p.Prime} f

theorem w762467 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (Real.log x), (w300364 (Real.log x) v - w300364 (Real.log x') v) *
        w006301 a (rexp v) =
      ∑' p : Nat.Primes, a p * Real.log p *
        (w873176 (x / p) / x - w873176 (x' / p) / x') := by
  have hx0 : 0 < x := by linarith
  have ht : 0 ≤ Real.log x := Real.log_nonneg hx
  have w654578 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  set t := Real.log x with w467053
  set t' := Real.log x' with w930153
  set F : ℕ → ℝ → ℝ := fun n v => if n.Prime then a n * Real.log n *
    (max (v - Real.log n) 0 * w300364 t v - max (v - Real.log n) 0 * w300364 t' v) else 0
    with hF
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi t)) := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      exact ((w304378 _ t ht).sub
        (w304378 _ t' ht)).const_mul _
    · simp only [hF, hn, ↓reduceIte]
      exact integrable_zero _ _ _
  have w107972 : ∀ n, ∫ v in Ioi t, F n v = if n.Prime then a n * Real.log n *
      (w873176 (x / n) / x - w873176 (x' / n) / x') else 0 := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      have w143865 : (0 : ℝ) < n := by exact_mod_cast hn.pos
      rw [integral_const_mul, integral_sub (w304378 _ t ht)
        (w304378 _ t' ht), ← w551212 hx0 w143865
        le_rfl, ← w551212 (hx0.trans_le hxx) w143865 w654578]
    · simp [hF, hn]
  have w201631 : ∀ n v, 0 ≤ F n v := by
    intro n v
    simp only [hF]
    split_ifs with hn
    · refine mul_nonneg (mul_nonneg (ha n) (Real.log_natCast_nonneg n)) ?_
      rw [← mul_sub]
      exact mul_nonneg (le_max_right _ _) (w955394 w654578 v).1
    · exact le_rfl
  have hW : IntegrableOn (fun v => (w300364 t v - w300364 t' v) *
      w006301 a (rexp v)) (Ioi t) :=
    w304945 hx hxx (w366915 a)
      (w262990 ha)
      (fun v => (w998381 ha' v).trans (w114907 v))
  have w998640 : ∀ N v, ∑ n ∈ Finset.range N, F n v ≤
      (w300364 t v - w300364 t' v) * w006301 a (rexp v) := by
    intro N v
    obtain ⟨K, hK⟩ := exists_nat_gt (rexp v)
    have hK' : rexp v < (max K N : ℕ) + 1 := by
      have : (K : ℝ) ≤ (max K N : ℕ) := by exact_mod_cast le_max_left K N
      linarith
    rw [w250881 a hK', Finset.mul_sum]
    have hsub : (Finset.range N).filter Nat.Prime ⊆ w943650 (max K N) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      simp only [w943650, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hn.2.pos, (hn.1.le.trans (le_max_right K N))⟩, hn.2⟩
    calc ∑ n ∈ Finset.range N, F n v
        = ∑ n ∈ (Finset.range N).filter Nat.Prime, (w300364 t v - w300364 t' v) *
            (a n * Real.log n * max (v - Real.log n) 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [hF]
          split_ifs
          · ring
          · rfl
      _ ≤ ∑ n ∈ w943650 (max K N), (w300364 t v - w300364 t' v) *
            (a n * Real.log n * max (v - Real.log n) 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
            mul_nonneg (w955394 w654578 v).1
              (mul_nonneg (mul_nonneg (ha n) (Real.log_natCast_nonneg n)) (le_max_right _ _))
  have w022392 : Summable fun n => ∫ v in Ioi t, F n v := by
    refine summable_of_sum_range_le (c := ∫ v in Ioi t, (w300364 t v - w300364 t' v) *
      w006301 a (rexp v)) (fun n => setIntegral_nonneg measurableSet_Ioi
        fun v _ => w201631 n v) fun N => ?_
    rw [← integral_finsetSum _ fun n _ => hint n]
    exact setIntegral_mono_on (integrable_finsetSum _ fun n _ => hint n) hW measurableSet_Ioi
      fun v _ => w998640 N v
  have hnorm : ∀ n, ∫ v, ‖F n v‖ ∂(volume.restrict (Ioi t)) = ∫ v in Ioi t, F n v := fun n =>
    integral_congr_ae (Eventually.of_forall fun v => Real.norm_of_nonneg (w201631 n v))
  have hsum : Summable fun n => ∫ v, ‖F n v‖ ∂(volume.restrict (Ioi t)) := by
    simp_rw [hnorm]
    exact w022392
  have hex := integral_tsum_of_summable_integral_norm hint hsum
  have w167635 : ∀ v, ∑' n, F n v =
      (w300364 t v - w300364 t' v) * w006301 a (rexp v) := by
    intro v
    obtain ⟨N, hN⟩ := exists_nat_gt (rexp v)
    have hz : ∀ n ∉ Finset.Ioc 0 N, F n v = 0 := by
      intro n hn
      simp only [hF]
      split_ifs with hp
      · have hn1 : N < n := by
          simp only [Finset.mem_Ioc, not_and, not_le] at hn
          exact hn hp.pos
        have hlt : v < Real.log n := by
          rw [Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos)]
          have h1 : (N : ℝ) < n := by exact_mod_cast hn1
          linarith
        rw [max_eq_right (by linarith)]
        ring
      · rfl
    rw [tsum_eq_sum hz, w250881 a (N := N) (by linarith), Finset.mul_sum,
      w943650, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hF]
    split_ifs
    · ring
    · ring
  calc ∫ v in Ioi t, (w300364 t v - w300364 t' v) * w006301 a (rexp v)
      = ∫ v in Ioi t, ∑' n, F n v := by simp_rw [w167635]
    _ = ∑' n, ∫ v in Ioi t, F n v := hex.symm
    _ = ∑' n : ℕ, if n.Prime then a n * Real.log n *
          (w873176 (x / n) / x - w873176 (x' / n) / x') else 0 :=
        tsum_congr w107972
    _ = _ := (w794710 fun n => a n * Real.log n *
          (w873176 (x / n) / x - w873176 (x' / n) / x')).symm

theorem w794095 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    w356871 a α (Real.log x') - w356871 a α (Real.log x) =
      (∑' p : Nat.Primes, a p * Real.log p *
          (w873176 (x / p) / x - w873176 (x' / p) / x')) -
        4 * α * Real.log (x' / x) := by
  have hx0 : 0 < x := by linarith
  have ht : 0 ≤ Real.log x := Real.log_nonneg hx
  have w654578 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have w270960 : Continuous fun v => w006301 a (rexp v) * rexp (-v) :=
    (w366915 a).mul (continuous_exp.comp continuous_neg)
  have w513270 : ∀ v, |w006301 a (rexp v) * rexp (-v)| ≤ 2 := fun v => by
    simpa using w695337 ha ha' le_rfl zero_le_one v
  have w774279 : IntegrableOn (fun v => w006301 a (rexp v) * rexp (-v) *
      (w507377 (Real.log x) v - w507377 (Real.log x') v)) (Ioi 0) :=
    ((w559394 w270960 w513270 (Real.log x') 0).sub
      (w559394 w270960 w513270 (Real.log x) 0)).congr_fun
      (fun v _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have w932084 : IntegrableOn (fun v => α * (w507377 (Real.log x) v - w507377 (Real.log x') v))
      (Ioi 0) :=
    ((w559394 (continuous_const (y := α)) (M := |α|)
      (fun _ => le_rfl) (Real.log x') 0).sub (w559394
        (continuous_const (y := α)) (M := |α|) (fun _ => le_rfl) (Real.log x) 0)).congr_fun
      (fun v _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have w579418 : ∫ v in Ioi 0, w006301 a (rexp v) * rexp (-v) *
      (w507377 (Real.log x) v - w507377 (Real.log x') v) =
      ∫ v in Ioi (Real.log x), (w300364 (Real.log x) v - w300364 (Real.log x') v) *
        w006301 a (rexp v) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union
      (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := Real.log x)) measurableSet_Ioi
      (w774279.mono_set (Ioc_union_Ioi_eq_Ioi ht ▸ subset_union_left))
      (w774279.mono_set (Ioc_union_Ioi_eq_Ioi ht ▸ subset_union_right))]
    have hI : ∫ v in Ioc 0 (Real.log x), w006301 a (rexp v) * rexp (-v) *
        (w507377 (Real.log x) v - w507377 (Real.log x') v) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun v w573381 => by
        rw [w441350 w573381.2, w441350 (w573381.2.trans w654578), sub_zero, mul_zero]]
      exact integral_zero _ _
    rw [hI, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [w300364]
    ring
  unfold w356871
  rw [w028253 (w435656 ha ha' hα hα')
    (w652635 a α) (w687988 a α)
    (w695337 ha ha' hα hα') ht w654578]
  have hsplit : ∫ v in Ioi 0, (w006301 a (rexp v) * rexp (-v) - α) *
      (w507377 (Real.log x) v - w507377 (Real.log x') v) =
      (∫ v in Ioi 0, w006301 a (rexp v) * rexp (-v) *
        (w507377 (Real.log x) v - w507377 (Real.log x') v)) -
      ∫ v in Ioi 0, α * (w507377 (Real.log x) v - w507377 (Real.log x') v) := by
    rw [← integral_sub w774279 w932084]
    congr 1
    funext v
    ring
  rw [hsplit, integral_const_mul, w575840 ht w654578, w579418,
    w762467 ha ha' hx hxx, Real.log_div (by linarith) hx0.ne']
  ring

end w883580
