module
public import P.M38207
import P.M87397
import P.M08401

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466
namespace v232698
variable {R : w913560} (S : v232698 R)
theorem w681517 {ι : Type} [Fintype ι] (𝔭 : ι → v921748) (p : ∀ a, (S.v485645 (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).v364617 R) (hd : Pairwise fun a a' => (𝔭 a).w712102 R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.v485645 _).w427330 x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.v485645 _).w427330 z (p a)) ≤
      -S.D (x ⊞ z) + ∑ a, (𝔭 a).depth R * (S.v485645 _).w427330 (x ⊞ z) (p a) := by
  have key := w556957 h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at key
  linarith

theorem w093220 (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (v921748.fin fun i => ∏ P ∈ Ps i, P).v364617 R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.v485645 (.fin P)).ν x) ((S.v485645 (.fin P)).ν y) ≤ e) :
    dist ((S.v485645 (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.v485645 (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, w577635, hle⟩ := S.w124151 h (fun i => w239379 (hP i)) x y
  refine hle.trans (he P ?_)
  filter_upwards [w577635] with i hi
  rwa [Nat.primeFactors_prod (hP i)] at hi

private theorem w605836 {v : ℕ → ℕ} (w573381 : R.v860484 (w220534 v)) {x z x' z' : S.X} {y w y' w' : ℕ → S.A.M.F}
    (hy : S.v208099 y x.1) (hw : S.v208099 w z.1) (hy' : S.v208099 y' x'.1) (hw' : S.v208099 w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((v921748.fin v).depth R * (dist x x' * w225675 z + w225675 x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.w464261 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.w464261 (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  have w463900 : Tendsto (fun i => Real.log (v i) / R.J i) (R.U : Filter ℕ) (𝓝 ((v921748.fin v).depth R)) :=
    w573381.w457222.1
  refine ⟨_, w463900.mul (((v208099.w470667 hy hy').mul (v208099.w753148 hw)).add
    ((v208099.w753148 hy').mul (v208099.w470667 hw hw'))), ?_⟩
  filter_upwards [S.w681733] with i hi
  have hl : (S.lam i : ℝ) ≠ 0 := by linarith [hi.1]
  have w513829 : R.J i ≠ 0 := by linarith [hi.2]
  have h := S.A.w152468 (v i) (y i) (y' i) (w i) (w' i)
  rw [Int.cast_natCast, Nat.abs_cast] at h
  rw [← sub_div, div_le_iff₀ (mul_pos (pow_pos (by linarith [hi.1]) 2) (by linarith [hi.2]))]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem w495121 {v : ℕ → ℕ} (w573381 : R.v860484 (w220534 v)) {x z : S.X} {y y'} (h : S.v208099 y x.1) (h' : S.v208099 y' z.1) :
    Tendsto (fun i => S.A.w464261 (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.w118274 v x z)) := by
  have hr := S.w851747 x
  have hr' := S.w851747 z
  have h0 : S.v208099 (fun _ => 0) (0 : S.X).1 := S.w647756
  obtain ⟨f₁, t₁, b₁⟩ := w605836 S w573381 hr hr' h0 h0
  obtain ⟨f₂, t₂, b₂⟩ := w605836 S w573381 h0 h0 hr hr'
  obtain ⟨C₁, hC₁⟩ : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), f₁ i ≤ C :=
    ⟨_, (t₁.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), f₂ i ≤ C :=
    ⟨_, (t₂.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  have hlim : Tendsto (fun i => S.A.w464261 (v i) (S.rep x i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.w118274 v x z)) := by
    refine w913560.v064218 (C := max C₁ C₂) ?_
    filter_upwards [b₁, b₂, hC₁, hC₂] with i h1 h2 h3 h4
    simp only [v746865.w062997, zero_div, sub_zero, zero_sub] at h1 h2
    exact abs_le.2 ⟨by linarith [le_max_right C₁ C₂], by linarith [le_max_left C₁ C₂]⟩
  obtain ⟨f₃, t₃, b₃⟩ := w605836 S w573381 h h' hr hr'
  obtain ⟨f₄, t₄, b₄⟩ := w605836 S w573381 hr hr' h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at t₃ t₄
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using hlim.sub t₄)
    (by simpa only [add_zero] using hlim.add t₃) ?_ ?_
  · filter_upwards [b₄] with i hi
    linarith
  · filter_upwards [b₃] with i hi
    linarith

theorem w166576 (v) (y z y' z' : S.X) (w573381 : R.v860484 (w220534 v)) : S.w118274 v y z - S.w118274 v y' z' ≤
    (v921748.fin v).depth R * (dist y y' * w225675 z + w225675 y' * dist z z') := by
  obtain ⟨f, hf, hb⟩ := w605836 S w573381 (S.w851747 y) (S.w851747 z) (S.w851747 y') (S.w851747 z')
  exact le_of_tendsto_of_tendsto ((S.w495121 w573381 (S.w851747 y) (S.w851747 z)).sub
    (S.w495121 w573381 (S.w851747 y') (S.w851747 z'))) hf hb

theorem w140549 (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (v921748.fin u).v364617 R)
    (hd : (v921748.fin v').depth R = 0) (w573381 : R.v860484 (w220534 v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.w118274 v y z = (v921748.fin u).depth R * (S.v485645 _).w427330 y ((S.v485645 (.fin u)).ν ((r : ℝ≥0) • z)) := by
  have w932241 := S.w851747 y
  have hu2 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := hu.1
  obtain ⟨w, hw, -, w752278, -⟩ := v208099.smul (S.w851747 z) (r : ℝ≥0)
  have hL := S.w797018 hu
  obtain ⟨w700477, hν⟩ := hL.w284144 ((r : ℝ≥0) • z) w hw
  have w355028 := hL.w949475 y (S.rep y) _ w932241 w700477
  rw [← hν] at w355028
  have w169087 := S.w885069 hu (f := fun i => S.A.w464261 (u i) (S.rep y i) (w i)) (w355028.congr' (by
    filter_upwards [hu2] with i hi
    have w713276 : ((u i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show u i ≠ 0 by omega)
    rw [v746865.w119051 w713276 _ _ (v928440 (u i)) fun ℓ hℓ =>
      v728124.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, by omega⟩)]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [v746865.w087282, padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2]))
  have t₁ : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have := w573381.w457222.1
    rwa [show R.v115716 (fun i => Real.log (v' i : ℝ)) = 0 from hd] at this
  have t₂ : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((v921748.fin u).depth R)) :=
    hu.w019688
  have w482155 := v208099.w753148 w932241
  have w317680 := v208099.w753148 (S.w851747 z)
  have w627172 : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun i => div_le_div_of_nonneg_right (w752278 i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.w550198)
  have hb := (t₁.mul (w482155.mul w317680)).add (t₂.mul (w482155.mul w627172))
  rw [zero_mul, mul_zero, mul_zero, add_zero] at hb
  have hdiff : Tendsto (fun i => S.A.w464261 (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
      S.A.w464261 (u i) (S.rep y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hu2, h0, S.w681733] with i hi w961853 hs
    have hl : (S.lam i : ℝ) ≠ 0 := by linarith [hs.1]
    have w513829 : R.J i ≠ 0 := by linarith [hs.2]
    have hpos : (0 : ℝ) < (S.lam i : ℝ) ^ 2 * R.J i := mul_pos (by positivity) (by linarith [hs.2])
    have key := S.A.w255571 (v' := v' i) (u := u i) (by exact_mod_cast w961853)
      (by exact_mod_cast (show u i ≠ 0 by omega)) r (S.rep y i) (S.rep z i) (w i)
    rw [Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast] at key
    rw [e i, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    push_cast
    refine key.trans (le_of_eq ?_)
    field_simp
  have hsum := w169087.add hdiff
  rw [add_zero] at hsum
  exact (hsum.congr fun i => by ring).limUnder_eq

theorem w375343 (v) (y z : S.X) (hd : (v921748.fin v).depth R = 0) (w573381 : R.v860484 (w220534 v)) : S.w118274 v y z = 0 := by
  have h0 : S.w118274 v 0 z = 0 := tendsto_nhds_unique (S.w495121 w573381 (x := 0) S.w647756 (S.w851747 z))
    (by simpa only [v746865.w062997, zero_div] using tendsto_const_nhds)
  have h1 := S.w166576 v y z 0 z w573381
  have h2 := S.w166576 v 0 z y z w573381
  rw [hd, zero_mul] at h1 h2
  linarith

private theorem w292816 :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ 2 ≤ u₀ R i ∧
      R.J i ≤ Real.log (u₀ R i) ∧ Real.log (u₀ R i) ≤ R.J i + 1 := by
  filter_upwards [R.hU (R.w513829.eventually_ge_atTop 1)] with i hi
  have hle : Real.exp (R.J i) ≤ (u₀ R i : ℝ) := Nat.le_ceil _
  have hlt : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h1 := Real.add_one_le_exp (R.J i)
  have h2 : Real.exp (R.J i) + 1 ≤ Real.exp (R.J i + 1) := by
    rw [Real.exp_add]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨hi, by exact_mod_cast (show (2 : ℝ) ≤ u₀ R i by linarith), ?_, ?_⟩
  · simpa using Real.log_le_log (Real.exp_pos _) hle
  · simpa using Real.log_le_log (by linarith) (hlt.le.trans h2)

theorem w641762 : (v921748.inf (u₀ R)).v364617 R ∧ (v921748.inf (u₀ R)).depth R = 1 := by
  have w513829 : Tendsto (fun i => (R.J i)⁻¹) (R.U : Filter ℕ) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp R.w513829).mono_left R.hU
  have w535351 : (v921748.inf (u₀ R)).depth R = 1 := by
    refine w913560.v999886 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using w513829.const_add (1 : ℝ)) ?_ ?_) <;>
      filter_upwards [w292816] with i hi <;> simp only [v921748.u]
    · rw [le_div_iff₀ (by linarith [hi.1])]; linarith [hi.2.2.1]
    · rw [div_le_iff₀ (by linarith [hi.1]), add_mul, one_mul, inv_mul_cancel₀ (by linarith [hi.1])]
      linarith [hi.2.2.2]
  refine ⟨⟨?_, ⟨2, ?_⟩, fun _ _ => by rw [w535351]; exact one_pos⟩, w535351⟩ <;>
    filter_upwards [w292816] with i hi
  · exact hi.2.1
  · have hpos : (0 : ℝ) < u₀ R i := Nat.cast_pos.2 (by omega)
    have := (Real.log_le_iff_le_exp hpos).1 (show Real.log (u₀ R i) ≤ 2 * R.J i by linarith)
    simpa [v921748.u] using this

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.v860484 (w220534 c))
include hac hc

private theorem w469012 :
    Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ) (𝓝 (R.v115716 fun i => Real.log (c i / a i))) ∧
      0 ≤ R.v115716 fun i => Real.log (c i / a i) := by
  obtain ⟨C, hC⟩ := hc
  have w700477 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧ Real.log (c i / a i) / R.J i ≤ C := by
    filter_upwards [hC, R.hU (R.w513829.eventually_gt_atTop 0)] with i hi w513829
    have ha : (1 : ℝ) ≤ a i := by exact_mod_cast (hac i).1
    have w910096 : (a i : ℝ) ≤ c i := by exact_mod_cast (hac i).2
    have hc1 : (0 : ℝ) < c i := by linarith
    refine ⟨div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).2 w910096)) w513829.le, (div_le_iff₀ w513829).2 ?_⟩
    calc Real.log (c i / a i) ≤ Real.log (c i) := Real.log_le_log (by positivity) (div_le_self hc1.le ha)
      _ ≤ C * R.J i := (Real.log_le_log hc1 (by simpa using hi)).trans_eq (Real.log_exp _)
  have ht := w913560.v064218 (w700477.mono fun i hi => abs_le.2 ⟨by linarith [hi.1], hi.2⟩)
  exact ⟨ht, ge_of_tendsto ht (w700477.mono fun i hi => hi.1)⟩

omit hc in
private theorem w639285 {u : ℕ → ℕ} (hu : (v921748.inf u).v364617 R) {ξ : ℝ≥0}
    (hlim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ) (𝓝 (ξ * (v921748.inf u).depth R)))
    {x z : S.X} {w w' : ℕ → S.A.M.F} {ρ ρ' : ℕ → ℕ} {C : ℝ} (hw : S.v208099 w x.1) (hw' : S.v208099 w' z.1)
    (w833458 : ∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (w i) (ρ i) ∧ w904492.w327685 (w' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ C * S.lam i ∧ (ρ' i : ℝ) ≤ C * S.lam i) :
    Tendsto (fun i => S.d.w731718 (w i) (w' i) (ρ i) (ρ' i) ((c i : ℚ) / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((v921748.inf u).depth R * (S.v485645 (.inf u)).w427330 x ((S.v485645 (.inf u)).ν (ξ • z)))) := by
  have hpos : 0 < (v921748.inf u).depth R := hu.2.2 u rfl
  have w502249 : Tendsto (fun i => Real.log |(((c i : ℚ) / a i : ℚ) : ℝ)| / Real.log (u i))
      (R.U : Filter ℕ) (𝓝 (ξ : ℝ)) := by
    have := hlim.div hu.w019688 hpos.ne'
    rw [mul_div_cancel_right₀ _ hpos.ne'] at this
    refine this.congr' ?_
    filter_upwards [R.hU (R.w513829.eventually_gt_atTop 0)] with i w513829
    have hq : |(((c i : ℚ) / a i : ℚ) : ℝ)| = (c i : ℝ) / a i := by
      push_cast; exact abs_of_nonneg (by positivity)
    simp only [Pi.div_apply, hq, div_div_div_cancel_right₀ w513829.ne']
    rfl
  have w313712 : ∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (w i) (ρ i) ∧ w904492.w327685 (w' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ C * S.lam i ∧ (ρ' i : ℝ) ≤ C * S.lam i ∧ 1 ≤ |((c i : ℚ) / a i)| := by
    filter_upwards [w833458] with i h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ((one_le_div (by exact_mod_cast (hac i).1)).2
      (by exact_mod_cast (hac i).2)).trans (le_abs_self _)⟩
  refine S.w885069 hu (f := fun i => S.d.w731718 (w i) (w' i) (ρ i) (ρ' i) ((c i : ℚ) / a i))
    (((S.w894015 hu).w731718 x z w w' ρ ρ' C (fun i => (c i : ℚ) / a i) ξ hw hw' w313712 w502249).congr fun i => ?_)
  show _ / _ = _ / _
  rw [mul_comm]
  rfl

theorem w608618 {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.v208099 y x.1) (h' : S.v208099 y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (y i) (ρ i) ∧ w904492.w327685 (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.w731718 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.w992900 a c x z)) := by
  obtain ⟨-, hs0⟩ := w469012 hac hc
  obtain ⟨w407711, hd₀⟩ := w641762 (R := R)
  have := w639285 S hac w407711 (ξ := (R.v115716 fun i => Real.log (c i / a i)).toNNReal)
    (by rw [hd₀, mul_one, Real.coe_toNNReal _ hs0]; exact (w469012 hac hc).1) h h' hρ
  rwa [hd₀, one_mul] at this

theorem w786942 (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (v921748.inf u).v364617 R)
    (hξ : R.v115716 (fun i => Real.log (c i / a i)) = ξ * (v921748.inf u).depth R) :
    S.w992900 a c y z = (v921748.inf u).depth R * (S.v485645 _).w427330 y ((S.v485645 (.inf u)).ν (ξ • z)) := by
  obtain ⟨hs, hs0⟩ := w469012 hac hc
  obtain ⟨w407711, hd₀⟩ := w641762 (R := R)
  set s := R.v115716 fun i => Real.log (c i / a i)
  have w409173 (A : ℝ≥0) : (S.v485645 (.inf (u₀ R))).w427330 (S.v311397 A y)
      ((S.v485645 (.inf (u₀ R))).ν (s.toNNReal • S.v311397 A z)) =
      (v921748.inf u).depth R * (S.v485645 (.inf u)).w427330 (S.v311397 A y) ((S.v485645 (.inf u)).ν (ξ • S.v311397 A z)) := by
    obtain ⟨w, hw, -, hwl⟩ := w184833 (w669250 A y) (Nat.le_ceil (2 * A))
    obtain ⟨w', hw', -, w785386⟩ := w184833 (w669250 A z) (Nat.le_ceil (2 * A))
    have w833458 : ∀ᶠ i in (R.U : Filter ℕ),
        w904492.w327685 (w i) (⌈2 * A⌉₊ * S.lam i) ∧ w904492.w327685 (w' i) (⌈2 * A⌉₊ * S.lam i) ∧
          ((⌈2 * A⌉₊ * S.lam i : ℕ) : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * S.lam i ∧
          ((⌈2 * A⌉₊ * S.lam i : ℕ) : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * S.lam i :=
      Eventually.of_forall fun i => ⟨hwl i, w785386 i, by push_cast; rfl, by push_cast; rfl⟩
    have := tendsto_nhds_unique
      (w639285 S hac w407711 (by rwa [hd₀, mul_one, Real.coe_toNNReal _ hs0]) hw hw' w833458)
      (w639285 S hac hu (by rwa [← hξ]) hw hw' w833458)
    rwa [hd₀, one_mul] at this
  have hl := (S.w727006 w407711).w072256 s.toNNReal y z
  simp only [w409173] at hl
  exact tendsto_nhds_unique hl (((S.w727006 hu).w072256 ξ y z).const_mul _)
end v232698

end w357961.w075803
