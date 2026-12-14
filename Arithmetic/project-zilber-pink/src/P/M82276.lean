module
public import P.M52649
public import P.M07717
public import P.M55814
public import P.M17391
public import P.M75330
public import P.M87557
public import P.M38119
public import P.M01794
public import P.M69371
public import P.M08063

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
namespace w548397
open w883580.v088177

section w116301
variable {w : w178017} {κ : ℕ} {ω : v052466} {g : w566519} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA w563421 : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem w149376 (w907243 : w264242 κ ω g L m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) w907243.m_ge
  have hκ := w907243.w451418
  have w848464 : (1 : ℝ) ≤ 200 * ℓ := by linarith [w907243.w378657]
  have hℓ : ℓ ≤ m := by
    calc ℓ ≤ 200 * ℓ := by linarith [w907243.w378657]
      _ ≤ (200 * ℓ) ^ κ := le_self_pow₀ w848464 (by omega)
      _ ≤ m := w907243.w182705
  have w578794 : (m : ℝ) ^ 3 ≤ S := (pow_le_pow_right₀ hm (by omega)).trans w907243.w414919
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) w578794
  have w721472 : (m : ℝ) ^ 3 ≤ wd :=
    w578794.trans ((le_self_pow₀ hS1 (by norm_num)).trans (w930348 w907243))
  refine ⟨hm, hℓ, w578794, w721472, ?_⟩
  have hA := w907243.w349825
  have w671926 : (0 : ℝ) ≤ 2 ^ h := by positivity
  calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := by gcongr
    _ = 4 * (m : ℝ) ^ 12 := by ring
    _ ≤ (m : ℝ) ^ 13 := by
      have : (4 : ℝ) ≤ m := le_trans (by norm_num) w907243.m_ge
      have h12 : (0 : ℝ) ≤ (m : ℝ) ^ 12 := by positivity
      calc 4 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := by gcongr
        _ = (m : ℝ) ^ 13 := by ring
    _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm (by omega)
    _ ≤ S := w907243.w414919

theorem w943244 (w907243 : w264242 κ ω g L m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
  obtain ⟨hm, -, -, w721472, -⟩ := w149376 w907243
  have w807260 : 0 ≤ wd := le_trans (by positivity) w721472
  have w122429 : 0 ≤ 200 * ℓ := by linarith [w907243.w378657]
  have w671926 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 :=
    calc (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 9 := pow_le_pow_right₀ hm (by norm_num)
      _ = ((m : ℝ) ^ 3) ^ 3 := by ring
      _ ≤ wd ^ 3 := by gcongr
  calc ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ
      ≤ (2 * (m : ℝ) ^ 6) ^ 2 * m * (m * wd) * m := by
        gcongr
        · exact w907243.w349825
        · exact w907243.w182705
    _ = 4 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
    _ ≤ 4 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by gcongr
    _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
      have : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
      nlinarith
    _ ≤ G := w907243.w014980

theorem w794981 (w907243 : w264242 κ ω g L m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, w849085 (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    w263960 ω S (2 * m) a := by
  obtain ⟨hm, hℓ, w578794, -, w001722⟩ := w149376 w907243
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) w578794
  refine ⟨fun P hP => ⟨hst P hP, fun x i μ => (hle P x i μ).trans hS1⟩, hc.trans w001722, fun P hP => ?_⟩
  have w463900 := w907243.w278835 P hP
  have w823810 : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  push_cast
  calc 2 * (m : ℝ) * Real.log (P : ℕ) ≤ 2 * m * m := by gcongr; exact w463900.trans hℓ
    _ ≤ (m : ℝ) ^ 3 := by
      have : (2 : ℝ) ≤ m := le_trans (by norm_num) w907243.m_ge
      have : (0 : ℝ) ≤ m * m := by positivity
      nlinarith
    _ ≤ S := w578794

theorem w056304 (A α : ℕ) {x y : ℝ} (hxy : x ≤ y) : v117186 A α x ≤ v117186 A α y := by
  unfold v117186
  exact min_le_min le_rfl (max_le_max (by gcongr) le_rfl)

theorem w744960 {x y z : ℝ≥0} (h : min 1 (x + y + z) = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 : x + y + z = 0 := by
    rcases min_choice (1 : ℝ≥0) (x + y + z) with h' | h'
    · rw [h'] at h; exact absurd h one_ne_zero
    · rwa [h'] at h
  obtain ⟨hxy, hz⟩ := add_eq_zero.mp h1
  obtain ⟨hx, hy⟩ := add_eq_zero.mp hxy
  exact ⟨hx, hy, hz⟩

theorem w413199 (B₁ : ℕ) : 0 ≤ w039292 B₁ := by
  unfold w039292
  have : (1 : ℝ) ≤ (w985889 B₁ : ℝ) := by unfold w985889; norm_cast; omega
  have := Real.log_nonneg this
  linarith

theorem w554089 (hT : w760944 g L m (2 ^ h) k wd r iA w563421) (α a : Fin (2 ^ h)) :
    w849085 (2 * m) (fun i μ =>
      (v117186 (2 ^ h) a (w698318 m k wd (r α) μ i / w039292 (w592532 m))).toNNReal) := by
  refine ⟨fun i => ?_, ⟨1, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · have hc : Continuous (v117186 (2 ^ h) a) := by
      unfold v117186; fun_prop
    exact (hc.measurable.comp ((w410597 m k wd (r α) i).div_const _)).real_toNNReal
  · have : v117186 (2 ^ h) a (w698318 m k wd (r α) μ i / w039292 (w592532 m)) ≤ 1 := by
      unfold v117186; exact min_le_left _ _
    simpa using this
  · apply Real.toNNReal_le_toNNReal
    apply w056304
    exact div_le_div_of_nonneg_right (w261780 m k wd (r α) μ (Nat.le_succ i))
      (w413199 _)
  · funext μ
    have hj := congrFun ((w751088 (ℓ := 0) hT α a).2.2.2 i hi) μ
    exact (w744960 hj).1

theorem w055547 (w907243 : w264242 κ ω g L m h k Y ℓ S G wd)
    (hT : w760944 g L m (2 ^ h) k wd r iA w563421) (w105730 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : w755899 κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (v117186 (2 ^ h) a (w698318 m k wd (r α) μ i / w039292 (w592532 m))).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ =>
              (v117186 (2 ^ h) (w105730 x).2 (w698318 m k wd (r (w105730 x).1) μ i / w039292 (w592532 m))).toNNReal)
        (fun _ => q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, w721472, w001722⟩ := w149376 w907243
  have w807260 : 0 ≤ wd := le_trans (by positivity) w721472
  have w122429 : 0 ≤ 200 * ℓ := by linarith [w907243.w378657]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have w757326 := w943244 w907243
  have hB1 : (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    refine le_trans ?_ w757326
    have : 0 ≤ (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by positivity
    nlinarith
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  have w662413 : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ =
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w234193 : ∑ _a : Fin (2 ^ h), ((m : ℝ) ^ 30)⁻¹ = (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBs : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    rw [w662413]; refine le_trans (le_of_eq ?_) w757326; ring
  have he : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have w681908 : ∀ (α : Fin (2 ^ h)) (P : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ),
      (((v117186 (2 ^ h) a (w698318 m k wd (r α) μ i / w039292 (w592532 m))).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    intro α P a i μ
    have : v117186 (2 ^ h) a (w698318 m k wd (r α) μ i / w039292 (w592532 m)) ≤ 1 := by
      unfold v117186; exact min_le_left _ _
    simpa using this
  have w774804 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by rw [hcast]; exact w001722
  have w728137 := w178017.v753664.v227210 (w := w) w907243.w219248 (n := 2 * m) (A := 2 ^ h) w774804
    (s := fun α (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
      (v117186 (2 ^ h) a (w698318 m k wd (r α) μ i / w039292 (w592532 m))).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ)
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hB1) hBs (fun _ => he)
    (fun α _ _ a => w554089 hT α a) w681908 (w949667 w907243 hq _).1 H
  have hst : w263960 ω S (2 * m) (fun (_ : Nat.Primes) (x : Fin (2 ^ h) × Fin (2 ^ h)) i μ =>
      (v117186 (2 ^ h) x.1 (w698318 m k wd (r x.2) μ i / w039292 (w592532 m))).toNNReal) := by
    refine w794981 w907243 ?_ (fun _ _ x => w554089 hT x.2 x.1) (fun P x => w681908 x.2 P x.1)
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [sq]
  have w795422 := w230065.w912861 (w := w) ((Equiv.prodComm _ _).trans w105730.symm) (q := fun _ : σ => q)
    (p := fun _ => q) (fun _ => rfl)
    (a' := fun (_ : Nat.Primes) (x : σ) i μ =>
      (v117186 (2 ^ h) (w105730 x).2 (w698318 m k wd (r (w105730 x).1) μ i / w039292 (w592532 m))).toNNReal)
    hst (fun P _ y => by simp [Equiv.prodComm]) w728137
  refine w178017.v753664.mono' w795422 ?_ ?_
  · rw [w662413]
  · rw [w234193]

theorem w823224 (g : w566519) {i j : ℕ} (hij : i < j) : Disjoint (g.w158275 i) (g.w158275 j) := by
  unfold w566519.w158275
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨h2, -⟩
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (j * g.η) := by
    have := g.w751549
    have := g.w890138
    gcongr
  linarith

theorem w803384 {L : ℕ} (t : v298554 g L) (iA d : ℕ) (μ : ℝ) :
    t.w114037 iA d μ ≤ 1 := by
  unfold v298554.w114037
  calc ∑ i ∈ Finset.range iA, (if d < t.w721853 i then (g.w158275 i).indicator 1 μ else 0)
      ≤ ∑ i ∈ Finset.range iA, (g.w158275 i).indicator (1 : ℝ → ℝ≥0) μ :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ ≤ 1 := by
      by_cases hμ : ∃ i ∈ Finset.range iA, μ ∈ g.w158275 i
      · obtain ⟨i₀, hi₀, w934141⟩ := hμ
        have w713276 : ∀ j ∈ Finset.range iA, j ≠ i₀ → (g.w158275 j).indicator (1 : ℝ → ℝ≥0) μ = 0 := by
          intro j _ hj
          apply Set.indicator_of_notMem
          intro w257032
          rcases lt_or_gt_of_ne hj with h' | h'
          · exact Set.disjoint_left.mp (w823224 g h') w257032 w934141
          · exact Set.disjoint_left.mp (w823224 g h') w934141 w257032
        rw [Finset.sum_eq_single_of_mem i₀ hi₀ w713276]
        simp [Set.indicator_of_mem w934141]
      · push Not at hμ
        rw [Finset.sum_eq_zero (fun i hi => Set.indicator_of_notMem (hμ i hi) _)]
        exact zero_le_one

theorem w511936 (hT : w760944 g L m (2 ^ h) k wd r iA w563421) (α a : Fin (2 ^ h)) :
    w849085 (2 * m) ((w347701 hT α a α.isLt).w114037 L) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => w803384 _ _ _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold v298554.w114037
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_one.indicator (by unfold w566519.w158275; exact measurableSet_Ioc)
    · exact measurable_const
  · unfold v298554.w114037
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < (w347701 hT α a α.isLt).w721853 i
    · have h2 : d < (w347701 hT α a α.isLt).w721853 i := by omega
      simp [h1, h2]
    · simp [h1]
  · funext μ
    have hj := congrFun ((w751088 (ℓ := 0) hT α a).2.2.2 d hd) μ
    exact (w744960 hj).2.2

theorem w853585 (w907243 : w264242 κ ω g L m h k Y ℓ S G wd)
    (hT : w760944 g L m (2 ^ h) k wd r iA w563421) (w105730 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : w755899 κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) =>
        (w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt).w114037 L) (fun _ => q) (m * wd) ((m : ℝ) ^ 38)⁻¹) :
    w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) =>
        (w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt).w114037 L) (fun _ => q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, w721472, w001722⟩ := w149376 w907243
  have w807260 : 0 ≤ wd := le_trans (by positivity) w721472
  have w848464 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ (by linarith [w907243.w378657])
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have w757326 := w943244 w907243
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr w105730, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsum : ∑ _x : σ, (m : ℝ) * wd = Fintype.card σ * (m * wd) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w234193 : ∑ _x : σ, ((m : ℝ) ^ 38)⁻¹ = Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBs : ∑ _x : σ, (m : ℝ) * wd ≤ G := by
    rw [hsum, hcard]
    refine le_trans ?_ w757326
    have h0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) := by positivity
    calc ((2 : ℝ) ^ h) ^ 2 * (m * wd) = ((2 : ℝ) ^ h) ^ 2 * (m * wd) * 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) * m * (200 * ℓ) ^ κ := by gcongr
      _ = ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  have hB : (m : ℝ) * wd ≤ G := by
    refine le_trans ?_ hBs
    rw [hsum, hcard]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ hA1
    have h0 : 0 ≤ (m : ℝ) * wd := by positivity
    nlinarith
  have he : ((m : ℝ) ^ 38)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hσ : (Fintype.card σ : ℝ) ≤ S := hcard ▸ w001722
  have hsg := w178017.v753664.w411200 (w := w) w907243.w219248 (n := 2 * m) hσ
    (s := fun x (_ : Nat.Primes) => (w347701 hT (w105730 x).1 (w105730 x).2 (w105730 x).1.isLt).w114037 L)
    (q := fun _ => q) (B := fun _ => (m : ℝ) * wd) (e := fun _ => ((m : ℝ) ^ 38)⁻¹)
    (fun _ => hB) hBs (fun _ => he) (fun x _ _ => w511936 hT (w105730 x).1 (w105730 x).2)
    (fun x _ d μ => by exact_mod_cast w803384 _ L d μ) (w949667 w907243 hq σ).1 H
  refine w178017.v753664.mono' hsg ?_ ?_
  · rw [hsum]
  · rw [w234193]

end w116301

end w548397
end w883580
