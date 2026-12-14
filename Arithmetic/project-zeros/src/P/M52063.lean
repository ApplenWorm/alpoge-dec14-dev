module
public import P.M85189
public import P.M80052
public import P.M05742
public import P.M32778
public import P.M47207

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w599229

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

def w925783 (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) : w228079 r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * min (a * b j μ) μ.toNNReal + a * c j μ

def w279135 (r : ℕ) (a : ℝ≥0) (b : ℕ → ℝ → ℝ≥0) : w228079 r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a * b j μ - μ.toNNReal)

theorem w344263 (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) :
    a • w631223 r b c = w925783 r a b c + w279135 r a b := by
  funext i j μ
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, w631223, w925783, w279135]
  have h : min (a * b j μ) μ.toNNReal + (a * b j μ - μ.toNNReal) = a * b j μ := by
    rcases le_total (a * b j μ) μ.toNNReal with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  calc a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ)
      = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a * b j μ) + a * c j μ := by ring
    _ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (min (a * b j μ) μ.toNNReal + (a * b j μ - μ.toNNReal)) + a * c j μ := by
        rw [h]
    _ = _ := by ring

theorem w448070 (L : w325693 p n) : w192414 n (w925783 r L.a L.b L.c) := by
  intro i
  obtain ⟨w367314, ⟨w808137, w287275⟩, hba, hbz⟩ := L.w118035
  obtain ⟨w672386, ⟨w708367, hBc⟩, hca, hcz⟩ := L.w510227
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * w808137) + L.a * w708367, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ : ℝ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * min (L.a * L.b m μ) μ.toNNReal + L.a * L.c m μ
    exact (measurable_const.mul ((measurable_const.mul (w367314 m)).min measurable_real_toNNReal)).add
      (measurable_const.mul (w672386 m))
  · exact add_le_add (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (w287275 m μ) (by positivity))) (by positivity))
      (mul_le_mul_of_nonneg_left (hBc m μ) (by positivity))
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min (mul_le_mul_of_nonneg_left (hba m μ) (by positivity))
      le_rfl) (by positivity)) (mul_le_mul_of_nonneg_left (hca m μ) (by positivity))
  · have w055743 := hbz m (L.w795644.trans hm)
    have hc0 := hcz m (L.w795644.trans hm)
    have hz : ∀ x : ℝ≥0, min 0 x = 0 := fun x => min_eq_left zero_le
    funext μ
    simp [w925783, w055743, hc0, hz]

theorem w536692 (L : w325693 p n) : w192414 n (w279135 r L.a L.b) := by
  intro i
  obtain ⟨w367314, ⟨w808137, w287275⟩, hba, hbz⟩ := L.w118035
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * w808137), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ : ℝ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a * L.b m μ - μ.toNNReal)
    exact measurable_const.mul ((measurable_const.mul (w367314 m)).sub measurable_real_toNNReal)
  · exact mul_le_mul_of_nonneg_left (tsub_le_self.trans (mul_le_mul_of_nonneg_left (w287275 m μ) (by positivity)))
      (by positivity)
  · exact mul_le_mul_of_nonneg_left (tsub_le_tsub_right (mul_le_mul_of_nonneg_left (hba m μ) (by positivity)) _)
      (by positivity)
  · have w055743 := hbz m (L.w795644.trans hm)
    funext μ
    simp [w279135, w055743]

theorem w676452 (L : w325693 p n) : w518834 p (w925783 r L.a L.b L.c) := by
  intro i j μ _
  simp only [w925783]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  have h' : ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) ≤ ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) :=
    Nat.cast_le.2 h
  exact add_le_add (mul_le_mul_of_nonneg_right h' (by positivity)) le_rfl

theorem w138142 (L : w325693 p n) : w518834 p (w279135 r L.a L.b) := by
  intro i j μ _
  simp only [w279135]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (by positivity)

theorem w217896 (L : w325693 p n) (i : Fin r) (l : ℕ) (μ : ℝ) :
    w925783 r L.a L.b L.c i.castSucc l μ ≤ w925783 r L.a L.b L.c i.succ l μ + μ.toNNReal := by
  simp only [w925783]
  have h : r - ((i.castSucc : Fin (r + 1)) : ℕ) = r - ((i.succ : Fin (r + 1)) : ℕ) + 1 := by
    show r - (i : ℕ) = r - ((i : ℕ) + 1) + 1
    have := i.2
    omega
  rw [h, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hm : min (L.a * L.b l μ) μ.toNNReal ≤ μ.toNNReal := min_le_right _ _
  calc _ = ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * min (L.a * L.b l μ) μ.toNNReal + L.a * L.c l μ +
        min (L.a * L.b l μ) μ.toNNReal := by ring
    _ ≤ _ := add_le_add le_rfl hm
omit [Fact p.Prime] in
private theorem w264562 : ∀ᵐ μ ∂(w099946 p), μ ∈ Set.Ico (1 : ℝ) p := by
  unfold w099946
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

private theorem w358453 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ B) (hgB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ B) :
    Integrable (fun μ => (w883580.v036057 p f μ : ℝ) * (w883580.v036057 p g μ : ℝ)) (w099946 p) := by
  obtain ⟨w439279, hBf⟩ := hfB
  obtain ⟨w269095, hBg⟩ := hgB
  have w187845 : Measurable (w883580.v036057 p f) := hf.indicator w883580.Cone.w196528
  have w894435 : Measurable (w883580.v036057 p g) := hg.indicator w883580.Cone.w196528
  refine Integrable.of_bound (w187845.coe_nnreal_real.mul w894435.coe_nnreal_real).aestronglyMeasurable
    ((w439279 : ℝ) * w269095) ?_
  filter_upwards [w264562 (p := p)] with μ hμ
  have h1 : w883580.v036057 p f μ ≤ w439279 := by
    unfold w883580.v036057
    exact (Set.indicator_le_self _ _ μ).trans (hBf μ hμ)
  have h2 : w883580.v036057 p g μ ≤ w269095 := by
    unfold w883580.v036057
    exact (Set.indicator_le_self _ _ μ).trans (hBg μ hμ)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' h1 h2

private theorem w960976 (r : ℕ) : ∑ i : Fin (r + 1), w920300.w047857.w687699 r i = 0 := by
  have h2 : (∑ i : Fin (r + 1), ((i : ℕ) : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [w920300.w047857.w687699, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  linarith

private theorem w057383 (i : Fin (r + 1)) : w920300.w047857.w687699 r (Fin.rev i) = -w920300.w047857.w687699 r i := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
  have e : r + 1 - ((i : ℕ) + 1) = r - (i : ℕ) := by omega
  simp only [w920300.w047857.w687699, Fin.val_rev, e, Nat.cast_sub hi]
  ring
theorem w962191 (L : w325693 p n) :
    3 * (w183652 p n (w925783 r L.a L.b L.c) (w186447 r L.a L.b L.c) +
      w362081 p n (w279135 r L.a L.b) (w186447 r L.a L.b L.c)) - w852782 p n (w186447 r L.a L.b L.c) =
      w183652 p n (w186447 r L.a L.b L.c) (w186447 r L.a L.b L.c) := by
  have w706453 : w192414 n (w925783 r L.a L.b L.c) := w448070 L
  have w178899 : w192414 n (w279135 r L.a L.b) := w536692 L
  have w216465 : w192414 n (w186447 r L.a L.b L.c) := w455554.w548344 L
  set Y := w925783 r L.a L.b L.c with hY
  set X := w279135 r L.a L.b with hX
  set K := w186447 r L.a L.b L.c with hK
  have w375114 : ∀ {T : w228079 r}, w192414 n T → ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, T i j μ ≤ B :=
    fun hT i j => by
      obtain ⟨-, ⟨B, hB⟩, -, -⟩ := hT i
      exact ⟨B, fun μ _ => hB j μ⟩
  have w252493 : ∀ {T : w228079 r}, w192414 n T → ∀ i j, Measurable (T i j) := fun hT i j => (hT i).1 j
  have w965897 : Measurable fun μ : ℝ => μ.toNNReal := measurable_real_toNNReal
  have w812121 : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, (fun μ : ℝ => μ.toNNReal) μ ≤ B :=
    ⟨(p : ℝ).toNNReal, fun μ hμ => Real.toNNReal_le_toNNReal hμ.2.le⟩
  have w774279 : ∀ i j, Integrable (fun μ => (w883580.v036057 p (Y i j) μ : ℝ) * (w883580.v036057 p (K i j) μ : ℝ)) (w099946 p) :=
    fun i j => w358453 (w252493 w706453 i j) (w252493 w216465 i j) (w375114 w706453 i j) (w375114 w216465 i j)
  have w932084 : ∀ i j, Integrable (fun μ => (w883580.v036057 p (X i j) μ : ℝ) *
      (w883580.v036057 p (K (Fin.rev i) j) μ : ℝ)) (w099946 p) :=
    fun i j => w358453 (w252493 w178899 i j) (w252493 w216465 _ j) (w375114 w178899 i j) (w375114 w216465 _ j)
  have w662666 : ∀ i j, Integrable (fun μ => (w883580.v036057 p (K i j) μ : ℝ) *
      (w883580.v036057 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (w099946 p) :=
    fun i j => w358453 (w252493 w216465 i j) w965897 (w375114 w216465 i j) w812121
  have w291834 : ∀ i j, Integrable (fun μ => (w883580.v036057 p (K i j) μ : ℝ) * (w883580.v036057 p (K i j) μ : ℝ)) (w099946 p) :=
    fun i j => w358453 (w252493 w216465 i j) (w252493 w216465 i j) (w375114 w216465 i j) (w375114 w216465 i j)
  have w167635 : ∀ j μ, ∑ i : Fin (r + 1), (3 * ((w883580.v036057 p (Y i j) μ : ℝ) * (w883580.v036057 p (K i j) μ : ℝ)) +
      3 * ((w883580.v036057 p (X i j) μ : ℝ) * (w883580.v036057 p (K (Fin.rev i) j) μ : ℝ)) -
      2 * (w920300.w047857.w687699 r i * ((w883580.v036057 p (K i j) μ : ℝ) * (w883580.v036057 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) =
      ∑ i : Fin (r + 1), (w883580.v036057 p (K i j) μ : ℝ) * (w883580.v036057 p (K i j) μ : ℝ) := by
    intro j μ
    by_cases hm : μ ∈ v383305 p
    swap
    · simp [w883580.v036057, Set.indicator_of_notMem hm]
    simp only [w883580.v036057, Set.indicator_of_mem hm]
    by_cases hh : μ ∈ w118222 (L.a : ℝ)
    swap
    · have h0 : ∀ i, K i j μ = 0 := fun i => by
        simp only [hK, w186447]
        exact Set.indicator_of_notMem hh _
      simp [h0]
    have ha' : (0 : ℝ) < L.a := NNReal.coe_pos.2 L.a_pos
    have w373281 : (0.76 : ℝ) * L.a ≤ μ := hh
    have hμ0 : 0 ≤ μ := by linarith
    have hB0 : (0 : ℝ) ≤ L.b j μ := NNReal.coe_nonneg _
    have w819175 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
    obtain ⟨m, w424745⟩ : ∃ m : ℝ, m = min ((L.a : ℝ) * (L.b j μ : ℝ)) μ := ⟨_, rfl⟩
    obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = max ((L.a : ℝ) * (L.b j μ : ℝ) - μ) 0 := ⟨_, rfl⟩
    obtain ⟨g, hgd⟩ : ∃ g : ℝ, g = w721260 (L.a : ℝ) L.b j μ := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + (r : ℝ) * (L.b j μ : ℝ) / 2) := ⟨_, rfl⟩
    have hg' : g = max 0 (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) := by rw [hgd, w424745]; rfl
    have w978027 : m + x = (L.a : ℝ) * (L.b j μ : ℝ) := by
      rw [w424745, hxd]
      rcases le_total ((L.a : ℝ) * (L.b j μ : ℝ)) μ with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    have hgg : g * (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) = g ^ 2 := by
      rw [hg']
      rcases le_total (6 * m - 3 * (L.a : ℝ) * (L.b j μ : ℝ) - 2 * μ) 0 with h | h
      · rw [max_eq_left h]; ring
      · rw [max_eq_right h]; ring
    have hg0 : 0 ≤ g := by rw [hg']; exact le_max_left _ _
    have w053551 : g ≤ 3 * (L.a : ℝ) * (L.b j μ : ℝ) := by
      rw [hg']
      refine max_le (by positivity) ?_
      have : m ≤ (L.a : ℝ) * (L.b j μ : ℝ) := by rw [w424745]; exact min_le_left _ _
      linarith
    have hρ : ∀ i : Fin (r + 1), -((r : ℝ) / 2) ≤ w920300.w047857.w687699 r i ∧ w920300.w047857.w687699 r i ≤ (r : ℝ) / 2 := fun i => by
      have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
      have w802658 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [w920300.w047857.w687699]
      constructor <;> linarith
    have w284176 : ∀ i, (K i j μ : ℝ) = A + g * w920300.w047857.w687699 r i := fun i => by
      have e : K i j μ = (A + g * w920300.w047857.w687699 r i).toNNReal := by
        rw [hA, hgd]
        simp only [hK, w186447]
        exact Set.indicator_of_mem hh _
      obtain ⟨h1, -⟩ := hρ i
      rw [e, Real.coe_toNNReal]
      rw [hA]
      nlinarith [mul_nonneg (sub_nonneg.2 w053551) (show (0 : ℝ) ≤ (r : ℝ) / 2 by positivity),
        mul_nonneg hg0 (show 0 ≤ w920300.w047857.w687699 r i + (r : ℝ) / 2 by linarith), mul_nonneg ha'.le w819175]
    have w082042 : ∀ i : Fin (r + 1), (Y i j μ : ℝ) = ((r : ℝ) / 2 + w920300.w047857.w687699 r i) * m + (L.a : ℝ) * L.c j μ :=
      fun i => by
        have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
        simp only [hY, w925783, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_min,
          Real.coe_toNNReal _ hμ0, Nat.cast_sub hi, ← w424745, w920300.w047857.w687699]
        ring
    have w221785 : ∀ i : Fin (r + 1), (X i j μ : ℝ) = ((r : ℝ) / 2 + w920300.w047857.w687699 r i) * x := fun i => by
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
      simp only [hX, w279135, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub_def,
        Real.coe_toNNReal _ hμ0, Nat.cast_sub hi, ← hxd, w920300.w047857.w687699]
      ring
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (g := fun i => (3 * m * A + 3 * ((r : ℝ) / 2 * m + (L.a : ℝ) * L.c j μ) * g +
        3 * x * A - 3 * ((r : ℝ) / 2) * x * g - 2 * μ * A - 2 * A * g) * w920300.w047857.w687699 r i) (fun i _ => by
        rw [w082042 i, w221785 i, w284176 i, w284176 (Fin.rev i), w057383, Real.coe_toNNReal _ hμ0]
        linear_combination (3 * ((r : ℝ) / 2) * A - 3 * g * w920300.w047857.w687699 r i ^ 2) * w978027 +
          w920300.w047857.w687699 r i ^ 2 * hgg - A * hA),
      ← Finset.mul_sum, w960976, mul_zero]
  have hL : 3 * (w183652 p n Y K + w362081 p n X K) - w852782 p n K = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (3 * ((w883580.v036057 p (Y i j) μ : ℝ) * (w883580.v036057 p (K i j) μ : ℝ)) +
      3 * ((w883580.v036057 p (X i j) μ : ℝ) * (w883580.v036057 p (K (Fin.rev i) j) μ : ℝ)) -
      2 * (w920300.w047857.w687699 r i * ((w883580.v036057 p (K i j) μ : ℝ) * (w883580.v036057 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂w099946 p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1),
        (3 * ((w883580.v036057 p (Y i j) μ : ℝ) * (w883580.v036057 p (K i j) μ : ℝ)) +
        3 * ((w883580.v036057 p (X i j) μ : ℝ) * (w883580.v036057 p (K (Fin.rev i) j) μ : ℝ)) -
        2 * (w920300.w047857.w687699 r i * ((w883580.v036057 p (K i j) μ : ℝ) * (w883580.v036057 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂w099946 p =
        ∑ i : Fin (r + 1), (3 * w025060 p (w883580.v036057 p (Y i j)) (w883580.v036057 p (K i j)) +
          3 * w025060 p (w883580.v036057 p (X i j)) (w883580.v036057 p (K (Fin.rev i) j)) -
          2 * (w920300.w047857.w687699 r i * w025060 p (w883580.v036057 p (K i j)) (w883580.v036057 p fun μ : ℝ => μ.toNNReal))) := fun j => by
      have hI : ∀ i, Integrable (fun μ => 3 * ((w883580.v036057 p (Y i j) μ : ℝ) * (w883580.v036057 p (K i j) μ : ℝ)) +
          3 * ((w883580.v036057 p (X i j) μ : ℝ) * (w883580.v036057 p (K (Fin.rev i) j) μ : ℝ))) (w099946 p) :=
        fun i => ((w774279 i j).const_mul 3).add ((w932084 i j).const_mul 3)
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub (hI i) (((w662666 i j).const_mul (w920300.w047857.w687699 r i)).const_mul 2),
          integral_add ((w774279 i j).const_mul 3) ((w932084 i j).const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      · intro i _
        exact (hI i).sub (((w662666 i j).const_mul (w920300.w047857.w687699 r i)).const_mul 2)
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    unfold w362081 w183652 w852782 w883580.Cone.v376252
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add, Function.comp_apply]
  have hR : w183652 p n K K = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (w883580.v036057 p (K i j) μ : ℝ) * (w883580.v036057 p (K i j) μ : ℝ) ∂w099946 p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1), (w883580.v036057 p (K i j) μ : ℝ) * (w883580.v036057 p (K i j) μ : ℝ) ∂w099946 p =
        ∑ i : Fin (r + 1), w025060 p (w883580.v036057 p (K i j)) (w883580.v036057 p (K i j)) := fun j => by
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact w291834 i j
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ => w167635 j μ)
private theorem w939034 {Γ : Type} (Y : w131897 → Γ) : v050344 Y (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [w903466.v720974]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [w903466.v720974]

theorem w768896 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : w325693 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → v617641)
    (hℓ : ∀ v, (ℓ v).v500975 p = v) {Δ : Type} {Z' : w131897 → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, v050344 Z' (y v)) (w512847 : w369767 Z) (w517611 : Indep Z Z') (s : v617641) :
    w225675 (w497057 S n (w186447 r L.a L.b L.c) Z s) ^ 2 ≤
      w530770 (w474316 S L r N ℓ y Z s) (w497057 S n (w186447 r L.a L.b L.c) Z s) := by
  classical
  have w706453 : w192414 n (w925783 r L.a L.b L.c) := w448070 L
  have w178899 : w192414 n (w279135 r L.a L.b) := w536692 L
  have w216465 : w192414 n (w186447 r L.a L.b L.c) := w455554.w548344 L
  have w285144 : w948984 p (w186447 r L.a L.b L.c) := w455554.w672513 L
  obtain ⟨u, hud⟩ : ∃ u : OnePoint (ZMod p) → W.M.F, u = fun v => if v ∈ N then y v else 0 := ⟨_, rfl⟩
  have hu : ∀ v, w406324 (u v) := by
    intro v
    rw [hud]
    dsimp only
    split_ifs with w573381
    · exact (hy v w573381).w982659 w517611.2.1
    · exact ⟨∅, w939034 _⟩
  have key := w920300.w047857.w843151 S hW hn w512847 w216465 w285144 N (fun _ => w925783 r L.a L.b L.c)
    (fun _ => w279135 r L.a L.b) (fun _ => w706453) (fun _ => w178899) (fun _ => w138142 L)
    (fun _ i l μ _ _ => w217896 L i l μ) ℓ ℓ hℓ hℓ (fun _ _ => w676452 L) u hu s
  simp only [Finset.sum_const, hN, nsmul_eq_mul, Nat.cast_ofNat] at key
  have w833458 : v812354 p N (fun v => w497057 S n (w925783 r L.a L.b L.c) Z (ℓ v) ⊞₂ w497057 S n (w279135 r L.a L.b) Z (ℓ v) ⊞₂
      u v) (s.v500975 p) = w474316 S L r N ℓ y Z s := by
    unfold w474316
    apply w714229.w996528
    intro v w573381
    rw [w344263, w758648 S w706453 w178899 w512847]
    simp only [hud, if_pos w573381]
  have hn2 : w225675 (w497057 S n (w186447 r L.a L.b L.c) Z s) ^ 2 = w183652 p n (w186447 r L.a L.b L.c) (w186447 r L.a L.b L.c) := by
    rw [← w920300.w047857.w157749 S w216465 w216465 w512847 s]
    unfold w530770
    rw [dist_self]
    ring
  rw [hn2, ← w962191 L, ← w833458]
  exact key

end w920300.w651662.w599229
