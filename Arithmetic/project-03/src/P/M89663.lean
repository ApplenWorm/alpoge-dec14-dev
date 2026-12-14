module
public import P.M48432

public section

noncomputable section
namespace w439130.v447140
open MeasureTheory Set ENNReal

private def w707520 (a b : ℕ) (E V : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (b + 1),
    V ^ (a + k) * (E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial)

private def w367098 (m : ℕ) (E : ℝ) : Set (Fin m → ℝ) :=
  {v | (∀ j, 0 ≤ v j) ∧ ∑ j, v j ≤ E}

private def w188890 (m : ℕ) (X : Finset (Fin m)) (E V : ℝ) : Set (Fin m → ℝ) :=
  {v | (∀ j, 0 ≤ v j) ∧ ∑ j, v j ≤ E ∧ ∑ j ∈ X, v j < V}

private lemma w211119 {β : Type*} [AddCommMonoid β] {m : ℕ} (X : Finset (Fin (m + 1)))
    {i : Fin (m + 1)} (hi : i ∈ X) (f : Fin (m + 1) → β) :
    ∑ j ∈ X, f j =
      f i + ∑ k ∈ Finset.univ.filter (fun k => i.succAbove k ∈ X), f (i.succAbove k) := by
  have h : ∑ j ∈ X, f j = ∑ j, if j ∈ X then f j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [h, Fin.sum_univ_succAbove _ i, ite_eq_left hi, Finset.sum_filter]

private lemma w055604 (m : ℕ) : MeasurableSet {v : Fin m → ℝ | ∀ j, 0 ≤ v j} := by
  simp_rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply j)

private lemma w983181 (m : ℕ) (E : ℝ) :
    MeasurableSet (w367098 m E) :=
  (w055604 m).inter
    (measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j) measurable_const)

private lemma w684674 (m : ℕ) (X : Finset (Fin m)) (E V : ℝ) :
    MeasurableSet (w188890 m X E V) :=
  (w055604 m).inter
    ((measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
      measurable_const).inter
      (measurableSet_lt (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
        measurable_const))

private lemma w643591 {m : ℕ} (i : Fin (m + 1)) {S : Set (Fin (m + 1) → ℝ)}
    (hS : MeasurableSet S) :
    volume S = ∫⁻ t, volume {v : Fin m → ℝ | Fin.insertNth i t v ∈ S} := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i).symm
  rw [volume_pi, ← h.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply (hS.preimage h.measurable)]
  rfl

private lemma w576706 {F : ℝ → ℝ≥0∞} {g : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hg : Continuous g) (hg0 : ∀ t ∈ Icc 0 c, 0 ≤ g t)
    (w660186 : ∀ t ∈ Ioo 0 c, F t = ENNReal.ofReal (g t)) (hout : ∀ t ∉ Icc 0 c, F t = 0) :
    ∫⁻ t, F t = ENNReal.ofReal (∫ t in (0)..c, g t) := by
  have h1 : ∫⁻ t, F t = ∫⁻ t in Icc 0 c, F t := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1
    ext t
    by_cases ht : t ∈ Icc 0 c
    · simp [ht]
    · simp [ht, hout t ht]
  rw [h1, setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := c)).symm,
    setLIntegral_congr_fun measurableSet_Ioo w660186, setLIntegral_congr Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le hc, ofReal_integral_eq_lintegral_ofReal]
  · exact hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun t ht => hg0 t (Ioc_subset_Icc_self ht))

private lemma w099338 {m : ℕ} {E : ℝ} {v : Fin m → ℝ}
    (w573381 : v ∈ w367098 m E) : 0 ≤ E :=
  (Finset.sum_nonneg fun j _ => w573381.1 j).trans w573381.2

private lemma w951790 {m : ℕ} (i : Fin (m + 1)) (t E : ℝ) (v : Fin m → ℝ) :
    Fin.insertNth i t v ∈ w367098 (m + 1) E ↔ 0 ≤ t ∧ v ∈ w367098 m (E - t) := by
  simp only [w367098, mem_ofPred_eq, Fin.forall_iff_succAbove i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ i, le_sub_iff_add_le', and_assoc]

private lemma w682570 :
    ∀ (m : ℕ) (E : ℝ), 0 ≤ E → volume (w367098 m E) = ENNReal.ofReal (E ^ m / m.factorial)
  | 0, E, hE => by
    have h : w367098 0 E = univ := by
      ext v
      simp [w367098, hE]
    rw [h, volume_pi, Measure.pi_univ]
    simp
  | m + 1, E, hE => by
    rw [w643591 0 (w983181 _ _),
      w576706 (g := fun t => (E - t) ^ m / m.factorial) hE
        (by fun_prop) ?_ ?_ ?_]
    · congr 1
      have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ m) E (a := 0) (b := E)
      rw [intervalIntegral.integral_div, h, integral_pow, Nat.factorial_succ]
      simp only [sub_self, sub_zero]
      push_cast
      field_simp
      ring
    · intro t ht
      have : 0 ≤ E - t := by linarith [ht.2]
      positivity
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth 0 t v ∈ w367098 (m + 1) E} =
          w367098 m (E - t) := by
        ext v
        rw [mem_ofPred_eq, w951790]
        exact ⟨fun h => h.2, fun h => ⟨ht.1.le, h⟩⟩
      rw [h]
      exact w682570 m (E - t) (by linarith [ht.2])
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth 0 t v ∈ w367098 (m + 1) E} = ∅ := by
        ext v
        simp only [mem_ofPred_eq, w951790, mem_empty_iff_false, iff_false,
          not_and]
        intro h0 w573381
        have := w099338 w573381
        exact ht ⟨h0, by linarith⟩
      rw [h, measure_empty]

private lemma w188938 {m : ℕ} (X : Finset (Fin (m + 1))) {i : Fin (m + 1)}
    (hi : i ∈ X) (t E V : ℝ) (v : Fin m → ℝ) :
    Fin.insertNth i t v ∈ w188890 (m + 1) X E V ↔
      0 ≤ t ∧
        v ∈ w188890 m (Finset.univ.filter (fun k => i.succAbove k ∈ X)) (E - t) (V - t) := by
  simp only [w188890, mem_ofPred_eq, Fin.forall_iff_succAbove i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ i, w211119 X hi,
    le_sub_iff_add_le', lt_sub_iff_add_lt', and_assoc]

private lemma w829468 (b : ℕ) (E V : ℝ) : w707520 0 b E V = E ^ b / b.factorial := by
  have h := add_pow V (E - V) b
  rw [show V + (E - V) = E by ring] at h
  rw [h, Finset.sum_div]
  unfold w707520
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((b - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.cast_choose ℝ hk', zero_add]
  field_simp

private lemma w179810 (a b : ℕ) (E V : ℝ) :
    ∫ t in (0)..V, w707520 a b (E - t) (V - t) = w707520 (a + 1) b E V := by
  have h : ∀ t, w707520 a b (E - t) (V - t) = ∑ k ∈ Finset.range (b + 1),
      (V - t) ^ (a + k) * ((E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial)) := by
    intro t
    unfold w707520
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_sub_sub_cancel_right]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (by fun_prop : Continuous fun t : ℝ => (V - t) ^ (a + k) *
      ((E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial))).intervalIntegrable _ _]
  unfold w707520
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (a + k)) V (a := 0) (b := V)
  simp only [sub_self, sub_zero] at hc
  have h1 : ((a + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((b - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [intervalIntegral.integral_mul_const, hc, integral_pow, show a + 1 + k = a + k + 1 by ring,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma w287024 (a b : ℕ) {E V : ℝ} (hV : 0 ≤ V) (w601425 : V ≤ E) :
    0 ≤ w707520 a b E V :=
  Finset.sum_nonneg fun k _ => div_nonneg
    (mul_nonneg (pow_nonneg hV _) (pow_nonneg (sub_nonneg.2 w601425) _)) (by positivity)

private lemma w951183 : ∀ (a m : ℕ) (X : Finset (Fin m)) (E V : ℝ), X.card = a →
    0 < V → V ≤ E → volume (w188890 m X E V) = ENNReal.ofReal (w707520 a (m - a) E V)
  | 0, m, X, E, V, hX, hV, w601425 => by
    rw [Finset.card_eq_zero] at hX
    subst hX
    have h : w188890 m ∅ E V = w367098 m E := by
      ext v
      simp [w188890, w367098, hV]
    rw [h, w682570 m E (hV.le.trans w601425), Nat.sub_zero, w829468]
  | a + 1, 0, X, E, V, hX, hV, w601425 => by
    have : X.card = 0 := by
      rw [Finset.card_eq_zero]
      ext x
      exact x.elim0
    omega
  | a + 1, m + 1, X, E, V, hX, hV, w601425 => by
    obtain ⟨i, hi⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
    have hX' : (Finset.univ.filter (fun k => i.succAbove k ∈ X)).card = a := by
      have h := w211119 X hi (fun _ => (1 : ℕ))
      simp only [← Finset.card_eq_sum_ones] at h
      omega
    rw [w643591 i (w684674 _ _ _ _),
      w576706 (g := fun t => w707520 a (m - a) (E - t) (V - t))
        hV.le (by unfold w707520; fun_prop) ?_ ?_ ?_]
    · rw [w179810, show m + 1 - (a + 1) = m - a by omega]
    · intro t ht
      exact w287024 _ _ (by linarith [ht.2]) (by linarith)
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth i t v ∈ w188890 (m + 1) X E V} =
          w188890 m (Finset.univ.filter (fun k => i.succAbove k ∈ X)) (E - t) (V - t) := by
        ext v
        simp [w188938 X hi, ht.1.le]
      rw [h]
      exact w951183 a m _ (E - t) (V - t) hX' (by linarith [ht.2]) (by linarith)
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth i t v ∈ w188890 (m + 1) X E V} = ∅ := by
        ext v
        simp only [mem_ofPred_eq, w188938 X hi, mem_empty_iff_false, iff_false,
          not_and]
        intro h0 w573381
        have := (Finset.sum_nonneg fun j _ => w573381.1 j).trans_lt w573381.2.2
        exact ht ⟨h0, by linarith⟩
      rw [h, measure_empty]

private lemma w845724 (n : ℕ) (hn : 1 ≤ n) (E V : ℝ) (hE : 0 < E) :
    w707520 n (n - 1) E V = E ^ (2 * n - 1) / (2 * n - 1).factorial * w027890 n (V / E) := by
  unfold w707520 w027890
  rw [Finset.mul_sum, show n - 1 + 1 = n by omega]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k < n := Finset.mem_range.1 hk
  have h1 : n + k ≤ 2 * n - 1 := by omega
  have h2 : 2 * n - 1 - (n + k) = n - 1 - k := by omega
  have h3 : 2 * n - 1 = (n + k) + (n - 1 - k) := by omega
  have f1 : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f2 : ((n - 1 - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have w207706 : (((n + k) + (n - 1 - k)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.cast_choose ℝ h1, h2, h3, pow_add, one_sub_div hE.ne', div_pow, div_pow]
  field_simp
  ring

theorem w991748 : w409693 := by
  intro n w X E V hn hw hX hE hV w601425
  have w728137 : 0 < ∏ j, w j := Finset.prod_pos fun j _ => hw j
  have hL : ∀ u, Matrix.toLin' (Matrix.diagonal w) u = fun j => w j * u j := fun u => by
    ext j
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have w557112 : LinearMap.det (Matrix.toLin' (Matrix.diagonal w)) = ∏ j, w j := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
  have hpre : ∀ S, volume (Matrix.toLin' (Matrix.diagonal w) ⁻¹' S) =
      ENNReal.ofReal (∏ j, w j)⁻¹ * volume S := by
    intro S
    rw [Measure.addHaar_preimage_linearMap _ (by rw [w557112]; exact w728137.ne'), w557112,
      abs_of_pos (inv_pos.2 w728137)]
  have hnn : ∀ j (x : ℝ), 0 ≤ w j * x ↔ 0 ≤ x := fun j x => mul_nonneg_iff_of_pos_left (hw j)
  have w469651 : {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E ∧
      ∑ j ∈ X, w j * u j < V} =
      Matrix.toLin' (Matrix.diagonal w) ⁻¹' w188890 (2 * n - 1) X E V := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, hL, w188890, hnn]
  have w814490 : {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E} =
      Matrix.toLin' (Matrix.diagonal w) ⁻¹' w367098 (2 * n - 1) E := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, hL, w367098, hnn]
  have hfac : (0 : ℝ) < (2 * n - 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  refine ⟨?_, ?_⟩
  · rw [w469651, hpre]
    rcases hV.eq_or_lt with h0 | h0
    · subst h0
      have h : w188890 (2 * n - 1) X E 0 = ∅ := by
        ext v
        simp only [w188890, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun h _ => Finset.sum_nonneg fun j _ => h j
      have hb : w027890 n (0 / E) = 0 := by
        rw [zero_div]
        exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega)]; ring
      rw [h, measure_empty, mul_zero, hb]
      simp
    · rw [w951183 n _ X E V hX h0 w601425, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.2 w728137.le),
        ENNReal.toReal_ofReal (w287024 _ _ h0.le w601425),
        show 2 * n - 1 - n = n - 1 by omega,
        w845724 n hn E V hE]
      field_simp
  · rw [w814490, hpre, w682570 _ E hE.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.2 w728137.le), ENNReal.toReal_ofReal (by positivity)]
    field_simp

end w439130.v447140
