module
public import P.M05742
public import P.M89815

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w925054
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem w839230 (x y : W.M.F) : dist x y ^ 2 = w530770 x x + w530770 y y - 2 * w530770 x y := by
  simp only [w530770, dist_self]
  ring

theorem w701218 {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hh : Measurable h)
    (w513270 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) : w025060 p f h ≤ w025060 p g h + √(w629832 p g f) * √(w025060 p h h) := by
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have hd : Measurable fun μ => nndist (g μ) (f μ) := hg.nndist hf
  have hdb : ∃ C : ℝ≥0, ∀ μ, nndist (g μ) (f μ) ≤ C := ⟨B + A, fun μ => by
    rw [← NNReal.coe_le_coe, coe_nndist, NNReal.dist_eq]
    push_cast
    have h1 := NNReal.coe_le_coe.2 (hA μ)
    have h2 := NNReal.coe_le_coe.2 (hB μ)
    have h3 := NNReal.coe_nonneg (f μ)
    have h4 := NNReal.coe_nonneg (g μ)
    rw [abs_le]; constructor <;> linarith⟩
  have key := w883580.Cone.w307353.v893965.w666912 (p := p) hd hdb hh w513270
  have w223204 : w025060 p (fun μ => nndist (g μ) (f μ)) (fun μ => nndist (g μ) (f μ)) = w629832 p g f := by
    unfold w025060 w629832
    congr 1
    funext μ
    rw [coe_nndist, NNReal.dist_eq, ← _root_.sq, sq_abs]
  rw [w223204] at key
  have w674330 := w883580.Cone.w307353.v893965.w944615 (p := p) hf ⟨A, hA⟩ hh w513270
  have w399631 := w883580.Cone.w307353.v893965.w944615 (p := p) hg ⟨B, hB⟩ hh w513270
  have w514551 := w883580.Cone.w307353.v893965.w944615 (p := p) hd hdb hh w513270
  have hsub : w025060 p f h - w025060 p g h ≤ w025060 p (fun μ => nndist (g μ) (f μ)) h := by
    unfold w025060
    rw [← integral_sub w674330 w399631]
    refine integral_mono (w674330.sub w399631) w514551 fun μ => ?_
    show (f μ : ℝ) * h μ - g μ * h μ ≤ (nndist (g μ) (f μ) : ℝ) * h μ
    have h1 : (f μ : ℝ) - g μ ≤ (nndist (g μ) (f μ) : ℝ) := by
      rw [coe_nndist, NNReal.dist_eq, abs_sub_comm]; exact le_abs_self _
    have h2 := mul_le_mul_of_nonneg_right h1 (NNReal.coe_nonneg (h μ))
    have h3 : ((f μ : ℝ) - g μ) * h μ = (f μ : ℝ) * h μ - g μ * h μ := by ring
    linarith
  linarith

theorem w229347 {r : ℕ} (n : ℕ) {a b : w228079 r} (ha : w192414 n a) (hb : w192414 n b) {h : ℝ → ℝ≥0}
    (hh : Measurable h) (w513270 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) (wt : Fin (r + 1) → ℝ) {W : ℝ}
    (hW : ∀ i, |wt i| ≤ W) :
    ∑ i, wt i * ∑ j ∈ Finset.range n, w025060 p (w883580.v036057 p (a i j)) h ≤
      ∑ i, wt i * ∑ j ∈ Finset.range n, w025060 p (w883580.v036057 p (b i j)) h +
        (r + 1) * n * W * √(w025060 p h h) * √(∑ i, w883580.Cone.w521941 p n (b i) (a i)) := by
  have w743437 : MeasurableSet (w357961.w560388.v383305 p) := by unfold w357961.w560388.v383305; exact measurableSet_Ioo
  have w672386 : ∀ c : w228079 r, w192414 n c → ∀ i j, Measurable (w883580.v036057 p (c i j)) := fun c hc i j =>
    ((hc i).1 j).indicator w743437
  have hcb : ∀ c : w228079 r, w192414 n c → ∀ i j, ∃ B : ℝ≥0, ∀ μ, w883580.v036057 p (c i j) μ ≤ B := fun c hc i j => by
    obtain ⟨B, hB⟩ := (hc i).2.1
    refine ⟨B, fun μ => ?_⟩
    classical
    unfold w883580.v036057
    rw [Set.indicator_apply]
    split_ifs
    exacts [hB j μ, by positivity]
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, w883580.Cone.w521941 p n (b i) (a i) := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨C, hC⟩ : ∃ C, C = √(w025060 p h h) := ⟨_, rfl⟩
  rw [← hC]
  have w819175 : 0 ≤ C := hC ▸ Real.sqrt_nonneg _
  have w337274 : ∀ i j, 0 ≤ w629832 p (w883580.v036057 p (b i j)) (w883580.v036057 p (a i j)) := fun i j =>
    integral_nonneg fun μ => sq_nonneg _
  have hle : ∀ i, ∀ j ∈ Finset.range n, w629832 p (w883580.v036057 p (b i j)) (w883580.v036057 p (a i j)) ≤ X := by
    intro i j hj
    rw [hX]
    calc w629832 p (w883580.v036057 p (b i j)) (w883580.v036057 p (a i j)) ≤ w883580.Cone.w521941 p n (b i) (a i) :=
          Finset.single_le_sum (f := fun j => w629832 p (w883580.v036057 p (b i j)) (w883580.v036057 p (a i j)))
            (fun j _ => w337274 i j) hj
      _ ≤ ∑ i, w883580.Cone.w521941 p n (b i) (a i) :=
          Finset.single_le_sum (f := fun i => w883580.Cone.w521941 p n (b i) (a i))
            (fun i _ => Finset.sum_nonneg fun j _ => w337274 i j) (Finset.mem_univ i)
  have hΔ : ∀ i, ∀ j ∈ Finset.range n,
      |w025060 p (w883580.v036057 p (a i j)) h - w025060 p (w883580.v036057 p (b i j)) h| ≤ C * √X := by
    intro i j hj
    have h1 := w701218 (p := p) (w672386 a ha i j) (hcb a ha i j) (w672386 b hb i j) (hcb b hb i j) hh w513270
    have h2 := w701218 (p := p) (w672386 b hb i j) (hcb b hb i j) (w672386 a ha i j) (hcb a ha i j) hh w513270
    have hs : w629832 p (w883580.v036057 p (a i j)) (w883580.v036057 p (b i j)) = w629832 p (w883580.v036057 p (b i j)) (w883580.v036057 p (a i j)) := by
      unfold w629832; congr 1; funext μ; ring
    rw [hs, ← hC] at h2
    rw [← hC] at h1
    have h3 : √(w629832 p (w883580.v036057 p (b i j)) (w883580.v036057 p (a i j))) ≤ √X := Real.sqrt_le_sqrt (hle i j hj)
    have h4 := mul_le_mul_of_nonneg_right h3 w819175
    rw [abs_le]; constructor <;> linarith
  have w908846 : ∀ i, wt i * ∑ j ∈ Finset.range n, w025060 p (w883580.v036057 p (a i j)) h -
      wt i * ∑ j ∈ Finset.range n, w025060 p (w883580.v036057 p (b i j)) h ≤ W * (n * (C * √X)) := by
    intro i
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul (hW i) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hW i))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (hΔ i)).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => w908846 i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

theorem w849652 (w512847 : w369767 Z) {a b : w228079 r} (ha : w192414 n a) (hb : w192414 n b) (v : v617641) :
    dist (w497057 S n a Z v) (w497057 S n b Z v) ^ 2 = ∑ i, w883580.Cone.w521941 p n (a i) (b i) := by
  have hE : w369767 fun o => Z o 0 := ((w834876 (E := fun i o => Z o i)).1 w512847).1 0
  rw [w839230, w157749 S ha ha w512847 v, w157749 S hb hb w512847 v, w157749 S ha hb w512847 v]
  unfold w183652
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← w883580.Cone.w589569 S (ha i) (hb i) hE, w839230, w883580.Cone.w789026 S (ha i) (ha i) hE,
    w883580.Cone.w789026 S (hb i) (hb i) hE, w883580.Cone.w789026 S (ha i) (hb i) hE]

theorem w289589 (p n r : ℕ) [Fact p.Prime] : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : w228079 r, w192414 n a → w192414 n b →
    w790473 p n a ≤ w790473 p n b + K * √(∑ i, w883580.Cone.w521941 p n (b i) (a i)) := by
  refine ⟨(r + 1) * n * 1 * √(w025060 p (fun _ => 1) (fun _ => 1)), by positivity, fun a b ha hb => ?_⟩
  have hm : ∀ c : w228079 r, w790473 p n c =
      ∑ i, (1 : ℝ) * ∑ j ∈ Finset.range n, w025060 p (w883580.v036057 p (c i j)) (fun _ => 1) := by
    intro c
    unfold w790473 w883580.Cone.v296260
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold w254600 w025060
    simp
  rw [hm a, hm b]
  exact w229347 n ha hb measurable_const ⟨1, fun _ => le_rfl⟩ (fun _ => 1) fun _ => by simp

theorem w853422 (p n r : ℕ) [Fact p.Prime] : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : w228079 r, w192414 n a → w192414 n b →
    w852782 p n a ≤ w852782 p n b + K * √(∑ i, w883580.Cone.w521941 p n (b i) (a i)) := by
  have w743437 : MeasurableSet (w357961.w560388.v383305 p) := by unfold w357961.w560388.v383305; exact measurableSet_Ioo
  have hh : Measurable (w883580.v036057 p fun μ : ℝ => μ.toNNReal) := measurable_real_toNNReal.indicator w743437
  have w513270 : ∃ B : ℝ≥0, ∀ μ, w883580.v036057 p (fun μ : ℝ => μ.toNNReal) μ ≤ B := ⟨(p : ℝ≥0), fun μ => by
    classical
    unfold w883580.v036057
    rw [Set.indicator_apply]
    split_ifs with hμ
    · rw [Real.toNNReal_le_iff_le_coe]
      have h2 : μ < p := by simp only [w357961.w560388.v383305, Set.mem_Ioo] at hμ; exact hμ.2
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      push_cast
      linarith
    · exact by positivity⟩
  refine ⟨(r + 1) * n * r * √(w025060 p (w883580.v036057 p fun μ : ℝ => μ.toNNReal) (w883580.v036057 p fun μ : ℝ => μ.toNNReal)),
    by positivity, fun a b ha hb => ?_⟩
  have hd : ∀ c : w228079 r, w852782 p n c = ∑ i, (2 * w687699 r i) *
      ∑ j ∈ Finset.range n, w025060 p (w883580.v036057 p (c i j)) (w883580.v036057 p fun μ : ℝ => μ.toNNReal) := by
    intro c
    unfold w852782
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd a, hd b]
  refine w229347 n ha hb hh w513270 _ fun i => ?_
  unfold w687699
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have w802658 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

end w920300.w047857.w925054
