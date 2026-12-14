module
public import P.M46995
public import P.M00577

public import P.M46995
public import P.M00577
public import P.M81233
public import P.M05742
public import P.M31794
public import P.M33499
public import P.M18887
public import P.M90316
public import P.M08575
public import P.M62551
public import P.M36193
public import P.M70192
public import P.M90292
public import P.M50030
public import P.M19375
public import P.M29024
public import P.M58306
public import P.M75316

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w458888
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w047857 w920300.w047857.w082010

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}


theorem w086398 {a : w228079 r} (ha : w192414 1 a) (ι : ℕ ↪ ℕ) (w : v617641) :
    (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).w662836 (w497057 S 1 a (w931268 ι r) w) := by
  have hfix := w119199 S ha (w204877.w885789 (p := p) (ι := ι) (r := r)) w
  have w578199 : DependsOn (w931268 (p := p) ι r) ((w490805 (p ^ (0 + 1)) ι (r + 1) : Finset v642603) : Set v642603) := by
    intro x y h
    funext l
    exact w108994 (m := 0) (l := (l : ℕ)) (I := w490805 (p ^ (0 + 1)) ι (r + 1))
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)) h
  exact w352282.w078698.2 (hfix.w658189 w578199)

theorem w154686 {a b : w228079 r} (ha : w192414 1 a) (hb : w192414 1 b) (ι : ℕ ↪ ℕ) (w : v617641) {y : W.M.F}
    (hy : (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).w932892 W y) :
    w497057 S 1 (a + b) (w931268 ι r) w ⊞₂ y = w497057 S 1 a (w931268 ι r) w ⊞₂ (w497057 S 1 b (w931268 ι r) w ⊞₂ y) := by
  have w512847 : w369767 (w931268 (p := p) ι r) := w204877.w885789 (p := p) (ι := ι) (r := r)
  have w387345 : ∀ (c : ℝ≥0) (t : w228079 r), w192414 1 t → w192414 1 (c • t) := by
    intro c t ht i
    obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ht i
    refine ⟨fun m => (h1 m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 m μ) zero_le
    · simp only [Pi.smul_apply, h4 m hm, _root_.smul_zero]
  let K : Set W.M.F := {z | ∃ c : w228079 r, w192414 1 c ∧ z = w497057 S 1 c (w931268 ι r) w}
  have hK : w848504 K := by
    refine ⟨⟨0 • a, w387345 0 a ha, ?_⟩, ?_, ?_⟩
    · rw [w802653 S ha 0 w512847 w, w903466.v720974]
    · rintro c z ⟨t, ht, rfl⟩
      exact ⟨c • t, w387345 c t ht, (w802653 S ht c w512847 w).symm⟩
    · rintro z ⟨t, ht, rfl⟩ z' ⟨t', ht', rfl⟩
      have w654578 : w192414 1 (t + t') := by
        intro i
        obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ht i
        obtain ⟨w860464, ⟨B', hB'⟩, w977972, w110434⟩ := ht' i
        refine ⟨fun m => (h1 m).add (w860464 m), ⟨B + B', fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
        · simp only [Pi.add_apply]
          exact add_le_add (hB m μ) (hB' m μ)
        · simp only [Pi.add_apply]
          exact add_le_add (h3 m μ) (w977972 m μ)
        · simp only [Pi.add_apply, h4 m hm, w110434 m hm, add_zero]
      exact ⟨t + t', w654578, (w758648 S ht ht' w512847 w).symm⟩
  have hN : ∀ x ∈ K, w521195 x ∧ (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).w662836 x := by
    rintro x ⟨t, ht, rfl⟩
    exact ⟨w328026 S ht w512847 w, w086398 S ht ι w⟩
  have h0 : (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).w932892 W (0 : W.M.F) := (w036615.w980889 _).1.zero
  have h := (w280000 hK hN ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h0 hy).2.2
  rw [w360789, w305512] at h
  rw [w758648 S ha hb w512847 w, h]

theorem w633993 (f f' g g' : ℝ → ℝ≥0) :
    w029659 r (w883580.Cone.w398937 1 (f + f')) (w883580.Cone.w398937 1 (g + g')) =
      w029659 r (w883580.Cone.w398937 1 f) (w883580.Cone.w398937 1 g) + w029659 r (w883580.Cone.w398937 1 f') (w883580.Cone.w398937 1 g') := by
  funext i j μ
  simp only [w029659, w883580.Cone.w398937, Pi.add_apply]
  split_ifs <;> simp [smul_add, Pi.add_apply] <;> ring

theorem w393157 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : w192414 1 (w029659 r (w883580.Cone.w398937 1 f) (w883580.Cone.w398937 1 g)) := by
  obtain ⟨w439279, hBf⟩ := hfb
  obtain ⟨w269095, hBg⟩ := hgb
  intro i
  refine ⟨fun m => ?_, ⟨(r : ℝ≥0) * w439279 + w269095, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [w029659, w883580.Cone.w398937]
    split_ifs
    · exact (hf.const_smul _).add hg
    · exact ((measurable_const).const_smul _).add measurable_const
  · simp only [w029659, w883580.Cone.w398937]
    split_ifs
    · rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      refine add_le_add (mul_le_mul (by exact_mod_cast Nat.sub_le r i) (hBf μ) zero_le zero_le) (hBg μ)
    · simp
  · have hm' : ¬ m + 1 < 1 := by omega
    simp [w029659, w883580.Cone.w398937, hm']
  · have hm' : ¬ m < 1 := by omega
    simp [w029659, w883580.Cone.w398937, hm']

omit [Fact p.Prime] in
theorem w557334 (ω c : ℕ → ℝ → ℝ≥0) : w518834 p (w029659 r ω c) := by
  intro i j μ _
  simp only [w029659, Pi.add_apply, Pi.smul_apply]
  refine add_le_add (nsmul_le_nsmul_left zero_le ?_) le_rfl
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

omit [Fact p.Prime] in
theorem w386553 {κ : Type} (U : κ → Set ℝ) (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ v383305 p) (a : κ → ℝ≥0)
    (T : Finset κ) : Measurable (∑ k ∈ T, a k • w868153 (U k)) ∧ ∃ B : ℝ≥0, ∀ μ, (∑ k ∈ T, a k • w868153 (U k)) μ ≤ B := by
  have hg : ∀ k, Measurable (w868153 (U k)) := fun k =>
    measurable_real_toNNReal.indicator (hU k).1.measurableSet
  have hb : ∀ k μ, w868153 (U k) μ ≤ (p : ℝ≥0) := by
    intro k μ
    by_cases hμ : μ ∈ U k
    · simp only [w868153, Set.indicator_of_mem hμ]
      have h := ((hU k).2 hμ).2
      exact Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast h.le)
    · simp [w868153, Set.indicator_of_notMem hμ]
  have hm := Finset.measurable_sum T (fun k _ => (hg k).const_smul (a k))
  have e : (∑ k ∈ T, a k • w868153 (U k)) = fun μ => ∑ k ∈ T, (a k • w868153 (U k)) μ := by
    funext μ
    exact Finset.sum_apply μ T _
  refine ⟨e ▸ hm, ⟨∑ k ∈ T, a k * p, fun μ => ?_⟩⟩
  rw [Finset.sum_apply]
  exact Finset.sum_le_sum fun k _ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hb k μ) zero_le

theorem w423901 {κ : Type} (U : κ → Set ℝ) (hdisj : Pairwise (Function.onFun Disjoint U)) (a : κ → ℝ≥0)
    {T : Finset κ} {k : κ} (hk : k ∉ T) : ∀ μ ∈ U k, (∑ j ∈ T, a j • w868153 (U j)) μ = 0 := by
  intro μ hμ
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  have w257032 : μ ∉ U j := fun h' => Set.disjoint_left.1 (hdisj hjk) h' hμ
  simp [w868153, Set.indicator_of_notMem w257032]

def w778896 (r : ℕ) (U : Set ℝ) : w228079 r := fun _ => w883580.Cone.w398937 1 (w868153 U)

omit [W.IsDense] in
theorem w552672 (hW : w883580.w356041) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ v383305 p) :
    w192414 1 (w778896 r U) := fun _ =>
  w883580.Cone.w954366.w145082 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl

theorem w213029 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ v383305 p)
    (w112801 : v364617 p (w868153 U) lam) (ι : ℕ ↪ ℕ) :
    w883580.Cone.v896483 S 1 (w778896 r U) (w931268 ι r) = S.w975828 (w868153 U) ι (low p 0 (r + 1)) := by
  rw [w357961.w560388.w816222.w707779, S.w561859 w112801.pf (fun _ => le_rfl)]
  simp only [w883580.Cone.v896483, w911996.w595411]
  refine w660159 fun α _ => ?_
  have hc : w883580.v036057 p (w868153 U) = w868153 U := by simpa using w883580.Cone.w954366.w994027 (p := p) hUI 1
  have hf : (fun ω => w931268 ι r ω α) = w357546 ι (w080701.v099498 (1 : w234091 p 0) (α : ℕ)) := by
    funext ω
    simp only [w931268, w151609.w981806]
  rw [hf]
  simp [w883580.w255659, w883580.Cone.w398937, hc, w778896]

omit [W.IsDense] [Fact p.Prime] in
theorem w041058 (U : Set ℝ) (δ σ : ℝ≥0) :
    w073573 r U δ σ = δ • v993865 r 1 (w868153 U) + (σ - δ * (r : ℝ≥0) / 2) • w778896 r U := by
  funext i j μ
  by_cases hj : j < 1
  · simp only [w073573, v993865, w778896, w883580.Cone.w398937, hj, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    ring
  · simp [w073573, v993865, w778896, w883580.Cone.w398937, hj]

theorem w061184 (hW : w883580.w356041) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ v383305 p)
    (w112801 : v364617 p (w868153 U) lam) (ι : ℕ ↪ ℕ) (δ σ : ℝ≥0) (w : v617641) :
    w497057 S 1 (w073573 r U δ σ) (w931268 ι r) w =
      δ • w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) w ⊞₂ (σ - δ * (r : ℝ≥0) / 2) • S.w975828 (w868153 U) ι (low p 0 (r + 1)) := by
  have hU := w204877.w100935 (r := r) hW hUo hUI
  have hK := w552672 (r := r) hW hUo hUI
  have w512847 : w369767 (w931268 (p := p) ι r) := w204877.w885789
  have w919999 : w192414 1 (δ • v993865 r 1 (w868153 U)) := fun i => w883580.w264836.w703127 _ (hU i)
  have w982931 : w192414 1 ((σ - δ * (r : ℝ≥0) / 2) • w778896 r U) := fun i => w883580.w264836.w703127 _ (hK i)
  rw [w041058, w758648 S w919999 w982931 w512847, w802653 S hU _ w512847, w802653 S hK _ w512847,
    w974247 S hK (fun _ => rfl) w512847, w213029 S hUI w112801]

theorem w674230 (hW : w883580.w356041) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (δ σ : ℝ≥0) :
    w192414 1 (w073573 r U δ σ) := by
  rw [w041058]
  intro i
  have hU := w204877.w100935 (r := r) hW hUo hUI i
  have hK := w552672 (r := r) hW hUo hUI i
  simp only [Pi.add_apply, Pi.smul_apply]
  exact w883580.w264836.w312690 (w883580.w264836.w703127 _ hU) (w883580.w264836.w703127 _ hK)

omit [Fact p.Prime] in
theorem w791429 {U : Set ℝ} (hUI : U ⊆ v383305 p) (μ : ℝ) : (w868153 U μ : ℝ) ≤ p := by
  unfold w868153
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    have h2 := (hUI h).2
    simp only [Real.coe_toNNReal']
    exact max_le h2.le (Nat.cast_nonneg p)
  · rw [Set.indicator_of_notMem h]
    simp

omit [Fact p.Prime] in
theorem w391215 {U : Set ℝ} (hUI : U ⊆ v383305 p) {μ : ℝ} (h : μ ∉ v383305 p) : w868153 U μ = 0 := by
  unfold w868153
  exact Set.indicator_of_notMem (fun hm => h (hUI hm)) _

omit [Fact p.Prime] in
theorem w096403 {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ v383305 p) :
    Integrable (fun μ => (w868153 U μ : ℝ) ^ 2) (w099946 p) := by
  have : IsFiniteMeasure (w099946 p) := w560388.w478601.w059650
  have hm : Measurable (fun μ => (w868153 U μ : ℝ) ^ 2) := by
    unfold w868153
    exact ((measurable_real_toNNReal.indicator hUo.measurableSet).coe_nnreal_real).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((p : ℝ) ^ 2) (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (w791429 hUI μ) 2

theorem w090736 {δ σ : ℝ≥0} (h : δ * (r : ℝ≥0) / 2 ≤ σ) (i : Fin (r + 1)) :
    ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2) : ℝ≥0) : ℝ) = (δ : ℝ) * w047857.w687699 r i + σ := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub h, NNReal.coe_natCast, Nat.cast_sub hi]
  simp only [w047857.w687699, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  ring

theorem w026504 {U : Set ℝ} (hUI : U ⊆ v383305 p) {δ σ : ℝ≥0} (h : δ * (r : ℝ≥0) / 2 ≤ σ) :
    w183652 p 1 (w073573 r U δ σ) (w073573 r U δ σ) =
      ∑ i : Fin (r + 1), ((δ : ℝ) * w047857.w687699 r i + σ) ^ 2 * ∫ μ in v383305 p, (w868153 U μ : ℝ) ^ 2 ∂w099946 p := by
  unfold w183652
  refine Finset.sum_congr rfl fun i _ => ?_
  have w469651 : w883580.v036057 p (w073573 r U δ σ i 0) =
      (δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • w868153 U := by
    funext μ
    unfold w883580.v036057 w073573 w883580.Cone.w398937
    simp only [zero_lt_one, ite_true]
    by_cases hμ : μ ∈ v383305 p
    · rw [Set.indicator_of_mem hμ]
    · rw [Set.indicator_of_notMem hμ]
      simp [w391215 hUI hμ]
  simp only [w883580.Cone.v376252, Finset.sum_range_one]
  rw [w469651]
  unfold w025060
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun μ hμ => by simp [w391215 hUI hμ]),
    ← w090736 h i, ← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem w053148 (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → ℝ≥0) :
    w322081 N a * (r : ℝ≥0) / 2 ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := by
  have h1 := w442408 N a
  calc w322081 N a * (r : ℝ≥0) / 2 ≤ (∑ v ∈ N, a v) * (r : ℝ≥0) / 2 := by gcongr
    _ = ∑ v ∈ N, (r : ℝ≥0) * a v / 2 := by rw [Finset.sum_mul, Finset.sum_div]; simp only [mul_comm]
    _ ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := Finset.sum_le_sum fun v _ => le_add_self


theorem w859642 (N : Finset (OnePoint (ZMod p))) : w322081 N (fun _ => (0 : ℝ≥0)) = 0 :=
  le_antisymm ((w442408 N _).trans (by simp)) zero_le

theorem w838589 {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → κ → ℝ≥0)
    {μ : ℝ} (hμ : μ ∈ v383305 p) :
    ∑ i : Fin (r + 1), ((w883580.Cone.w975879 N (fun v => w883580.Cone.w398937 1 (∑ k, a v k • w868153 (U k))) 0 μ : ℝ) *
        w047857.w687699 r i + ∑ v ∈ N, (((w883580.Cone.w398937 1 (∑ k, b v k • w868153 (U k))) 0 μ : ℝ) +
          r * ((w883580.Cone.w398937 1 (∑ k, a v k • w868153 (U k))) 0 μ : ℝ) / 2)) ^ 2 =
      ∑ k, ∑ i : Fin (r + 1), ((w322081 N (fun v => a v k) : ℝ) * w047857.w687699 r i +
        ((∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2) : ℝ≥0) : ℝ)) ^ 2 * (w868153 (U k) μ : ℝ) ^ 2 := by
  classical
  have hm : μ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact lt_trans zero_lt_one hμ.1
  simp only [w883580.Cone.w975879, w883580.Cone.w398937, zero_lt_one, ite_true, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases h : ∃ k, μ ∈ U k
  · obtain ⟨w450000, w532320⟩ := h
    have hg : ∀ k, w868153 (U k) μ = if k = w450000 then μ.toNNReal else 0 := by
      intro k
      split_ifs with hk
      · subst hk
        unfold w868153
        rw [Set.indicator_of_mem w532320]
      · unfold w868153
        exact Set.indicator_of_notMem (fun hk' => Set.disjoint_left.mp (hdisj hk) hk' w532320) _
    simp only [hg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hf : (fun v => a v w450000 * μ.toNNReal / μ.toNNReal) = fun v => a v w450000 := by
      funext v
      exact mul_div_cancel_right₀ _ hm
    rw [hf, Finset.sum_eq_single w450000 (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ w450000) h)]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    have hs : ∑ v ∈ N, ((b v w450000 : ℝ) * μ.toNNReal + r * ((a v w450000 : ℝ) * μ.toNNReal) / 2) =
        (μ.toNNReal : ℝ) * ∑ v ∈ N, ((b v w450000 : ℝ) + r * (a v w450000 : ℝ) / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hs]
    ring
  · simp only [not_exists] at h
    have hg : ∀ k, w868153 (U k) μ = 0 := fun k => by
      unfold w868153
      exact Set.indicator_of_notMem (h k) _
    simp only [hg, mul_zero, Finset.sum_const_zero, zero_div, w859642, NNReal.coe_zero, add_zero,
      zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]

theorem w079795 {κ : Type} [Fintype κ] (U : κ → Set ℝ) (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ v383305 p)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → κ → ℝ≥0) :
    ∑ k, w183652 p 1 (w073573 r (U k) (w322081 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2)))
        (w073573 r (U k) (w322081 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2))) ≤
      bound p r N (fun v => w883580.Cone.w398937 1 (∑ k, a v k • w868153 (U k)))
        (fun v => w883580.Cone.w398937 1 (∑ k, b v k • w868153 (U k))) 0 := by
  classical
  have w743437 : MeasurableSet (v383305 p) := w883580.Cone.w196528
  have hint : ∀ k (c : ℝ), Integrable (fun μ => c * (w868153 (U k) μ : ℝ) ^ 2) ((w099946 p).restrict (v383305 p)) :=
    fun k c => ((w096403 (hU k).1 (hU k).2).integrableOn).const_mul c
  apply le_of_eq
  unfold bound
  rw [setIntegral_congr_fun w743437 (fun μ hμ => w838589 U hdisj N a b hμ),
    integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ => hint k _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w026504 (hU k).2 (w053148 N _ _), integral_finsetSum _ (fun i _ => hint k _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]

end w920300.w458888
