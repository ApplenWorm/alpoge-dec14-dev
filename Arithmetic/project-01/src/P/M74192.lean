import P.M61363
import P.M33183

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194

open w439130.w772194.w438592.w025780.w306805

variable {N n : ℕ}

private def w384706 (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (y : v506607 N) (V : Fin n → v506607 N) :
    ℝ × ℝ × ℝ × ℝ :=
  (∑ j, C.v489398 δ φ y (V j), ∑ j, w189011 y (V j),
    v376252 (Fin.cons y V : Fin (n + 1) → v506607 N) / w142498 y ^ (n + 1), φ y)

private lemma w326172 (hG : w915377) (hC : w889430) {C : Cone N n} {y : v506607 N}
    {V : Fin n → v506607 N} {c : ℂ} (hc : c ≠ 0) (h : C.w012146 y (Fin.cons y V)) :
    C.w012146 (c • y) (Fin.cons (c • y) (c • V)) := by
  obtain ⟨hy, htan, hli⟩ := h
  have w890153 := ((hC N n C).2.2 y hy).1 c hc
  rw [v160709]
  refine ⟨w890153.1, fun a => ?_, ?_⟩
  · intro j
    have := w890153.2 _ (htan a) j
    simp only [Pi.smul_apply, dotProduct_smul, this, smul_zero]
  · have hg := ((hG N (n + 1)).1 (Fin.cons y V)).2.1
    have hg' := ((hG N (n + 1)).1 (c • (Fin.cons y V : Fin (n + 1) → v506607 N))).2.1
    rw [← hg', w025137 hG]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hc) _) (hg.mpr hli)

private lemma w555500 (hG : w915377) (hF : w527779) {C : w109341 N n} {δ : ℝ}
    {φ : v506607 N → ℝ} (hφ : v935088 φ) {y : v506607 N} (hy : y ∈ C.w715738) (V : Fin n → v506607 N)
    {c : ℂ} (hc : c ≠ 0) : w384706 C δ φ (c • y) (c • V) = w384706 C δ φ y V := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have w365541 := ((hb y hy).2 · |>.2.2 c 0 hc)
  have w687821 := fun W : v506607 N => ((hG N 0).2 y hy.1).2 W |>.2.2.2 c 0 hc
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hny := w584023 hy.1
  simp only [w384706, Prod.mk.injEq]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_, ?_, hφ.2 c y hc⟩
  · simpa using w365541 (V j)
  · simpa using w687821 (V j)
  · rw [v160709, w025137 hG, w124187]
    field_simp
    ring

private lemma w295024 (hF : w527779) {C : w109341 N n} {δ : ℝ}
    {φ : v506607 N → ℝ} (hφ : v935088 φ) {p : v506607 N × (Fin n → v506607 N)} (hp : p.1 ∈ C.w715738) :
    ContinuousWithinAt (fun q : v506607 N × (Fin n → v506607 N) => w384706 C δ φ q.1 q.2)
      {q | q.1 ∈ C.w715738} p := by
  obtain ⟨⟨H, w069535, hH⟩, -, -, -⟩ := hF N n C δ φ hφ
  have hy : p.1 ≠ 0 := hp.1
  simp only [w384706]
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
  · have w660186 : ContinuousWithinAt (fun q : v506607 N × (Fin n → v506607 N) => (H q.1, q.2))
        {q | q.1 ∈ C.w715738} p :=
      ((w069535 p.1 hp).comp continuousWithinAt_fst fun q hq => hq).prodMk continuousWithinAt_snd
    have hout : Continuous fun m : (Fin N → Fin N → ℂ) × (Fin n → v506607 N) =>
        ∑ j, w098123 (Matrix.of m.1) (m.2 j) :=
      continuous_finsetSum _ fun j _ =>
        w465583.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
    refine (hout.continuousAt.comp_continuousWithinAt w660186).congr (fun q hq => ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => (hH q.1 hq).2 (q.2 j)
    · exact Finset.sum_congr rfl fun j _ => (hH p.1 hp).2 (p.2 j)
  · refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have w286148 : ContinuousAt (fun q : v506607 N × (Fin n → v506607 N) => (q.1, q.2 j)) p :=
      (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)).continuousAt
    have hj : ContinuousAt ((fun q : v506607 N × v506607 N => w189011 q.1 q.2) ∘
        fun q : v506607 N × (Fin n → v506607 N) => (q.1, q.2 j)) p :=
      ContinuousAt.comp (w891607 (V := p.2 j) hy) w286148
    exact hj
  · refine ContinuousAt.continuousWithinAt ?_
    have hcons : Continuous fun q : v506607 N × (Fin n → v506607 N) =>
        (Fin.cons q.1 q.2 : Fin (n + 1) → v506607 N) :=
      Continuous.finCons continuous_fst continuous_snd
    exact ((w135473.comp hcons).continuousAt).div
      ((w086785.comp continuous_fst).pow (n + 1)).continuousAt
      (pow_ne_zero _ (w584023 hy).ne')
  · refine ContinuousAt.continuousWithinAt ?_
    have hφc : ContinuousAt φ p.1 :=
      hφ.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy)
    exact hφc.comp continuous_fst.continuousAt

private lemma w508314 (hG : w915377) (hC : w889430) (hF : w527779)
    {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ} (hφ : v935088 φ) {y₀ : v506607 N}
    {V₀ : Fin n → v506607 N} (h₀ : C.w012146 y₀ (Fin.cons y₀ V₀)) {O : Set (ℝ × ℝ × ℝ × ℝ)}
    (hO : O ∈ 𝓝 (w384706 C δ φ y₀ V₀)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ C.w715738 → ∃ V, C.w012146 y (Fin.cons y V) ∧ w384706 C δ φ y V ∈ O := by
  have hy₀ : y₀ ∈ C.w715738 := h₀.1
  obtain ⟨-, -, w099918⟩ := hC N n C.toCone
  obtain ⟨-, -, -, w003287, hcover⟩ := w099918 y₀ hy₀
  obtain ⟨χ, hχ, w560890, hfr⟩ := w003287 V₀ h₀
  obtain ⟨w549795, w735227⟩ := Fin.cons_injective2 w560890
  set g : v506607 n → v506607 N × (Fin n → v506607 N) := fun t => (χ t, fun j => fderiv ℂ χ t (w984732 j)) with hg
  have hg0 : g 0 = (y₀, V₀) := by
    simp only [hg, w549795, Prod.mk.injEq, true_and]
    exact w735227
  have hgt : Tendsto g (𝓝 0) (𝓝 (g 0)) := by
    refine hχ.continuousAt.prodMk (tendsto_pi_nhds.2 fun j => ?_)
    exact (hχ.fderiv.continuousAt.clm_apply continuousAt_const).tendsto
  have w731111 : Tendsto g (𝓝 0) (𝓝[{q | q.1 ∈ C.w715738}] (y₀, V₀)) := by
    rw [← hg0]
    exact tendsto_nhdsWithin_iff.2 ⟨hgt, hfr.mono fun t ht => ht.1⟩
  have hmem : ∀ᶠ t in 𝓝 (0 : v506607 n), w384706 C δ φ (g t).1 (g t).2 ∈ O :=
    ((w295024 hF hφ (p := (y₀, V₀)) hy₀).tendsto.comp w731111) hO
  have hW : {t | C.w012146 (χ t) (w926074 χ t) ∧ w384706 C δ φ (g t).1 (g t).2 ∈ O} ∈ 𝓝 0 :=
    hfr.and hmem
  have hz := eventually_nhdsWithin_iff.1 (hcover χ 0 hχ w549795 hfr _ hW)
  refine hz.mono fun z hz hzC => ?_
  obtain ⟨t, ⟨htF, w686547⟩, c, rfl⟩ := hz hzC
  have hc : c ≠ 0 := by
    rintro rfl
    exact hzC.1 (zero_smul ℂ (χ t))
  refine ⟨c • fun j => fderiv ℂ χ t (w984732 j), w326172 hG hC hc htF, ?_⟩
  rw [w555500 hG hF hφ htF.1 _ hc]
  exact w686547

private lemma w370424 (hF : w527779) {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ}
    (hφ : v935088 φ) {y : v506607 N} (hy : y ∈ C.w715738) (c : ℂ) (V : v506607 N) :
    C.v489398 δ φ y (c • V) = ‖c‖ ^ 2 * C.v489398 δ φ y V := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  rw [(hH y hy).2, (hH y hy).2]
  simp only [w098123, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']
  have : ((‖c‖ : ℂ) ^ 2) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma w471974 (hF : w527779) {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ}
    (hφ : v935088 φ) {y : v506607 N} (hy : y ∈ C.w715738) (a : ℂ) : C.v489398 δ φ y (a • y) = 0 := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have h := ((hb y hy).2 0).2.2 1 a one_ne_zero
  simp only [one_smul, smul_zero, zero_add] at h
  rw [h]
  have := w370424 hF (δ := δ) hφ hy 0 0
  simpa using this

private lemma w904316 (hG : w915377) (hC : w889430) (hF : w527779)
    {C : w109341 N n} {δ : ℝ} (hn : 0 < n) {y : v506607 N} (hy : y ∈ C.w715738) :
    ∃ V, C.w012146 y (Fin.cons y V) ∧ ∑ j, C.v489398 δ (fun _ => 0) y (V j) < n := by
  have hφ : v935088 (fun _ : v506607 N => (0 : ℝ)) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨V₀, w846249⟩ := ((hC N n C.toCone).2.2 y hy).2.1
  set s := ∑ j, C.v489398 δ (fun _ => 0) y (V₀ j)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := Real.sqrt (n / (|s| + 1))
  have w342257 : t ^ 2 = n / (|s| + 1) := Real.sq_sqrt (by positivity)
  have w217079 : 0 < t := Real.sqrt_pos.mpr (by positivity)
  let d : Fin (n + 1) → ℂ := Fin.cons 1 fun _ => (t : ℂ)
  have w557112 : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [d, w217079.ne']
  obtain ⟨hli, -⟩ := w071434 hG w846249.2.2 _ w557112
  have w887369 : (fun a => ∑ b, Matrix.diagonal d a b • (Fin.cons y V₀ : Fin (n + 1) → v506607 N) b) =
      (Fin.cons y fun j => (t : ℂ) • V₀ j : Fin (n + 1) → v506607 N) := by
    funext a
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Fin.cases ?_ (fun i => ?_) a <;> simp [d]
  refine ⟨fun j => (t : ℂ) • V₀ j, ⟨hy, fun a => ?_, w887369 ▸ hli⟩, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) a
    · simpa using w846249.2.1 0
    · simpa using w065260 (w846249.2.1 i.succ) (t : ℂ)
  · have hsum : ∑ j, C.v489398 δ (fun _ => 0) y ((t : ℂ) • V₀ j) = t ^ 2 * s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [w370424 hF hφ hy]
      simp [Complex.norm_real, abs_of_pos w217079]
    rw [hsum, w342257]
    have h1 : n / (|s| + 1) * s ≤ n / (|s| + 1) * |s| :=
      mul_le_mul_of_nonneg_left (le_abs_self s) (by positivity)
    have h2 : n / (|s| + 1) * |s| < n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg s]
    linarith

private lemma w823520 (hG : w915377) (hC : w889430) (hF : w527779) {C : w109341 N n}
    {δ : ℝ} {φ : v506607 N → ℝ} (hφ : v935088 φ) {y : v506607 N} (hy : y ∈ C.w715738) {V : v506607 N}
    (hV : C.v864413 y V) (hneg : C.v489398 δ φ y V < 0) : C.w150587 δ φ y := by
  have w099918 := (hC N n C.toCone).2.2 y hy
  obtain ⟨V₀, w846249⟩ := w099918.2.1
  set B : Fin (n + 1) → v506607 N := Fin.cons y V₀ with w332491
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (w099918.2.2.1 B w846249 V hV)
  obtain ⟨j, hj⟩ : ∃ j : Fin n, a j.succ ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    have : V = a 0 • y := by
      rw [← ha, Fin.sum_univ_succ]
      simp [B, h]
    rw [this, w471974 hF hφ hy] at hneg
    exact lt_irrefl _ hneg
  set k : Fin (n + 1) := j.succ
  set f := C.v489398 δ φ y V
  set K := ∑ i ∈ Finset.univ \ {j}, C.v489398 δ φ y (V₀ i)
  set E := Real.exp (-φ y) * w142498 y ^ (n + 1)
  have hg : 0 < v376252 B := ((hG N (n + 1)).1 B).2.1.mpr w846249.2.2
  set P := ‖a k‖ ^ 2 * v376252 B
  have hP : 0 < P := mul_pos (by positivity) hg
  set A := (|K| + n + 1) / (-f)
  set Q := (|E| + 1) / P
  have hA : A * f = -(|K| + n + 1) := by
    simp only [A]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have w671926 : 0 ≤ A := div_nonneg (by positivity) (by linarith)
  have hQ : Q * P = |E| + 1 := by simp only [Q]; field_simp
  have w307765 : 0 ≤ Q := div_nonneg (by positivity) hP.le
  set s := A + Q
  have hs0 : 0 ≤ s := add_nonneg w671926 w307765
  have w827350 : K + s * f < n := by
    have : Q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos w307765 hneg.le
    have hK := le_abs_self K
    have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [add_mul]; linarith
  have hsP : E < s * P := by
    have : 0 ≤ A * P := mul_nonneg w671926 hP.le
    have hE := le_abs_self E
    rw [add_mul]; linarith
  set t : ℝ := Real.sqrt s
  have w342257 : t ^ 2 = s := Real.sq_sqrt hs0
  let W : Fin n → v506607 N := Function.update V₀ j ((t : ℂ) • V)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i b => if i = k then (t : ℂ) * a b else (1 : Matrix _ _ ℂ) i b
  have hM : M = 1 + Matrix.replicateCol Unit (Pi.single k (1 : ℂ)) * Matrix.replicateRow Unit ((t : ℂ) • a - Pi.single k (1 : ℂ)) := by
    ext i b
    simp only [M, Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Matrix.one_apply]
    split_ifs <;> subst_vars <;> first | ring1 | (exfalso; exact ‹¬ _ = _› rfl)
  have w557112 : M.det = (t : ℂ) * a k := by
    rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, Pi.single_apply]
  have w887369 : (fun i => ∑ b, M i b • B b) = (Fin.cons y W : Fin (n + 1) → v506607 N) := by
    funext i
    by_cases hi : i = k
    · subst hi
      have hk : (Fin.cons y W : Fin (n + 1) → v506607 N) k = (t : ℂ) • V := by simp [W, k]
      simp only [M, ite_true]
      rw [hk, ← ha, Finset.smul_sum]
      simp only [smul_smul]
    · simp only [M, hi, ite_false, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      cases i using Fin.cases with
      | zero => simp [B]
      | succ i' =>
        have : i' ≠ j := fun h => hi (by rw [h])
        simp [B, W, this]
  have w217079 : 0 < t := by
    apply Real.sqrt_pos.mpr
    have : 0 < Q := div_pos (by positivity) hP
    linarith
  have w090100 : M.det ≠ 0 := by rw [w557112]; exact mul_ne_zero (by exact_mod_cast w217079.ne') hj
  obtain ⟨hli, w156420⟩ := w071434 hG w846249.2.2 M w090100
  rw [w887369] at hli w156420
  refine ⟨W, ⟨hy, fun i => ?_, hli⟩, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i' => ?_) i
    · simpa [B] using w846249.2.1 0
    · by_cases h : i' = j
      · subst h; simpa [W] using w065260 hV (t : ℂ)
      · simpa [W, h, B] using w846249.2.1 i'.succ
  · have w500772 : (fun i => C.v489398 δ φ y (W i)) =
        Function.update (fun i => C.v489398 δ φ y (V₀ i)) j (C.v489398 δ φ y ((t : ℂ) • V)) := by
      funext i
      exact Function.apply_update (fun _ v => C.v489398 δ φ y v) V₀ j _ i
    have hsum : ∑ i, C.v489398 δ φ y (W i) = C.v489398 δ φ y ((t : ℂ) • V) + K := by
      rw [show ∑ i, C.v489398 δ φ y (W i) = ∑ i, (fun i => C.v489398 δ φ y (W i)) i from rfl, w500772,
        Finset.sum_update_of_mem (Finset.mem_univ j)]
    rw [hsum, w370424 hF hφ hy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos w217079, w342257]
    linarith
  · rw [w156420, w557112, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos w217079, w342257,
      mul_assoc]
    exact hsP


private lemma w578618 {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ} {y : v506607 N}
    (hy : y ∈ C.w715738) : C.w150587 δ φ y ↔ ∃ V, C.w012146 y (Fin.cons y V) ∧
      (w384706 C δ φ y V).1 < n ∧ Real.exp (-(w384706 C δ φ y V).2.2.2) < (w384706 C δ φ y V).2.2.1 := by
  have hpos : 0 < w142498 y ^ (n + 1) := pow_pos (w584023 hy.1) _
  simp only [w109341.w150587, w384706, lt_div_iff₀ hpos]

private lemma w528649 {a b p r m : ℝ} (ha : a < m) (hr : Real.exp (-p) < r) :
    ∃ η > 0, a + η * |b| < m ∧ Real.exp (η - p) < r := by
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), a + η * |b| < m := by
    have : Tendsto (fun η : ℝ => a + η * |b|) (𝓝 0) (𝓝 (a + 0 * |b|)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    exact this.eventually_lt_const (by simpa using ha)
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), Real.exp (η - p) < r := by
    have : Tendsto (fun η : ℝ => Real.exp (η - p)) (𝓝 0) (𝓝 (Real.exp (0 - p))) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto 0
    exact this.eventually_lt_const (by simpa using hr)
  obtain ⟨η, ⟨h1, h2⟩, hη⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨η, hη, h1, h2⟩

private def w754255 (m η : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x.1 + η * |x.2.1| < m ∧ Real.exp (η - x.2.2.2) < x.2.2.1}

private lemma w798428 (m η : ℝ) : IsOpen (w754255 m η) := by
  have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 + η * |x.2.1| < m} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | Real.exp (η - x.2.2.2) < x.2.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

private lemma w099392 (m : ℝ) : ∀ η η', 0 < η' → η' ≤ η → w754255 m η ⊆ w754255 m η' := by
  intro η η' _ hle x hx
  refine ⟨lt_of_le_of_lt ?_ hx.1, lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) hx.2⟩
  have := mul_le_mul_of_nonneg_right hle (abs_nonneg x.2.1)
  linarith

private lemma w583537 {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ} {y : v506607 N}
    (hy : y ∈ C.w715738) (h : C.w150587 δ φ y) :
    ∃ η > 0, ∃ V, C.w012146 y (Fin.cons y V) ∧ w384706 C δ φ y V ∈ w754255 n η := by
  obtain ⟨V, hV, h1, h2⟩ := (w578618 hy).1 h
  obtain ⟨η, hη, h3, h4⟩ := w528649 (b := (w384706 C δ φ y V).2.1) h1 h2
  exact ⟨η, hη, V, hV, h3, h4⟩

private lemma w704196 (hG : w915377) (hC : w889430) (hF : w527779)
    {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ} (hφ : v935088 φ) {S : Set (v506607 N)}
    (hS : IsCompact S) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η))
    (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ S, ∃ η > 0, ∃ V, C.w012146 y (Fin.cons y V) ∧ w384706 C δ φ y V ∈ O η) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.w715738 →
      ∃ V, C.w012146 y (Fin.cons y V) ∧ w384706 C δ φ y V ∈ O η := by
  refine hS.induction_on (p := fun s => ∃ η > 0, ∀ᶠ y in 𝓝ˢ s, y ∈ C.w715738 →
      ∃ V, C.w012146 y (Fin.cons y V) ∧ w384706 C δ φ y V ∈ O η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp [nhdsSet_empty]⟩
  · rintro s t hst ⟨η, hη, ht⟩
    exact ⟨η, hη, ht.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨η, hη, hs⟩ ⟨η', w018422, ht⟩
    have w159613 : 0 < min η η' := lt_min hη w018422
    refine ⟨min η η', w159613, ?_⟩
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hs] with y hy w567796
      obtain ⟨V, hV, w613849⟩ := hy w567796
      exact ⟨V, hV, hmono _ _ w159613 (min_le_left _ _) w613849⟩
    · filter_upwards [ht] with y hy w567796
      obtain ⟨V, hV, w613849⟩ := hy w567796
      exact ⟨V, hV, hmono _ _ w159613 (min_le_right _ _) w613849⟩
  · intro x hx
    obtain ⟨η, hη, V₀, w846249, w474133⟩ := h x hx
    have w000881 := w508314 hG hC hF hφ w846249 ((hO η).mem_nhds w474133)
    refine ⟨interior {y | y ∈ C.w715738 → ∃ V, C.w012146 y (Fin.cons y V) ∧ w384706 C δ φ y V ∈ O η},
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 w000881), η, hη, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 subset_rfl) interior_subset

private lemma w355070 (hG : w915377) (hC : w889430) (hF : w527779)
    {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ} (hφ : v935088 φ) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)}
    (hO : ∀ η, IsOpen (O η)) (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ C.w715738, w142498 y = 1 → ∃ η > 0, ∃ V, C.w012146 y (Fin.cons y V) ∧ w384706 C δ φ y V ∈ O η) :
    ∃ η > 0, ∀ y ∈ C.w715738, ∃ V, C.w012146 y (Fin.cons y V) ∧ w384706 C δ φ y V ∈ O η := by
  obtain ⟨η, hη, w000881⟩ := w704196 hG hC hF hφ (hC N n C.toCone).1
    hO hmono (fun y hy => h y hy.1 hy.2)
  refine ⟨η, hη, fun y hy => ?_⟩
  have hpos := w584023 hy.1
  set r : ℝ := Real.sqrt (w142498 y)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, hr.ne']
  have w924030 : c • y ∈ C.w715738 := ((hC N n C.toCone).2.2 y hy).1 c hc |>.1
  have hnorm : w142498 (c • y) = 1 := by
    rw [w124187]
    have : ‖c‖ = r⁻¹ := by simp [c, abs_of_pos hr]
    rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨V, hV, w613849⟩ := w000881.self_of_nhdsSet (c • y) ⟨w924030, hnorm⟩ w924030
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc
  have w315725 : c⁻¹ • c • y = y := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨c⁻¹ • V, ?_, ?_⟩
  · have := w326172 hG hC hc' hV
    rwa [w315725] at this
  · have := w555500 hG hF hφ w924030 V hc' (δ := δ)
    rw [w315725] at this
    rwa [this]

private lemma w985584 (C : w109341 N n) (δ a : ℝ) (y V : v506607 N) :
    C.v489398 δ (fun _ => a) y V = C.v489398 δ (fun _ => 0) y V := by
  simp [w109341.v489398, w292380]

private lemma w668434 (a : ℝ) : v935088 (fun _ : v506607 N => a) :=
  ⟨contDiffOn_const, fun _ _ _ => rfl⟩

private lemma w356587 (hG : w915377) (hC : w889430) (hF : w527779) {C : w109341 N n}
    (δ : ℝ) (hn : 0 < n) : ∃ a : ℝ, C.w570344 δ fun _ => a := by
  obtain ⟨m, hm, w264725⟩ := w355070 hG hC hF (C := C) (δ := δ) (w668434 0)
    (O := fun η => {x | x.1 < n ∧ η < x.2.2.1})
    (fun η => by
      have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 < n} := isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | η < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2)
    (fun η η' _ hle x hx => ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) (fun y hy _ => by
      obtain ⟨V, hV, hsum⟩ := w904316 hG hC hF (δ := δ) hn hy
      have w156420 : 0 < v376252 (Fin.cons y V : Fin (n + 1) → v506607 N) :=
        ((hG N (n + 1)).1 _).2.1.2 hV.2.2
      have w502249 : 0 < (w384706 C δ (fun _ => 0) y V).2.2.1 :=
        div_pos w156420 (pow_pos (w584023 hy.1) _)
      exact ⟨_, half_pos w502249, V, hV, hsum, half_lt_self w502249⟩)
  refine ⟨-Real.log m, w668434 _, fun y hy => ?_⟩
  obtain ⟨V, hV, hsum, hlt⟩ := w264725 y hy
  refine (w578618 hy).2 ⟨V, hV, ?_, ?_⟩
  · simpa [w384706, w985584] using hsum
  · simpa [w384706, Real.exp_log hm] using hlt

private lemma w534874 (hG : w915377) (hC : w889430) (hF : w527779) {C : w109341 N n}
    {δ : ℝ} {φ : v506607 N → ℝ} (h : C.w570344 δ φ) : ∀ᶠ δ' in 𝓝 δ, C.w570344 δ' φ := by
  obtain ⟨η, hη, w264725⟩ := w355070 hG hC hF h.1 (w798428 n) (w099392 n)
    (fun y hy _ => w583537 hy (h.2 y hy))
  obtain ⟨b₀, hb₀⟩ := (hF N n C δ φ h.1).2.1
  obtain ⟨b₁, hb₁⟩ := (hF N n C (δ + 1) φ h.1).2.1
  have hlim : Tendsto (fun δ' => |δ' - δ| * (|b₀| + |b₁|)) (𝓝 δ) (𝓝 (|δ - δ| * (|b₀| + |b₁|))) :=
    ((continuous_id.sub continuous_const).abs.mul continuous_const).tendsto δ
  filter_upwards [hlim.eventually_lt_const (by simpa using hη)] with δ' w472162
  refine ⟨h.1, fun y hy => ?_⟩
  obtain ⟨V, hV, h1, h2⟩ := w264725 y hy
  have w687821 : ∀ j, 0 ≤ w189011 y (V j) := fun j => ((hG N 0).2 y hy.1).2 (V j) |>.2.1
  have hj : ∀ j, C.v489398 δ' φ y (V j) ≤ C.v489398 δ φ y (V j) + η * w189011 y (V j) := by
    intro j
    have e : C.v489398 δ' φ y (V j) = C.v489398 δ φ y (V j) +
        (δ' - δ) * (C.v489398 (δ + 1) φ y (V j) - C.v489398 δ φ y (V j)) := by
      simp only [w109341.v489398]; ring
    have a₀ := ((hb₀ y hy).2 (V j)).1
    have a₁ := ((hb₁ y hy).2 (V j)).1
    have k₁ : (δ' - δ) * (C.v489398 (δ + 1) φ y (V j) - C.v489398 δ φ y (V j)) ≤
        |δ' - δ| * ((|b₀| + |b₁|) * w189011 y (V j)) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_sub _ _) ?_
      have := le_abs_self b₀
      have := le_abs_self b₁
      nlinarith [w687821 j]
    have k₂ : |δ' - δ| * ((|b₀| + |b₁|) * w189011 y (V j)) ≤ η * w189011 y (V j) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right w472162.le (w687821 j)
    linarith
  have hsum : ∑ j, C.v489398 δ' φ y (V j) ≤ ∑ j, C.v489398 δ φ y (V j) + η * |∑ j, w189011 y (V j)| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => w687821 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  refine (w578618 hy).2 ⟨V, hV, lt_of_le_of_lt hsum h1, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (by simp [w384706]; linarith)) h2

private lemma w680451 (hG : w915377) (hC : w889430) (hF : w527779) {C : w109341 N n} {δ : ℝ}
    {φ : v506607 N → ℝ} (hφ : v935088 φ) {y : v506607 N} (hy : y ∈ C.w715738) {c : ℂ} (hc : c ≠ 0)
    (h : C.w150587 δ φ y) : C.w150587 δ φ (c • y) := by
  obtain ⟨V, hV, h1, h2⟩ := (w578618 hy).1 h
  have w924030 : c • y ∈ C.w715738 := ((hC N n C.toCone).2.2 y hy).1 c hc |>.1
  have e := w555500 hG hF hφ hy V hc (δ := δ)
  refine (w578618 w924030).2 ⟨c • V, w326172 hG hC hc hV, ?_, ?_⟩ <;> rw [e] <;> assumption

private lemma w011919 (hG : w915377) (hC : w889430) (hF : w527779)
    {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ} (hφ : v935088 φ) {S : Set (v506607 N)}
    (hSC : S ⊆ C.w715738) (hS : IsCompact S) (h : ∀ y ∈ S, C.w150587 δ φ y) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.w715738 → ∀ ψ, φ y - η ≤ ψ y →
      (∀ V, C.v864413 y V → w292380 ψ y V ≤ w292380 φ y V + η * w189011 y V) → C.w150587 δ ψ y := by
  obtain ⟨η, hη, w000881⟩ := w704196 hG hC hF hφ hS (w798428 n)
    (w099392 n) (fun y hy => w583537 (hSC hy) (h y hy))
  refine ⟨η, hη, ?_⟩
  filter_upwards [w000881] with y hy w567796 ψ hψ w052155
  obtain ⟨V, hV, h1, h2⟩ := hy w567796
  have w687821 : ∀ j, 0 ≤ w189011 y (V j) := fun j => ((hG N 0).2 y w567796.1).2 (V j) |>.2.1
  have hj : ∀ j, C.v489398 δ ψ y (V j) ≤ C.v489398 δ φ y (V j) + η * w189011 y (V j) := by
    intro j
    have := w052155 (V j) (by simpa using hV.2.1 j.succ)
    simp only [w109341.v489398]; linarith
  have hsum : ∑ j, C.v489398 δ ψ y (V j) ≤ ∑ j, C.v489398 δ φ y (V j) + η * |∑ j, w189011 y (V j)| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => w687821 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  have hpos : 0 < w142498 y ^ (n + 1) := pow_pos (w584023 w567796.1) _
  refine ⟨V, hV, lt_of_le_of_lt hsum h1, ?_⟩
  have h2' : Real.exp (η - φ y) * w142498 y ^ (n + 1) < v376252 (Fin.cons y V : Fin (n + 1) → v506607 N) := by
    have := h2; simp only [w384706] at this; rwa [lt_div_iff₀ hpos] at this
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpos.le) h2'

theorem w911590 : w025780 := by
  intro hG hC hF N n C δ hn
  refine ⟨w356587 hG hC hF δ hn, fun φ hφ => w534874 hG hC hF hφ,
    fun φ hφ y hy => ⟨fun c hc h => w680451 hG hC hF hφ hy hc h,
      fun V hV hneg => w823520 hG hC hF hφ hy hV hneg⟩,
    fun φ hφ S hSC hS h => w011919 hG hC hF hφ hSC hS h⟩

end w439130.w772194
