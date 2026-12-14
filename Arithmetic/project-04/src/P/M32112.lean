import P.M98322
import P.M33183
import P.M01581

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.v795747

open w439130.w772194.w438592.w025780.w306805 w439130.w772194.v795747.w438592.w025780.w488051

variable {N n : ℕ}

private def w335800 (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (y : v506607 N) (c : Fin n → v506607 C.R) :
    ℝ × ℝ × ℝ × ℝ :=
  (∑ j, C.v489398 δ φ y (v279246 C.field y (c j)), ∑ j, w189011 y (v279246 C.field y (c j)),
    v376252 (C.v157218 y c) / w142498 y ^ ((n + 1) * (C.k + 1)), φ y)

private lemma w814749 (hG : w915377) (hF : w527779) {C : w109341 N n} {δ : ℝ}
    {φ : v506607 N → ℝ} (hφ : v935088 φ) {y : v506607 N} (hy : y ∈ C.w715738) (c : Fin n → v506607 C.R)
    {a : ℂ} (ha : a ≠ 0) :
    w335800 C δ φ (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) = w335800 C δ φ y c := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have w365541 := fun V => ((hb y hy).2 V).2.2 a 0 ha
  have w687821 := fun W : v506607 N => ((hG N 0).2 y hy.1).2 W |>.2.2.2 a 0 ha
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hny := w584023 hy.1
  simp only [w335800, Prod.mk.injEq]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_, ?_, hφ.2 a y ha⟩
  · rw [w616502 C.toPair ha]; simpa using w365541 (v279246 C.field y (c j))
  · rw [w616502 C.toPair ha]; simpa using w687821 (v279246 C.field y (c j))
  · rw [w685659 C.toPair ha, w025137 hG, w124187, mul_pow, ← pow_mul, norm_pow, ← pow_mul]
    field_simp
    ring_nf

private lemma w815478 (hF : w527779) {C : w109341 N n} {δ : ℝ}
    {φ : v506607 N → ℝ} (hφ : v935088 φ) (c : Fin n → v506607 C.R) {y : v506607 N} (hy : y ∈ C.w715738) :
    ContinuousWithinAt (fun z => w335800 C δ φ z c) C.w715738 y := by
  obtain ⟨⟨H, w069535, hH⟩, -, -, -⟩ := hF N n C δ φ hφ
  have hy0 : y ≠ 0 := hy.1
  simp only [w335800]
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
  · have w660186 : ContinuousWithinAt (fun z => (H z, z)) C.w715738 y := (w069535 y hy).prodMk continuousWithinAt_id
    have hout : Continuous fun m : (Fin N → Fin N → ℂ) × v506607 N =>
        ∑ j, w098123 (Matrix.of m.1) (v279246 C.field m.2 (c j)) :=
      continuous_finsetSum _ fun j _ =>
        w465583.comp (continuous_fst.prodMk ((w541529 _ _).comp continuous_snd))
    refine (hout.continuousAt.comp_continuousWithinAt w660186).congr (fun z hz => ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => (hH z hz).2 _
    · exact Finset.sum_congr rfl fun j _ => (hH y hy).2 _
  · refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have hj : ContinuousAt ((fun q : v506607 N × v506607 N => w189011 q.1 q.2) ∘
        fun z => (z, v279246 C.field z (c j))) y :=
      ContinuousAt.comp (w891607 (V := v279246 C.field y (c j)) hy0)
        (continuous_id.prodMk (w541529 _ _)).continuousAt
    exact hj
  · refine ContinuousAt.continuousWithinAt ?_
    exact ((w135473.comp (w569921 C.toPair c)).continuousAt).div
      (w086785.pow _).continuousAt (pow_ne_zero _ (w584023 hy0).ne')
  · exact (hφ.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy0)).continuousWithinAt

private lemma w844067 (hG : w915377) (hF : w527779) {C : w109341 N n} {δ : ℝ}
    {φ : v506607 N → ℝ} (hφ : v935088 φ) {y₀ : v506607 N} {c₀ : Fin n → v506607 C.R} (h₀ : C.v359387 y₀ c₀)
    {O : Set (ℝ × ℝ × ℝ × ℝ)} (hO : O ∈ 𝓝 (w335800 C δ φ y₀ c₀)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ C.w715738 → ∃ c, C.v359387 y c ∧ w335800 C δ φ y c ∈ O := by
  have hy₀ : y₀ ∈ C.w715738 := h₀.1
  have hpos : 0 < v376252 (C.v157218 y₀ c₀) := ((hG C.P (n + 1)).1 _).2.1.mpr h₀.2
  have h1 : ∀ᶠ z in 𝓝 y₀, 0 < v376252 (C.v157218 z c₀) :=
    ((w135473.comp (w569921 C.toPair c₀)).tendsto y₀).eventually_const_lt hpos
  have h2 : ∀ᶠ z in 𝓝[C.w715738] y₀, w335800 C δ φ z c₀ ∈ O :=
    (w815478 hF hφ c₀ hy₀).tendsto.eventually_mem hO
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h1, h2] with z w922698 hz2 hzC
  exact ⟨c₀, ⟨hzC, ((hG C.P (n + 1)).1 _).2.1.mp w922698⟩, hz2 hzC⟩

private lemma w335909 (hG : w915377) (hF : w527779) {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ}
    (hφ : v935088 φ) {y : v506607 N} {c : Fin n → v506607 C.R} (hc : C.v359387 y c) (j : Fin n)
    (b : v506607 C.R) (g : Fin (n + 1) → ℂ) (hb : v279246 C.value y b = ∑ i, g i • C.v157218 y c i)
    (hg : g j.succ ≠ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    C.v359387 y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b)) ∧
      v376252 (C.v157218 y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b))) =
        t ^ 2 * (‖g j.succ‖ ^ 2 * (s ^ 2) ^ (n - 1) * v376252 (C.v157218 y c)) ∧
      ∑ i, C.v489398 δ φ y (v279246 C.field y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b) i)) =
        t ^ 2 * C.v489398 δ φ y (v279246 C.field y b) +
          s ^ 2 * ∑ i ∈ Finset.univ \ {j}, C.v489398 δ φ y (v279246 C.field y (c i)) := by
  set k : Fin (n + 1) := j.succ with w082246
  set c' : Fin n → v506607 C.R := Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b) with hc'
  set d : Fin (n + 1) → ℂ := Fin.cons 1 (Function.update (fun _ => (s : ℂ)) j 1) with hd
  set M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).updateRow k
    ((t : ℂ) • g) with hM₁
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal d * M₁ with hM
  have w800877 : M₁.det = (t : ℂ) * g k := by
    have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k ((t : ℂ) • g)
    have w908846 : (∑ m, ((t : ℂ) • g) m • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) m) = (t : ℂ) • g := by
      funext b'
      simp [Matrix.one_apply, Finset.sum_apply]
    rw [w908846, Matrix.det_one] at h
    simpa [hM₁] using h
  have w728137 : ∏ a, d a = (s : ℂ) ^ (n - 1) := by
    rw [hd, Fin.prod_univ_succ, Fin.cons_zero, one_mul]
    simp only [Fin.cons_succ]
    rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.prod_const, one_mul,
      Finset.card_univ_sdiff, Finset.card_singleton, Fintype.card_fin]
  have w557112 : M.det = (t : ℂ) * g k * (s : ℂ) ^ (n - 1) := by
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, w728137, w800877]; ring
  have w090100 : M.det ≠ 0 := by
    rw [w557112]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast ht.ne') hg) (pow_ne_zero _ (by exact_mod_cast hs.ne'))
  have w887369 : (fun a => ∑ b', M a b' • C.v157218 y c b') = C.v157218 y c' := by
    funext a
    simp only [hM, Matrix.diagonal_mul]
    refine Fin.cases ?_ (fun i => ?_) a
    · have h0 : (0 : Fin (n + 1)) ≠ k := (Fin.succ_ne_zero j).symm
      simp only [hM₁, Matrix.updateRow_ne h0, hd, Fin.cons_zero, one_mul, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp [Pair.v157218]
    · by_cases hi : i = j
      · subst hi
        simp only [hM₁, w082246, Matrix.updateRow_self, hd, Fin.cons_succ, Function.update_self, one_mul,
          Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [← Finset.smul_sum, ← hb]
        simp [Pair.v157218, hc']
        rw [← Complex.coe_smul, ← Complex.coe_smul, w782781]
      · have w713276 : i.succ ≠ k := fun h => hi (Fin.succ_injective _ h)
        simp only [hM₁, Matrix.updateRow_ne w713276, hd, Fin.cons_succ, Function.update_of_ne hi, Matrix.one_apply,
          mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp [Pair.v157218, hc', Function.update_of_ne hi]
        rw [← Complex.coe_smul, ← Complex.coe_smul, w782781]
  obtain ⟨hli, w156420⟩ := w071434 hG hc.2 M w090100
  rw [w887369] at hli w156420
  refine ⟨⟨hc.1, hli⟩, ?_, ?_⟩
  · rw [w156420, w557112]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos ht]
    ring
  · have w500772 : (fun i => C.v489398 δ φ y (v279246 C.field y (c' i))) = Function.update
        (fun i => C.v489398 δ φ y (v279246 C.field y ((s : ℂ) • c i))) j
          (C.v489398 δ φ y (v279246 C.field y ((t : ℂ) • b))) := by
      funext i
      exact Function.apply_update (fun _ v => C.v489398 δ φ y (v279246 C.field y v)) _ j _ i
    rw [show ∑ i, C.v489398 δ φ y (v279246 C.field y (c' i)) =
        ∑ i, (fun i => C.v489398 δ φ y (v279246 C.field y (c' i))) i from rfl, w500772,
      Finset.sum_update_of_mem (Finset.mem_univ j), Finset.mul_sum]
    simp only [w782781, w246463 hF hφ hc.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      abs_of_pos ht]

private lemma w224576 (hG : w915377) (hP : w245994) (hF : w527779) {C : w109341 N n}
    {δ : ℝ} {φ : v506607 N → ℝ} (hφ : v935088 φ) (hn : 0 < n) {y : v506607 N} (hy : y ∈ C.w715738)
    (hyi : y ∉ C.v668078) : C.w150587 δ φ y := by
  obtain ⟨⟨c, hc⟩, hcb, -, -⟩ := hP N n C.toPair y hy
  obtain ⟨htan, -, -, ⟨ce, hce, w274055⟩, -⟩ := C.fibre y hy
  set B : Fin (n + 1) → v506607 N := Fin.cons y fun j => v279246 C.field y (c j) with hB
  set e : Fin (n + 1) → v506607 C.R := Fin.cons ce c with he
  have heB : ∀ i, v279246 C.field y (e i) = B i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [he, hB] using hce
    · simp [he, hB]
  have w000881 : ∀ i, v279246 C.value y (e i) = C.v157218 y c i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [he, Pair.v157218] using w274055
    · simp [he, Pair.v157218]
  have w804191 : ¬ LinearIndependent ℂ B := by
    intro h
    refine hyi (((hcb c hc).2).mpr ⟨hy, fun i => ?_, h⟩)
    have h' := htan (e i)
    rw [heB] at h'
    exact h'
  obtain ⟨g, w043565, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp w804191
  obtain ⟨j, hj⟩ : ∃ j : Fin n, g j.succ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hsum := w043565
    rw [Fin.sum_univ_succ] at hsum
    simp only [h, zero_smul, Finset.sum_const_zero, add_zero, hB, Fin.cons_zero] at hsum
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hy.1
    exact hi₀ (Fin.cases hg0 (fun i => h i) i₀)
  set b : v506607 C.R := ∑ i, g i • e i with w860044
  have w805838 : v279246 C.field y b = 0 := by
    rw [w860044, w297389]
    simp only [w782781, heB]
    exact w043565
  have w626489 : v279246 C.value y b = ∑ i, g i • C.v157218 y c i := by
    rw [w860044, w297389]
    simp only [w782781, w000881]
  have h0 : C.v489398 δ φ y 0 = 0 := by simpa using w497374 hF hφ hy 0
  set K := ∑ i ∈ Finset.univ \ {j}, C.v489398 δ φ y (v279246 C.field y (c i))
  set E := Real.exp (-φ y) * w142498 y ^ ((n + 1) * (C.k + 1))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set s : ℝ := Real.sqrt (n / (|K| + 1))
  have hK1 : 0 < |K| + 1 := by have := abs_nonneg K; linarith
  have w344415 : s ^ 2 = n / (|K| + 1) := Real.sq_sqrt (div_pos hnR hK1).le
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hnR hK1)
  have w156420 : 0 < v376252 (C.v157218 y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  set X := ‖g j.succ‖ ^ 2 * (s ^ 2) ^ (n - 1) * v376252 (C.v157218 y c)
  have hX : 0 < X := by
    have : 0 < ‖g j.succ‖ := norm_pos_iff.mpr hj
    exact mul_pos (mul_pos (pow_pos this 2) (pow_pos (pow_pos hs 2) _)) w156420
  set t : ℝ := Real.sqrt ((|E| + 1) / X)
  have w400209 : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  have w342257 : t ^ 2 = (|E| + 1) / X := Real.sq_sqrt (div_pos w400209 hX).le
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos w400209 hX)
  obtain ⟨hbasis, w910857, w365541⟩ := w335909 hG hF hφ hc j b g w626489 hj hs ht (δ := δ)
  refine ⟨_, hbasis, ?_, ?_⟩
  · rw [w365541, w805838, h0, mul_zero, zero_add, w344415]
    have h1 : n / (|K| + 1) * K ≤ n / (|K| + 1) * |K| :=
      mul_le_mul_of_nonneg_left (le_abs_self K) (div_pos hnR hK1).le
    have h2 : n / (|K| + 1) * |K| < n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hK1]
      nlinarith [abs_nonneg K]
    linarith
  · rw [w910857, w342257, div_mul_cancel₀ _ hX.ne']
    linarith [le_abs_self E]

private lemma w823520 (hG : w915377) (hP : w245994) (hF : w527779) {C : w109341 N n}
    {δ : ℝ} {φ : v506607 N → ℝ} (hφ : v935088 φ) (hn : 0 < n) {y : v506607 N} (hy : y ∈ C.w715738)
    {V : v506607 N} (hV : C.v864413 y V) (hneg : C.v489398 δ φ y V < 0) : C.w150587 δ φ y := by
  by_cases hyi : y ∈ C.v668078
  swap
  · exact w224576 hG hP hF hφ hn hy hyi
  obtain ⟨⟨c, hc⟩, hcb, -, -⟩ := hP N n C.toPair y hy
  obtain ⟨-, -, -, -, w477261⟩ := C.fibre y hy
  obtain ⟨b, w632953⟩ := w477261.mpr hyi.2 V hV
  obtain ⟨a₀, a, w741248, w805838⟩ := (hcb c hc).1 b
  set g : Fin (n + 1) → ℂ := Fin.cons a₀ a with w799495
  have w626489 : v279246 C.value y b = ∑ i, g i • C.v157218 y c i := by
    rw [w741248, Fin.sum_univ_succ]
    simp [w799495, Pair.v157218]
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have w463475 : V = a₀ • y := by
      rw [← w632953, w805838]
      simp [h]
    rw [w463475, w497374 hF hφ hy] at hneg
    exact lt_irrefl _ hneg
  have w163131 : g j.succ ≠ 0 := by simpa [w799495] using hj
  set f := C.v489398 δ φ y V
  set K := ∑ i ∈ Finset.univ \ {j}, C.v489398 δ φ y (v279246 C.field y (c i))
  set E := Real.exp (-φ y) * w142498 y ^ ((n + 1) * (C.k + 1))
  have w156420 : 0 < v376252 (C.v157218 y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  set P := ‖g j.succ‖ ^ 2 * ((1 : ℝ) ^ 2) ^ (n - 1) * v376252 (C.v157218 y c)
  have hP0 : 0 < P := by
    have : 0 < ‖g j.succ‖ := norm_pos_iff.mpr w163131
    simp only [P, one_pow, mul_one]
    exact mul_pos (pow_pos this 2) w156420
  have hK0 : 0 ≤ |K| + n + 1 := by have := abs_nonneg K; positivity
  have w400209 : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  set A := (|K| + n + 1) / (-f)
  set Q := (|E| + 1) / P
  have hA : A * f = -(|K| + n + 1) := by
    simp only [A]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have w671926 : 0 ≤ A := div_nonneg hK0 (by linarith)
  have hQ : Q * P = |E| + 1 := by simp only [Q]; field_simp
  have w332728 : 0 < Q := div_pos w400209 hP0
  set t : ℝ := Real.sqrt (A + Q)
  have w342257 : t ^ 2 = A + Q := Real.sq_sqrt (by linarith)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hbasis, w910857, w365541⟩ := w335909 hG hF hφ hc j b g w626489 w163131 one_pos ht (δ := δ)
  refine ⟨_, hbasis, ?_, ?_⟩
  · rw [w365541, w632953, w342257, one_pow, one_mul, add_mul]
    have : Q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos w332728.le hneg.le
    have hK := le_abs_self K
    have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [w910857]
    change E < t ^ 2 * P
    rw [w342257, add_mul]
    have : 0 ≤ A * P := mul_nonneg w671926 hP0.le
    have hE := le_abs_self E
    linarith

private lemma w228276 {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ} {y : v506607 N}
    (hy : y ∈ C.w715738) : C.w150587 δ φ y ↔ ∃ c, C.v359387 y c ∧
      (w335800 C δ φ y c).1 < n ∧ Real.exp (-(w335800 C δ φ y c).2.2.2) < (w335800 C δ φ y c).2.2.1 := by
  have hpos : 0 < w142498 y ^ ((n + 1) * (C.k + 1)) := pow_pos (w584023 hy.1) _
  simp only [w109341.w150587, w335800, lt_div_iff₀ hpos]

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

private lemma w583537 {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ} {y : v506607 N}
    (hy : y ∈ C.w715738) (h : C.w150587 δ φ y) :
    ∃ η > 0, ∃ c, C.v359387 y c ∧ w335800 C δ φ y c ∈ w754255 n η := by
  obtain ⟨c, hc, h1, h2⟩ := (w228276 hy).1 h
  obtain ⟨η, hη, h3, h4⟩ := w528649 (b := (w335800 C δ φ y c).2.1) h1 h2
  exact ⟨η, hη, c, hc, h3, h4⟩

private lemma w704196 (hG : w915377) (hF : w527779) {C : w109341 N n} {δ : ℝ}
    {φ : v506607 N → ℝ} (hφ : v935088 φ) {S : Set (v506607 N)} (hS : IsCompact S)
    {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η)) (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ S, ∃ η > 0, ∃ c, C.v359387 y c ∧ w335800 C δ φ y c ∈ O η) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.w715738 → ∃ c, C.v359387 y c ∧ w335800 C δ φ y c ∈ O η := by
  refine hS.induction_on (p := fun s => ∃ η > 0, ∀ᶠ y in 𝓝ˢ s, y ∈ C.w715738 →
      ∃ c, C.v359387 y c ∧ w335800 C δ φ y c ∈ O η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp [nhdsSet_empty]⟩
  · rintro s t hst ⟨η, hη, ht⟩
    exact ⟨η, hη, ht.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨η, hη, hs⟩ ⟨η', w018422, ht⟩
    have w159613 : 0 < min η η' := lt_min hη w018422
    refine ⟨min η η', w159613, ?_⟩
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hs] with y hy w567796
      obtain ⟨c, hc, w515693⟩ := hy w567796
      exact ⟨c, hc, hmono _ _ w159613 (min_le_left _ _) w515693⟩
    · filter_upwards [ht] with y hy w567796
      obtain ⟨c, hc, w515693⟩ := hy w567796
      exact ⟨c, hc, hmono _ _ w159613 (min_le_right _ _) w515693⟩
  · intro x hx
    obtain ⟨η, hη, c₀, hc₀, w474133⟩ := h x hx
    have w000881 := w844067 hG hF hφ hc₀ ((hO η).mem_nhds w474133)
    refine ⟨interior {y | y ∈ C.w715738 → ∃ c, C.v359387 y c ∧ w335800 C δ φ y c ∈ O η},
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 w000881), η, hη, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 subset_rfl) interior_subset

private lemma w355070 (hG : w915377) (hC : w889430) (hF : w527779) {C : w109341 N n}
    {δ : ℝ} {φ : v506607 N → ℝ} (hφ : v935088 φ) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η))
    (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ C.w715738, w142498 y = 1 → ∃ η > 0, ∃ c, C.v359387 y c ∧ w335800 C δ φ y c ∈ O η) :
    ∃ η > 0, ∀ y ∈ C.w715738, ∃ c, C.v359387 y c ∧ w335800 C δ φ y c ∈ O η := by
  obtain ⟨η, hη, w000881⟩ := w704196 hG hF hφ (hC N n C.toCone).1
    hO hmono (fun y hy => h y hy.1 hy.2)
  refine ⟨η, hη, fun y hy => ?_⟩
  have hpos := w584023 hy.1
  set r : ℝ := Real.sqrt (w142498 y)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set a : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have ha : a ≠ 0 := by simp [a, hr.ne']
  have hay : a • y ∈ C.w715738 := ((hC N n C.toCone).2.2 y hy).1 a ha |>.1
  have hnorm : w142498 (a • y) = 1 := by
    rw [w124187]
    have : ‖a‖ = r⁻¹ := by simp [a, abs_of_pos hr]
    rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨c, hc, w515693⟩ := w000881.self_of_nhdsSet (a • y) ⟨hay, hnorm⟩ hay
  have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
  have w315725 : a⁻¹ • a • y = y := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  refine ⟨fun j => a⁻¹ ^ ((1 : ℤ) - C.e) • c j, ?_, ?_⟩
  · have := w953263 hC ha' hc
    rwa [w315725] at this
  · have := w814749 hG hF hφ hay c ha' (δ := δ)
    rw [w315725] at this
    rwa [this]

private lemma w356587 (hG : w915377) (hC : w889430) (hP : w245994) (hF : w527779)
    {C : w109341 N n} (δ : ℝ) (hn : 0 < n) : ∃ a : ℝ, C.w570344 δ fun _ => a := by
  have w018247 : v935088 (fun _ : v506607 N => (0 : ℝ)) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨m, hm, w264725⟩ := w355070 hG hC hF (C := C) (δ := δ) w018247
    (O := fun η => {x | x.1 < n ∧ η < x.2.2.1})
    (fun η => by
      have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 < n} := isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | η < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2)
    (fun η η' _ hle x hx => ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) (fun y hy _ => by
      obtain ⟨c, hc⟩ := (hP N n C.toPair y hy).1
      set j : Fin n := ⟨0, hn⟩
      set K := ∑ i, C.v489398 δ (fun _ => 0) y (v279246 C.field y (c i))
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      set s : ℝ := Real.sqrt (n / (|K| + 1))
      have w344415 : s ^ 2 = n / (|K| + 1) := Real.sq_sqrt (by positivity)
      have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hb : v279246 C.value y (c j) = ∑ i, (Pi.single j.succ (1 : ℂ) : Fin (n + 1) → ℂ) i • C.v157218 y c i := by
        simp [Pi.single_apply, Pair.v157218]
      obtain ⟨hc', w156420, hsum⟩ := w335909 hG hF w018247 hc j (c j) _ hb (by simp) hs hs
      rw [Function.update_eq_self j (fun i => (s : ℂ) • c i)] at hc' w156420 hsum
      have hK : C.v489398 δ (fun _ => 0) y (v279246 C.field y (c j)) +
          ∑ i ∈ Finset.univ \ {j}, C.v489398 δ (fun _ => 0) y (v279246 C.field y (c i)) = K := by
        exact (Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)
          (fun i => C.v489398 δ (fun _ => 0) y (v279246 C.field y (c i)))).symm
      have w030415 : ∑ i, C.v489398 δ (fun _ => 0) y (v279246 C.field y ((s : ℂ) • c i)) = s ^ 2 * K := by
        rw [hsum, ← hK]; ring
      have hg0 : 0 < v376252 (C.v157218 y c) := ((hG C.P (n + 1)).1 _).2.1.2 hc.2
      have w910857 : 0 < v376252 (C.v157218 y fun i => (s : ℂ) • c i) := by
        rw [w156420]; simp only [Pi.single_eq_same, norm_one, one_pow, one_mul]; positivity
      have w502249 : 0 < (w335800 C δ (fun _ => 0) y fun i => (s : ℂ) • c i).2.2.1 :=
        div_pos w910857 (pow_pos (w584023 hy.1) _)
      refine ⟨_, half_pos w502249, _, hc', ?_, half_lt_self w502249⟩
      show ∑ i, C.v489398 δ (fun _ => 0) y (v279246 C.field y ((s : ℂ) • c i)) < n
      rw [w030415, w344415]
      have h1 : n / (|K| + 1) * K ≤ n / (|K| + 1) * |K| :=
        mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
      have h2 : n / (|K| + 1) * |K| < n := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg K]
      linarith)
  refine ⟨-Real.log m, ⟨contDiffOn_const, fun _ _ _ => rfl⟩, fun y hy => ?_⟩
  obtain ⟨c, hc, hsum, hlt⟩ := w264725 y hy
  have w365541 : ∀ V, C.v489398 δ (fun _ => -Real.log m) y V = C.v489398 δ (fun _ => 0) y V := by
    intro V; simp [w109341.v489398, w292380]
  refine (w228276 hy).2 ⟨c, hc, ?_, ?_⟩
  · simpa [w335800, w365541] using hsum
  · simpa [w335800, Real.exp_log hm] using hlt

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
  obtain ⟨c, hc, h1, h2⟩ := w264725 y hy
  have w687821 : ∀ j, 0 ≤ w189011 y (v279246 C.field y (c j)) := fun j =>
    ((hG N 0).2 y hy.1).2 (v279246 C.field y (c j)) |>.2.1
  have hj : ∀ j, C.v489398 δ' φ y (v279246 C.field y (c j)) ≤
      C.v489398 δ φ y (v279246 C.field y (c j)) + η * w189011 y (v279246 C.field y (c j)) := by
    intro j
    set V := v279246 C.field y (c j)
    have e : C.v489398 δ' φ y V = C.v489398 δ φ y V + (δ' - δ) * (C.v489398 (δ + 1) φ y V - C.v489398 δ φ y V) := by
      simp only [w109341.v489398]; ring
    have a₀ := ((hb₀ y hy).2 V).1
    have a₁ := ((hb₁ y hy).2 V).1
    have k₁ : (δ' - δ) * (C.v489398 (δ + 1) φ y V - C.v489398 δ φ y V) ≤ |δ' - δ| * ((|b₀| + |b₁|) * w189011 y V) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_sub _ _) ?_
      have := le_abs_self b₀
      have := le_abs_self b₁
      nlinarith [w687821 j]
    have k₂ : |δ' - δ| * ((|b₀| + |b₁|) * w189011 y V) ≤ η * w189011 y V := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right w472162.le (w687821 j)
    linarith
  have hsum : ∑ j, C.v489398 δ' φ y (v279246 C.field y (c j)) ≤ ∑ j, C.v489398 δ φ y (v279246 C.field y (c j)) +
      η * |∑ j, w189011 y (v279246 C.field y (c j))| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => w687821 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  refine (w228276 hy).2 ⟨c, hc, lt_of_le_of_lt hsum h1, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (by simp [w335800]; linarith)) h2

private lemma w680451 (hG : w915377) (hC : w889430) (hF : w527779) {C : w109341 N n} {δ : ℝ}
    {φ : v506607 N → ℝ} (hφ : v935088 φ) {y : v506607 N} (hy : y ∈ C.w715738) {a : ℂ} (ha : a ≠ 0)
    (h : C.w150587 δ φ y) : C.w150587 δ φ (a • y) := by
  obtain ⟨c, hc, h1, h2⟩ := (w228276 hy).1 h
  have hay : a • y ∈ C.w715738 := ((hC N n C.toCone).2.2 y hy).1 a ha |>.1
  have e := w814749 hG hF hφ hy c ha (δ := δ)
  refine (w228276 hay).2 ⟨_, w953263 hC ha hc, ?_, ?_⟩ <;> rw [e] <;> assumption

private lemma w011919 (hG : w915377) (hF : w527779) {C : w109341 N n} {δ : ℝ}
    {φ : v506607 N → ℝ} (hφ : v935088 φ) {S : Set (v506607 N)} (hSC : S ⊆ C.w715738) (hS : IsCompact S)
    (h : ∀ y ∈ S, C.w150587 δ φ y) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.w715738 → ∀ ψ, φ y - η ≤ ψ y →
      (∀ V, C.v864413 y V → w292380 ψ y V ≤ w292380 φ y V + η * w189011 y V) → C.w150587 δ ψ y := by
  obtain ⟨η, hη, w000881⟩ := w704196 hG hF hφ hS (w798428 n)
    (w099392 n) (fun y hy => w583537 (hSC hy) (h y hy))
  refine ⟨η, hη, ?_⟩
  filter_upwards [w000881] with y hy w567796 ψ hψ w052155
  obtain ⟨c, hc, h1, h2⟩ := hy w567796
  have w687821 : ∀ j, 0 ≤ w189011 y (v279246 C.field y (c j)) := fun j =>
    ((hG N 0).2 y w567796.1).2 (v279246 C.field y (c j)) |>.2.1
  have hj : ∀ j, C.v489398 δ ψ y (v279246 C.field y (c j)) ≤
      C.v489398 δ φ y (v279246 C.field y (c j)) + η * w189011 y (v279246 C.field y (c j)) := by
    intro j
    have := w052155 (v279246 C.field y (c j)) ((C.fibre y w567796).1 (c j))
    simp only [w109341.v489398]; linarith
  have hsum : ∑ j, C.v489398 δ ψ y (v279246 C.field y (c j)) ≤ ∑ j, C.v489398 δ φ y (v279246 C.field y (c j)) +
      η * |∑ j, w189011 y (v279246 C.field y (c j))| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => w687821 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  have hpos : 0 < w142498 y ^ ((n + 1) * (C.k + 1)) := pow_pos (w584023 w567796.1) _
  refine ⟨c, hc, lt_of_le_of_lt hsum h1, ?_⟩
  have h2' : Real.exp (η - φ y) * w142498 y ^ ((n + 1) * (C.k + 1)) < v376252 (C.v157218 y c) := by
    have := h2; simp only [w335800] at this; rwa [lt_div_iff₀ hpos] at this
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpos.le) h2'

theorem w911590 : w025780 := by
  intro hG hC hP hF N n C δ hn
  refine ⟨w356587 hG hC hP hF δ hn, fun φ hφ => w534874 hG hC hF hφ,
    fun φ hφ y hy => ⟨fun a ha h => w680451 hG hC hF hφ hy ha h,
      w224576 hG hP hF hφ hn hy, fun V hV hneg => w823520 hG hP hF hφ hn hy hV hneg⟩,
    fun φ hφ S hSC hS h => w011919 hG hF hφ hSC hS h⟩

end w439130.w772194.v795747
