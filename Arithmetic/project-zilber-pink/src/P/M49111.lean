module
public import P.M61405
public import P.M44762
public import P.M14197
public import P.M82163
public import P.M87297

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w154282
open w357961 w357961.w080701 w357961.w560388 w957514 Cone w247136

def w074798 (t : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then t.toNNReal * (om i μ + 1) else 0

def w410798 (t : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => t.toNNReal * om i μ

def w551851 (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then om i μ + 1 else 0

def w466947 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then w536034 t lam e om n i μ else 0

def w687699 (t : ℝ) : ℝ → ℝ≥0 := fun μ => (min μ t).toNNReal

def w008687 : ℝ → ℝ≥0 := fun μ => μ.toNNReal

def w218785 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := w883580.w321511 (w610601 t lam) e om

def w356057 (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := w883580.w136937 e om

def w161457 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => pS t lam e om n i μ - w571447 t lam e om n i μ

def w609171 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => lam.toNNReal * (w161457 t lam e om n i μ + w218785 t lam e om i μ - w356057 e om i μ)

def w744351 (p : ℕ) [Fact p.Prime] (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  v376252 p n (fun i μ => a i μ + c i μ) (w571447 t lam e om n) +
    ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (c i)) (w883580.v036057 p (w161457 t lam e om n i))

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
private lemma w789599 (hw : w356041) : w989057 (fun μ => (w883580.v036057 p w008687 μ : ℝ)) := w330769 hw

omit [Fact p.Prime] in
private lemma w948973 (t : ℝ) : w989057 (fun μ => (w883580.v036057 p (w687699 t) μ : ℝ)) := (w701186.w687699 t).w221899

private lemma w670829 (h : w464998 t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) : (w687699 t μ : ℝ) = min μ t :=
  Real.coe_toNNReal _ (le_min hμ.le h.w162176.le)

private lemma w195712 {μ : ℝ} (hμ : 0 < μ) : (w008687 μ : ℝ) = μ := Real.coe_toNNReal _ hμ.le

private lemma w115533 (h : w464998 t lam e S k i₀ n om) {i : ℕ} (hi : i < n) (μ : ℝ) :
    (w074798 t om n i μ : ℝ) = t * (w957514.v519385 om μ i + 1) := by
  simp only [w074798, hi, ite_true, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ h.w162176.le]
  rfl

private lemma w403098 (h : w464998 t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (w410798 t om i μ : ℝ) = t * w957514.v519385 om μ i := by
  simp only [w410798, NNReal.coe_mul, Real.coe_toNNReal _ h.w162176.le]
  rfl

private lemma w304811 {i : ℕ} (hi : i < n) (μ : ℝ) :
    (w551851 om n i μ : ℝ) = w957514.v519385 om μ i + 1 := by
  simp only [w551851, hi, ite_true, NNReal.coe_add, NNReal.coe_one]
  rfl

private lemma w529770 (h : w464998 t lam e S k i₀ n om) {i : ℕ} (hi : i < n) {μ : ℝ} (hμ : 0 < μ) :
    (w466947 t lam e om n i μ : ℝ) =
      w579144.a' e (w957514.v599770 t μ) (w957514.w353116 lam μ) (w957514.v519385 om μ) n i := by
  simp only [w466947, hi, ite_true]
  exact (w957514.w720946 h hμ i).2.2.2 hi.le

private lemma w552703 (i : ℕ) (μ : ℝ) :
    (w218785 t lam e om i μ : ℝ) = w579144.w034423 e (w957514.v599770 t μ) (w957514.w353116 lam μ) (w957514.v519385 om μ) i :=
  (w957514.w303427 t lam e om i μ).1

private lemma w756224 (i : ℕ) (μ : ℝ) : (w356057 e om i μ : ℝ) = w579144.w397505 e (w957514.v519385 om μ) i :=
  (w957514.w303427 1 1 e om i μ).2

private lemma w809493 (h : w464998 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    w356057 e om i μ ≤ w218785 t lam e om i μ := by
  rw [← NNReal.coe_le_coe, w552703, w756224]
  exact (w579144.w213000 (w957514.w221917 h hμ) i).1

private lemma w596651 (h : w464998 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ((w218785 t lam e om i μ - w356057 e om i μ : ℝ≥0) : ℝ) =
      w579144.w034423 e (w957514.v599770 t μ) (w957514.w353116 lam μ) (w957514.v519385 om μ) i - w579144.w397505 e (w957514.v519385 om μ) i := by
  rw [NNReal.coe_sub (w809493 h i hμ), w552703, w756224]

private lemma w004789 (h : w464998 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (w161457 t lam e om n i μ : ℝ) = w579144.v918804 e (w957514.v599770 t μ) (w957514.w353116 lam μ) (w957514.v519385 om μ) i := by
  obtain ⟨hp, hq, -⟩ := w957514.w720946 h hμ i
  have hle := (w579144.w371635 (w957514.w221917 h hμ) i).2.1
  unfold w161457
  rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe, hp, hq]; exact hle), hp, hq]
  unfold w579144.p
  ring

private lemma w319498 (h : w464998 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (w609171 t lam e om n i μ : ℝ) = lam * (w579144.v918804 e (w957514.v599770 t μ) (w957514.w353116 lam μ) (w957514.v519385 om μ) i +
      w579144.w034423 e (w957514.v599770 t μ) (w957514.w353116 lam μ) (w957514.v519385 om μ) i - w579144.w397505 e (w957514.v519385 om μ) i) := by
  unfold w609171
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (w885716 h).le,
    NNReal.coe_sub ((w809493 h i hμ).trans le_add_self), NNReal.coe_add, w004789 h i hμ, w552703, w756224]

theorem w094703 (h : w464998 t lam e S k i₀ n om) :
    w849085 n (w074798 t om n) ∧ w849085 n (w410798 t om) ∧ w849085 n (w551851 om n) ∧ w849085 n (w466947 t lam e om n) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := h.w321324
  have w660186 := w525904 h
  obtain ⟨-, -, -, ⟨w106705, ⟨w418024, hBA⟩, hAa, -⟩⟩ := w957514.w431054 h
  refine ⟨⟨fun m => ?_, ⟨t.toNNReal * (B + 1), fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨t.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨B + 1, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨w418024, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩⟩
  · have := hm m; unfold w074798; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [w074798]; split_ifs <;> first | exact bot_le | (have := hB m μ; gcongr)
  · simp only [w074798]; split_ifs <;> first | omega | exact bot_le | (have := ha m μ; gcongr)
  · funext μ; simp only [w074798, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have := hm m; unfold w410798; fun_prop
  · have := hB m μ; dsimp only [w410798]; gcongr
  · have := ha m μ; dsimp only [w410798]; gcongr
  · funext μ; simp [w410798, hz m (w660186.trans hnm)]
  · have := hm m; unfold w551851; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [w551851]; split_ifs <;> first | exact bot_le | (have := hB m μ; gcongr)
  · simp only [w551851]; split_ifs <;> first | omega | exact bot_le | (have := ha m μ; gcongr)
  · funext μ; simp only [w551851, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have := w106705 m; unfold w466947; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [w466947]; split_ifs <;> first | exact bot_le | exact hBA m μ
  · simp only [w466947]; split_ifs <;> first | omega | exact bot_le | exact hAa m μ
  · funext μ; simp only [w466947, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)

theorem v388482 (hw : w356041) (h : w464998 t lam e S k i₀ n om) :
    (k : ℝ) * (v376252 p n (fun i μ => w074798 t om n i μ + w410798 t om i μ) (w356057 e om) +
        ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (fun μ => w410798 t om i μ + w687699 t μ))
          (w883580.v036057 p (fun μ => w218785 t lam e om i μ - w356057 e om i μ))) -
      ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (fun μ => w218785 t lam e om i μ - w356057 e om i μ)) (w883580.v036057 p w008687) -
      lam * w579144.w456816 e * (v296260 p n (w218785 t lam e om) + v296260 p n (w356057 e om)) =
    lam * (v376252 p n (w218785 t lam e om) (w218785 t lam e om) + v376252 p n (w356057 e om) (w356057 e om)) := by
  obtain ⟨hA, hC, -, -⟩ := w094703 h
  obtain ⟨hbx, hby⟩ : w849085 n (w218785 t lam e om) ∧ w849085 n (w356057 e om) := w957514.w028869 h
  have w884470 := fun i => (w701186.w321324 hbx i).w221899 (p := p)
  have w298395 := fun i => (w701186.w321324 hby i).w221899 (p := p)
  have w346034 := fun i => ((w701186.w321324 hA i).add (w701186.w321324 hC i)).w221899 (p := p)
  have w406375 : ∀ i, w989057 (fun μ => (w883580.v036057 p (fun μ => w410798 t om i μ + w687699 t μ) μ : ℝ)) :=
    fun i => ((w701186.w321324 hC i).add (w701186.w687699 t)).w221899
  have w490702 := fun i => ((w701186.w321324 hbx i).v121055 (w701186.w321324 hby i)).w221899 (p := p)
  unfold v376252
  rw [w530851 w346034 w298395, w530851 w406375 w490702, w530851 w490702 (fun _ => w789599 hw), w948958 w884470, w948958 w298395,
    w530851 w884470 w884470, w530851 w298395 w298395, w966547 (w568498 w346034 w298395) (w568498 w406375 w490702), v817523 p (k : ℝ),
    w966547 (w572976 w884470) (w572976 w298395), v817523 p (lam * w579144.w456816 e),
    w146599 (((w568498 w346034 w298395).add (w568498 w406375 w490702)).v305283 _) (w568498 w490702 (fun _ => w789599 hw)),
    w146599 ((((w568498 w346034 w298395).add (w568498 w406375 w490702)).v305283 _).v121055 (w568498 w490702 (fun _ => w789599 hw)))
      (((w572976 w884470).add (w572976 w298395)).v305283 _),
    w966547 (w568498 w884470 w884470) (w568498 w298395 w298395), v817523 p lam]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  by_cases hμ : μ ∈ w357961.w560388.v383305 p
  · have h0 := w639054 hw hμ
    have hs := w579144.w827391 (w957514.w221917 h h0)
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hs
    simp only [w883580.v036057, Set.indicator_of_mem hμ]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← mul_zero lam, ← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [NNReal.coe_add]
    rw [w596651 h i h0, w115533 h hi', w403098 h, w670829 h h0, w195712 h0, w552703, w756224]
    have w159613 := w377224 h h0
    have hph := w997507 h h0
    have hl := h.w193262
    generalize w579144.w034423 e (w957514.v599770 t μ) (w957514.w353116 lam μ) (w957514.v519385 om μ) i = X
    generalize w579144.w397505 e (w957514.v519385 om μ) i = Y
    generalize w957514.v599770 t μ = A at w159613 ⊢
    generalize w957514.w353116 lam μ = F at hph ⊢
    generalize w957514.v519385 om μ i = W
    generalize min μ t = m at w159613 ⊢
    linear_combination (-((2 * W + 1) * Y + W * (X - Y) + A * (X - Y))) * hl - ((k : ℝ) * (X - Y)) * w159613 +
      (X - Y) * hph
  · simp [w883580.v036057, hμ]

theorem w617739 (hw : w356041) (h : w464998 t lam e S k i₀ n om) :
    w744351 p t lam e om n (w466947 t lam e om n) (v799669 t lam e om n) - w744351 p t lam e om n (w551851 om n) om =
      v376252 p n (pS t lam e om n) (pS t lam e om n) + v376252 p n (w571447 t lam e om n) (w571447 t lam e om n) ∧
    v376252 p n (pS t lam e om n) (pS t lam e om n) = w521941 p n (v799669 t lam e om n) om ∧
    v376252 p n (w571447 t lam e om n) (w571447 t lam e om n) = w521941 p n (w466947 t lam e om n) (w551851 om n) := by
  obtain ⟨hp, hq, -, -⟩ := w957514.w585337 h
  obtain ⟨-, -, hc, -⟩ := w957514.w431054 h
  obtain ⟨-, -, hO, hA⟩ := w094703 h
  have hT : ∀ i, w989057 (fun μ => (w883580.v036057 p (w161457 t lam e om n i) μ : ℝ)) := fun i =>
    (w701186.v121055 (w701186.w321324 hp i) (w701186.w321324 hq i)).w221899
  have w858668 := fun i => (w701186.w321324 hp i).w221899 (p := p)
  have bQ := fun i => (w701186.w321324 hq i).w221899 (p := p)
  have w932599 := fun i => (w701186.w321324 hc i).w221899 (p := p)
  have w188202 := fun i => (w701186.w321324 h.w321324 i).w221899 (p := p)
  have w427540 := fun i => (w701186.w321324 hA i).w221899 (p := p)
  have w635820 := fun i => (w701186.w321324 hO i).w221899 (p := p)
  have w346034 := fun i => ((w701186.w321324 hA i).add (w701186.w321324 hc i)).w221899 (p := p)
  have w899605 := fun i => ((w701186.w321324 hO i).add (w701186.w321324 h.w321324 i)).w221899 (p := p)
  refine ⟨?_, ?_, ?_⟩
  · unfold w744351 v376252
    rw [w530851 w346034 bQ, w530851 w932599 hT, w530851 w899605 bQ, w530851 w188202 hT, w530851 w858668 w858668, w530851 bQ bQ,
      w966547 (w568498 w346034 bQ) (w568498 w932599 hT), w966547 (w568498 w899605 bQ) (w568498 w188202 hT), w966547 (w568498 w858668 w858668) (w568498 bQ bQ),
      w146599 ((w568498 w346034 bQ).add (w568498 w932599 hT)) ((w568498 w899605 bQ).add (w568498 w188202 hT))]
    refine integral_congr_ae (ae_of_all _ fun μ => ?_)
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ w357961.w560388.v383305 p
    · have h0 := w639054 hw hμ
      obtain ⟨hp', hq', hx, -⟩ := w957514.w720946 h h0 i
      obtain ⟨-, -, -, -, hc'⟩ := hx hi'
      simp only [w883580.v036057, Set.indicator_of_mem hμ, NNReal.coe_add]
      rw [w529770 h hi' h0, hc', hq', hp', w004789 h i h0, w304811 hi']
      unfold w579144.a' w579144.c' w579144.p; rw [show w957514.v519385 om μ i = (om i μ : ℝ) from rfl]; ring
    · simp [w883580.v036057, hμ]
  · unfold v376252
    rw [w530851 w858668 w858668, w340670 w932599 w188202]
    refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ w357961.w560388.v383305 p
    · have h0 := w639054 hw hμ
      obtain ⟨hp', -, hx, -⟩ := w957514.w720946 h h0 i
      obtain ⟨-, -, -, -, hc'⟩ := hx hi'
      simp only [w883580.v036057, Set.indicator_of_mem hμ]
      rw [hc', hp']
      unfold w579144.c'; rw [show w957514.v519385 om μ i = (om i μ : ℝ) from rfl]; ring
    · simp [w883580.v036057, hμ]
  · unfold v376252
    rw [w530851 bQ bQ, w340670 w427540 w635820]
    refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ w357961.w560388.v383305 p
    · have h0 := w639054 hw hμ
      obtain ⟨-, hq', -, -⟩ := w957514.w720946 h h0 i
      simp only [w883580.v036057, Set.indicator_of_mem hμ]
      rw [w529770 h hi' h0, hq', w304811 hi']
      unfold w579144.a'; ring
    · simp [w883580.v036057, hμ]

theorem w338348 (hw : w356041) (h : w464998 t lam e S k i₀ n om) :
    ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (w687699 t)) (w883580.v036057 p (w161457 t lam e om n i)) =
      ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (w161457 t lam e om n i)) (w883580.v036057 p w008687) := by
  obtain ⟨hp, hq, -, -⟩ := w957514.w585337 h
  have hT : ∀ i, w989057 (fun μ => (w883580.v036057 p (w161457 t lam e om n i) μ : ℝ)) := fun i =>
    (w701186.v121055 (w701186.w321324 hp i) (w701186.w321324 hq i)).w221899
  rw [w530851 (fun _ => w948973 t) hT, w530851 hT (fun _ => w789599 hw)]
  refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i _ => ?_)
  by_cases hμ : μ ∈ w357961.w560388.v383305 p
  · have h0 := w639054 hw hμ
    simp only [w883580.v036057, Set.indicator_of_mem hμ]
    rw [w670829 h h0, w195712 h0, mul_comm]
    rcases (NNReal.coe_nonneg (w161457 t lam e om n i μ)).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul, zero_mul]
    · have h2 := w579144.w266981 (w957514.w221917 h h0) i
      rw [w004789 h i h0] at h1
      have h3 := w377224 h h0
      have ht := h.w162176
      have h4 : min μ t < t := by rw [← h3]; nlinarith
      rw [min_eq_left ((min_lt_iff.1 h4).resolve_right (lt_irrefl t)).le]
  · simp [w883580.v036057, hμ]

theorem w734303 (hw : w356041) (h : w464998 t lam e S k i₀ n om) :
    (k : ℝ) * t * (v376252 p n (fun i μ => w970840 t lam e om n i μ + w302485 t lam e om n i μ) (w571447 t lam e om n) +
        ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (w970840 t lam e om n i)) (w883580.v036057 p (w161457 t lam e om n i))) -
      ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (w161457 t lam e om n i)) (w883580.v036057 p w008687) =
    lam * (v376252 p n (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ) (pS t lam e om n) +
      v376252 p n (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ) (w571447 t lam e om n)) := by
  obtain ⟨hp, hq, hx, hy⟩ := w957514.w585337 h
  obtain ⟨hbx, hby⟩ : w849085 n (w218785 t lam e om) ∧ w849085 n (w356057 e om) := w957514.w028869 h
  have hT : ∀ i, w989057 (fun μ => (w883580.v036057 p (w161457 t lam e om n i) μ : ℝ)) := fun i =>
    (w701186.v121055 (w701186.w321324 hp i) (w701186.w321324 hq i)).w221899
  have w858668 := fun i => (w701186.w321324 hp i).w221899 (p := p)
  have bQ := fun i => (w701186.w321324 hq i).w221899 (p := p)
  have w034423 := fun i => (w701186.w321324 hx i).w221899 (p := p)
  have w155856 := fun i => ((w701186.w321324 hx i).add (w701186.w321324 hy i)).w221899 (p := p)
  have w405376 := fun i => ((w701186.w321324 hp i).add (w701186.w321324 hbx i)).w221899 (p := p)
  have w838930 := fun i => ((w701186.w321324 hq i).add (w701186.w321324 hby i)).w221899 (p := p)
  unfold v376252
  rw [w530851 w155856 bQ, w530851 w034423 hT, w530851 hT (fun _ => w789599 hw), w530851 w405376 w858668, w530851 w838930 bQ,
    w966547 (w568498 w155856 bQ) (w568498 w034423 hT), w966547 (w568498 w405376 w858668) (w568498 w838930 bQ), v817523 p ((k : ℝ) * t), v817523 p lam,
    w146599 (((w568498 w155856 bQ).add (w568498 w034423 hT)).v305283 _) (w568498 hT (fun _ => w789599 hw))]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hμ : μ ∈ w357961.w560388.v383305 p
  · have h0 := w639054 hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := w957514.w720946 h h0 i
    obtain ⟨w912682, w364623, -, -, -⟩ := hxy hi'
    simp only [w883580.v036057, Set.indicator_of_mem hμ, NNReal.coe_add]
    have hτ := NNReal.coe_nonneg (w161457 t lam e om n i μ)
    rw [w912682, w364623, hq', hp', w004789 h i h0, w195712 h0, w552703, w756224]
    rw [w004789 h i h0] at hτ
    have hk : w579144.v918804 e (w957514.v599770 t μ) (w957514.w353116 lam μ) (w957514.v519385 om μ) i *
        w579144.w927159 e (w957514.v599770 t μ) (w957514.w353116 lam μ) (w957514.v519385 om μ) i =
        w579144.v918804 e (w957514.v599770 t μ) (w957514.w353116 lam μ) (w957514.v519385 om μ) i * w957514.w353116 lam μ := by
      rcases hτ.eq_or_lt with h1 | h1
      · rw [← h1, zero_mul, zero_mul]
      · rw [(w579144.w024897 (w957514.w221917 h h0) i hi' h1).1]
    have hph := w997507 h h0
    have hl := h.w193262
    unfold w579144.w295574 w579144.w848998 w579144.p
    generalize w579144.v918804 e (w957514.v599770 t μ) (w957514.w353116 lam μ) (w957514.v519385 om μ) i = T at hk ⊢
    generalize w579144.w927159 e (w957514.v599770 t μ) (w957514.w353116 lam μ) (w957514.v519385 om μ) i = K at hk ⊢
    generalize w957514.w353116 lam μ = F at hk hph ⊢
    generalize w579144.q e (w957514.v599770 t μ) F (w957514.v519385 om μ) n i = Q
    generalize w579144.w034423 e (w957514.v599770 t μ) F (w957514.v519385 om μ) i = X
    generalize w579144.w397505 e (w957514.v519385 om μ) i = Y
    linear_combination ((k : ℝ) * t) * hk - (T * F + ((Q + T + X) * (Q + T) + (Q + Y) * Q)) * hl + T * hph
  · simp [w883580.v036057, hμ]

theorem v812545 (hw : w356041) (h : w464998 t lam e S k i₀ n om) :
    v376252 p n (fun i μ => lam.toNNReal * (w970840 t lam e om n i μ + w302485 t lam e om n i μ))
        (fun i μ => lam.toNNReal * (w970840 t lam e om n i μ + w302485 t lam e om n i μ)) / 2 +
      v376252 p n (w609171 t lam e om n) (w609171 t lam e om n) / 2 =
    lam ^ 2 * (v376252 p n (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ)
        (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ) +
      v376252 p n (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ) (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ)) := by
  obtain ⟨hp, hq, hx, hy⟩ := w957514.w585337 h
  obtain ⟨hbx, hby⟩ : w849085 n (w218785 t lam e om) ∧ w849085 n (w356057 e om) := w957514.w028869 h
  have bG : ∀ i, w989057 (fun μ => (w883580.v036057 p (w609171 t lam e om n i) μ : ℝ)) := fun i =>
    (((w701186.v121055 (w701186.w321324 hp i) (w701186.w321324 hq i)).add (w701186.w321324 hbx i)).v121055 (w701186.w321324 hby i)).v305283 _ |>.w221899
  have bL : ∀ i, w989057 (fun μ => (w883580.v036057 p
      (fun μ => lam.toNNReal * (w970840 t lam e om n i μ + w302485 t lam e om n i μ)) μ : ℝ)) :=
    fun i => (((w701186.w321324 hx i).add (w701186.w321324 hy i)).v305283 _).w221899
  have w405376 := fun i => ((w701186.w321324 hp i).add (w701186.w321324 hbx i)).w221899 (p := p)
  have w838930 := fun i => ((w701186.w321324 hq i).add (w701186.w321324 hby i)).w221899 (p := p)
  unfold v376252
  rw [w530851 bL bL, w530851 bG bG, w530851 w405376 w405376, w530851 w838930 w838930, div_eq_inv_mul, div_eq_inv_mul,
    v817523 p (2 : ℝ)⁻¹, v817523 p (2 : ℝ)⁻¹,
    w966547 ((w568498 bL bL).v305283 _) ((w568498 bG bG).v305283 _), w966547 (w568498 w405376 w405376) (w568498 w838930 w838930),
    v817523 p (lam ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hμ : μ ∈ w357961.w560388.v383305 p
  · have h0 := w639054 hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := w957514.w720946 h h0 i
    obtain ⟨w912682, w364623, -, -, -⟩ := hxy hi'
    simp only [w883580.v036057, Set.indicator_of_mem hμ, NNReal.coe_add, NNReal.coe_mul]
    rw [w319498 h i h0, w912682, w364623, hq', hp', w552703, w756224, Real.coe_toNNReal _ (w885716 h).le]
    unfold w579144.w295574 w579144.w848998 w579144.p; ring
  · simp [w883580.v036057, hμ]

end w883580.w154282
