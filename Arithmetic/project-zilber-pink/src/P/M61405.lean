module
public import P.M71284
public import P.M85265
public import P.M15985
public import P.M52367
public import P.M14197
public import P.M21323
public import P.M56598

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w957514
open w579144 w883580.w801807

def v599770 (t μ : ℝ) : ℝ := w437900 t μ

def w353116 (lam μ : ℝ) : ℝ := w367875 lam μ

def v519385 (om : ℕ → ℝ → ℝ≥0) (μ : ℝ) : ℕ → ℝ := fun j => (om j μ : ℝ)

def v512875 (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if 0 < μ then (f e (v599770 t μ) (w353116 lam μ) (v519385 om μ) i).toNNReal else 0

def pS (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  v512875 (fun e al w353116 ω => w579144.p e al w353116 ω n) t lam e om

def w571447 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  v512875 (fun e al w353116 ω => w579144.q e al w353116 ω n) t lam e om

def w970840 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  v512875 (fun e al w353116 ω => w579144.w295574 e al w353116 ω n) t lam e om

def w302485 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  v512875 (fun e al w353116 ω => w579144.w848998 e al w353116 ω n) t lam e om

def w072119 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  v512875 (fun e al w353116 ω i => if i < n then w579144.w436240 e al w353116 ω n i - 1 / 2 else 0) t lam e om

def w561584 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  v512875 (fun e al w353116 ω i => if i < n then w579144.w467756 e al w353116 ω n i - 1 / 2 else 0) t lam e om

def w536034 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  v512875 (fun e al w353116 ω i => if i ≤ n then w579144.a' e al w353116 ω n i else 0) t lam e om

def v799669 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  v512875 (fun e al w353116 ω i => if i < n then w579144.c' e al w353116 ω n i else 0) t lam e om

structure w464998 (t lam e S : ℝ) (k i₀ n : ℕ) (om : ℕ → ℝ → ℝ≥0) : Prop where
  w162176 : 0 < t
  k_pos : 1 ≤ k
  w193262 : lam = k * t
  w126749 : 0 < e
  w174030 : e ≤ 1 / 4
  w917391 : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n
  w321324 : w849085 i₀ om
  w856438 : ∀ i μ, (om i μ : ℝ) ≤ S
  w538826 : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (w610601 t lam μ) 0

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private lemma w867711 (h : w464998 t lam e S k i₀ n om) :
    (Measurable fun μ => v599770 t μ) ∧ (Measurable fun μ => w353116 lam μ) ∧
      ∀ i, Measurable fun μ => v519385 om μ i :=
  ⟨measurable_const.min ((measurable_id'.max measurable_const).div_const t),
    (measurable_id'.max measurable_const).div_const lam, fun i => (h.w321324.1 i).coe_nnreal_real⟩

private lemma w538534 (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (N : ℕ)
    (B : ℝ) (hm : ∀ i, Measurable fun μ => f e (v599770 t μ) (w353116 lam μ) (v519385 om μ) i)
    (hB : ∀ i μ, 0 < μ → f e (v599770 t μ) (w353116 lam μ) (v519385 om μ) i ≤ B)
    (hmono : ∀ i μ, 0 < μ → f e (v599770 t μ) (w353116 lam μ) (v519385 om μ) (i + 1) ≤
      max (f e (v599770 t μ) (w353116 lam μ) (v519385 om μ) i) 0)
    (hz : ∀ i μ, 0 < μ → N ≤ i → f e (v599770 t μ) (w353116 lam μ) (v519385 om μ) i ≤ 0) :
    w849085 N (v512875 f t lam e om) := by
  refine ⟨fun i => ?_, ⟨B.toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (hm i).real_toNNReal
      measurable_const
  · unfold v512875
    split_ifs with hμ
    · exact Real.toNNReal_le_toNNReal (hB i μ hμ)
    · exact bot_le
  · unfold v512875
    split_ifs with hμ
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal', Real.coe_toNNReal']
      exact max_le (hmono i μ hμ) (le_max_right _ _)
    · exact le_rfl
  · funext μ
    simp only [v512875, Pi.zero_apply]
    split_ifs with hμ
    · exact Real.toNNReal_of_nonpos (hz i μ hμ hi)
    · rfl

private lemma w298637 (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) {μ : ℝ}
    (hμ : 0 < μ) : (v512875 f t lam e om i μ : ℝ) = max (f e (v599770 t μ) (w353116 lam μ) (v519385 om μ) i) 0 := by
  simp only [v512875, if_pos hμ, Real.coe_toNNReal']

private lemma w997937 (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ B : ℝ)
    (hB0 : 0 ≤ B) (hB : 0 < μ → f e (v599770 t μ) (w353116 lam μ) (v519385 om μ) i ≤ B) :
    (v512875 f t lam e om i μ : ℝ) ≤ B := by
  unfold v512875
  split_ifs with hμ
  · rw [Real.coe_toNNReal']
    exact max_le (hB hμ) hB0
  · simpa using hB0

private lemma w885716 (h : w464998 t lam e S k i₀ n om) : 0 < lam := by
  have ht := h.w162176
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  rw [h.w193262]
  nlinarith

private lemma w476625 (h : w464998 t lam e S k i₀ n om) (μ : ℝ) : w610601 t lam μ ≤ 1 := by
  have h1 : w437900 t μ ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ w367875 lam μ := div_nonneg (le_max_right _ _) (w885716 h).le
  unfold w610601
  linarith

theorem w221917 (h : w464998 t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    w579144.v724991 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n i₀ := by
  have ht := h.w162176
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have w605702 : 0 < lam := by rw [h.w193262]; nlinarith
  refine ⟨h.w126749, h.w174030, ?_, min_le_left _ _, ?_, fun i => (om i μ).2, ?_, fun i hi => ?_,
    fun i => h.w538826 i μ, h.w917391⟩
  · exact le_min zero_le_one (div_nonneg (le_max_right _ _) ht.le)
  · exact div_pos (lt_max_of_lt_left hμ) w605702
  · exact antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.w321324.2.2.1 i μ)
  · simp [v519385, h.w321324.2.2.2 i hi]

theorem w720946 (h : w464998 t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (pS t lam e om n i μ : ℝ) = w579144.p e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n i ∧
    (w571447 t lam e om n i μ : ℝ) = w579144.q e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n i ∧
    (i < n → (w970840 t lam e om n i μ : ℝ) = w579144.w295574 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n i ∧
      (w302485 t lam e om n i μ : ℝ) = w579144.w848998 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n i ∧
      (w072119 t lam e om n i μ : ℝ) = w579144.w436240 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n i - 1 / 2 ∧
      (w561584 t lam e om n i μ : ℝ) = w579144.w467756 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n i - 1 / 2 ∧
      (v799669 t lam e om n i μ : ℝ) = w579144.c' e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n i) ∧
    (i ≤ n → (w536034 t lam e om n i μ : ℝ) = w579144.a' e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n i) := by
  have H := w221917 h hμ
  obtain ⟨w190203, hqp, -, -⟩ := w579144.w371635 H i
  have hw := H.w882158 i
  simp only [pS, w571447, w970840, w302485, w072119, w561584, v799669, w536034, w298637 _ _ _ _ _ _ hμ]
  refine ⟨max_eq_left (by linarith), max_eq_left w190203, fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨hX, hY, -, -⟩ := w579144.w711526 H i hi
    obtain ⟨w912682, w364623⟩ := w579144.w621444 H i hi
    simp only [if_pos hi]
    refine ⟨max_eq_left ?_, max_eq_left ?_, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left ?_⟩
    · rw [← w912682]
      exact le_max_right _ _
    · rw [← w364623]
      exact le_max_right _ _
    · unfold w579144.c'
      linarith
  · simp only [if_pos hi]
    refine max_eq_left ?_
    unfold w579144.a'
    linarith

theorem w585337 (h : w464998 t lam e S k i₀ n om) :
    w849085 n (pS t lam e om n) ∧ w849085 n (w571447 t lam e om n) ∧ w849085 n (w970840 t lam e om n) ∧
      w849085 n (w302485 t lam e om n) := by
  obtain ⟨hA, hP, hW⟩ := w867711 h
  have hS : ∀ μ i, v519385 om μ i ≤ S := fun μ i => h.w856438 i μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine w538534 (fun e al w353116 ω => w579144.p e al w353116 ω n) t lam e om n (S + 1 + n)
      (fun i => w953546 hA hP hW i) (fun i μ hμ => ?_)
      (fun i μ hμ => le_max_of_le_left (w163414 (w221917 h hμ) i))
      (fun i μ hμ hi => (w079760 (w221917 h hμ) hi).le)
    exact (w579144.w371635 (w221917 h hμ) i).2.2.1.trans (w615642 (w221917 h hμ) (hS μ))
  · refine w538534 (fun e al w353116 ω => w579144.q e al w353116 ω n) t lam e om n (S + 1 + n)
      (fun i => w572656 hA hP hW i) (fun i μ hμ => ?_)
      (fun i μ hμ => le_max_of_le_left (w702459 (w221917 h hμ) i))
      (fun i μ hμ hi => (w562895 (w221917 h hμ) hi).le)
    exact ((w579144.w371635 (w221917 h hμ) i).2.1.trans (w579144.w371635 (w221917 h hμ) i).2.2.1).trans
      (w615642 (w221917 h hμ) (hS μ))
  · exact w538534 (fun e al w353116 ω => w579144.w295574 e al w353116 ω n) t lam e om n (S + 1 + n)
      (fun i => w600490 hA hP hW i) (fun i μ hμ => w421974 (w221917 h hμ) (hS μ) i)
      (fun i μ hμ => w767163 (w221917 h hμ) i) (fun i μ hμ hi => (w390335 (w221917 h hμ) hi).le)
  · exact w538534 (fun e al w353116 ω => w579144.w848998 e al w353116 ω n) t lam e om n (S + 1 + n)
      (fun i => w025527 hA hP hW i) (fun i μ hμ => w725792 (w221917 h hμ) (hS μ) i)
      (fun i μ hμ => w587539 (w221917 h hμ) i) (fun i μ hμ hi => (w146883 (w221917 h hμ) hi).le)

theorem w431054 (h : w464998 t lam e S k i₀ n om) :
    w849085 n (w072119 t lam e om n) ∧ w849085 n (w561584 t lam e om n) ∧ w849085 n (v799669 t lam e om n) ∧
      w849085 (n + 1) (w536034 t lam e om n) := by
  obtain ⟨hA, hP, hW⟩ := w867711 h
  have hS : ∀ μ i, v519385 om μ i ≤ S := fun μ i => h.w856438 i μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine w538534 (fun e al w353116 ω i => if i < n then w579144.w436240 e al w353116 ω n i - 1 / 2 else 0) t lam e om n
      (S + 1 + n)
      (fun i => Measurable.ite (MeasurableSet.const _) ((w854607 hA hP hW i).sub_const _) measurable_const)
      (fun i μ hμ => w907678 (w221917 h hμ) (hS μ) i) (fun i μ hμ => w481597 (w221917 h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine w538534 (fun e al w353116 ω i => if i < n then w579144.w467756 e al w353116 ω n i - 1 / 2 else 0) t lam e om n
      (S + 1 + n)
      (fun i => Measurable.ite (MeasurableSet.const _) ((w862100 hA hP hW i).sub_const _) measurable_const)
      (fun i μ hμ => w387644 (w221917 h hμ) (hS μ) i) (fun i μ hμ => w441100 (w221917 h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine w538534 (fun e al w353116 ω i => if i < n then w579144.c' e al w353116 ω n i else 0) t lam e om n
      (S + 1 + n) (fun i => Measurable.ite (MeasurableSet.const _) (w083555 hA hP hW i) measurable_const)
      (fun i μ hμ => w133489 (w221917 h hμ) (hS μ) i) (fun i μ hμ => w735934 (w221917 h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine w538534 (fun e al w353116 ω i => if i ≤ n then w579144.a' e al w353116 ω n i else 0) t lam e om (n + 1)
      (S + 1 + n) (fun i => Measurable.ite (MeasurableSet.const _) (w539042 hA hP hW i) measurable_const)
      (fun i μ hμ => w256299 (w221917 h hμ) (hS μ) i) (fun i μ hμ => w547347 (w221917 h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i ≤ n by omega), le_refl]

theorem w028869 (h : w464998 t lam e S k i₀ n om) :
    w849085 n (w883580.w321511 (w610601 t lam) e om) ∧ w849085 n (w883580.w136937 e om) := by
  obtain ⟨hA, hP, hW⟩ := w867711 h
  have he := h.w126749
  have hn : i₀ + 3 ≤ n := w525904 (w221917 h one_pos)
  have hanti : ∀ μ, Antitone (v519385 om μ) := fun μ =>
    antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.w321324.2.2.1 i μ)
  have hz : ∀ μ i, i₀ ≤ i → v519385 om μ i = 0 := fun μ i hi => by simp [v519385, h.w321324.2.2.2 i hi]
  have hS : ∀ μ i, v519385 om μ i ≤ S := fun μ i => h.w856438 i μ
  refine ⟨⟨fun i => (w150330 hA hP hW i).real_toNNReal, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi => ?_⟩, ⟨fun i => ?_, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩⟩
  · exact Real.toNNReal_le_toNNReal (w346709 _ (w476625 h μ) he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (w546340 _ (hanti μ) i)
  · funext μ
    simp only [w883580.w321511, Pi.zero_apply]
    rw [w065137 (w := fun j => (om j μ : ℝ)) _ he (hz μ) hn hi, Real.toNNReal_zero]
  · unfold w883580.w136937 w825613.w136937
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const |>.real_toNNReal
  · exact Real.toNNReal_le_toNNReal (w623146 he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (w254047 (hanti μ) i)
  · funext μ
    simp only [w883580.w136937, Pi.zero_apply]
    rw [w891830 (w := fun j => (om j μ : ℝ)) he (hz μ) hn hi, Real.toNNReal_zero]

theorem w303427 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) :
    (w883580.w321511 (w610601 t lam) e om i μ : ℝ) = w579144.w034423 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) i ∧
      (w883580.w136937 e om i μ : ℝ) = w579144.w397505 e (v519385 om μ) i := by
  exact ⟨Real.coe_toNNReal _ (le_max_right _ _), Real.coe_toNNReal _ (le_max_right _ _)⟩

theorem w162517 (h : w464998 t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (w571447 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (w970840 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (w302485 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (w072119 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (w561584 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (w536034 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (v799669 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (w883580.w321511 (w610601 t lam) e om i μ : ℝ) ≤ S + n + 2 ∧ (w883580.w136937 e om i μ : ℝ) ≤ S + n + 2 := by
  have hS : ∀ i, v519385 om μ i ≤ S := fun i => h.w856438 i μ
  have hw0 : 0 ≤ v519385 om μ 0 := (om 0 μ).2
  have hS0 : 0 ≤ S := hw0.trans (hS 0)
  have hB0 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have w808111 : ∀ x : ℝ, x ≤ S + 1 + n → x ≤ S + n + 2 := fun x hx => by linarith
  refine ⟨w997937 (fun e al w353116 ω => w579144.p e al w353116 ω n) t lam e om i μ _ hB0 fun hμ => w808111 _
      ((w579144.w371635 (w221917 h hμ) i).2.2.1.trans (w615642 (w221917 h hμ) hS)),
    w997937 (fun e al w353116 ω => w579144.q e al w353116 ω n) t lam e om i μ _ hB0 fun hμ => w808111 _
      (((w579144.w371635 (w221917 h hμ) i).2.1.trans (w579144.w371635 (w221917 h hμ) i).2.2.1).trans
        (w615642 (w221917 h hμ) hS)),
    w997937 (fun e al w353116 ω => w579144.w295574 e al w353116 ω n) t lam e om i μ _ hB0 fun hμ => w808111 _
      (w421974 (w221917 h hμ) hS i),
    w997937 (fun e al w353116 ω => w579144.w848998 e al w353116 ω n) t lam e om i μ _ hB0 fun hμ => w808111 _
      (w725792 (w221917 h hμ) hS i),
    w997937 (fun e al w353116 ω i => if i < n then w579144.w436240 e al w353116 ω n i - 1 / 2 else 0) t lam e om i μ _ hB0
      fun hμ => w808111 _ (w907678 (w221917 h hμ) hS i),
    w997937 (fun e al w353116 ω i => if i < n then w579144.w467756 e al w353116 ω n i - 1 / 2 else 0) t lam e om i μ _ hB0
      fun hμ => w808111 _ (w387644 (w221917 h hμ) hS i),
    w997937 (fun e al w353116 ω i => if i ≤ n then w579144.a' e al w353116 ω n i else 0) t lam e om i μ _ hB0
      fun hμ => w808111 _ (w256299 (w221917 h hμ) hS i),
    w997937 (fun e al w353116 ω i => if i < n then w579144.c' e al w353116 ω n i else 0) t lam e om i μ _ hB0
      fun hμ => w808111 _ (w133489 (w221917 h hμ) hS i), ?_, ?_⟩
  · rw [(w303427 t lam e om i μ).1]
    have h1 : w579144.w034423 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) i ≤ S + 1 :=
      w346709 _ (w476625 h μ) h.w126749 hS hw0 i
    linarith
  · rw [(w303427 t lam e om i μ).2]
    have h1 : w579144.w397505 e (v519385 om μ) i ≤ S + 1 := w623146 h.w126749 hS hw0 i
    linarith

end w883580.w957514
