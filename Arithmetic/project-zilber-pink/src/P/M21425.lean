module
public import P.M95462
public import P.M14013
public import P.M36440
public import P.M51629
public import P.M02280
public import P.M59085

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (w886607 : w911996 D)

def w469653 (N : Finset (OnePoint (ZMod p))) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in v383305 p,
    (1 / 2 : ℝ) * (((w975879 N (fun _ i ν => t.toNNReal * (w970840 t lam e om n i ν - w302485 t lam e om n i ν)) m μ : ℝ)) ^ 2 -
      ((w441589 N (fun _ i ν => t.toNNReal * (w970840 t lam e om n i ν - w302485 t lam e om n i ν)) m μ : ℝ)) ^ 2) ∂w099946 p

theorem w088717 {n : ℕ} (E₁ E₂ : w131897 → ZMod (p ^ n)) (w : OnePoint (ZMod p)) :
    w999350 E₁ E₂ w (w339665 E₁ E₂ w) (w734374 E₁ E₂ w) := by
  induction w using OnePoint.rec with
  | infty =>
    refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, 1, fun ω => by simp⟩
    · simp [Matrix.det_fin_two]
    · funext ω
      simp [w339665, v957874, Fin.sum_univ_two]
    · funext ω
      simp [w734374, v957874, Fin.sum_univ_two]
  | coe s =>
    refine ⟨!![1, (s.val : ZMod (p ^ n)); 0, 1], ?_, ?_, ?_, 1, fun ω => by simp⟩
    · simp [Matrix.det_fin_two]
    · funext ω
      simp [w339665, v957874, Fin.sum_univ_two]
    · funext ω
      simp [w734374, v957874, Fin.sum_univ_two]

theorem w792252 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (c : ℝ≥0) : w849085 n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem w571144 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : v376252 p n a b = v376252 p n b a := by
  unfold v376252
  exact Finset.sum_congr rfl fun i _ => w122692.w457041 fun μ _ => mul_comm _ _

theorem w492283 {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hb : w849085 n b) (hc : w849085 n c) :
    v376252 p n (fun i μ => a i μ + b i μ) c = v376252 p n a c + v376252 p n b c := by
  unfold v376252
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨w672824, w674354⟩ := ha.2.1
  obtain ⟨w808137, w287275⟩ := hb.2.1
  obtain ⟨w708367, hBc⟩ := hc.2.1
  exact w122692.w456012 (ha.1 i) ⟨w672824, fun μ => w674354 i μ⟩ (hb.1 i) ⟨w808137, fun μ => w287275 i μ⟩ (hc.1 i)
    ⟨w708367, fun μ => hBc i μ⟩

theorem w114332 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hg : Measurable g)
    (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hgf : ∀ μ ∈ v383305 p, g μ ≤ f μ) :
    w025060 p (w883580.v036057 p f) (w883580.v036057 p f) + w025060 p (w883580.v036057 p g) (w883580.v036057 p g) =
      w025060 p (w883580.v036057 p (f + g)) (w883580.v036057 p (f + g)) / 2 + w025060 p (w883580.v036057 p (f - g)) (w883580.v036057 p (f - g)) / 2 := by
  obtain ⟨w439279, hBf⟩ := hfb
  obtain ⟨w269095, hBg⟩ := hgb
  have w603763 :=
    w883580.Cone.w136054 (p := p) (hf.add hg) ⟨w439279 + w269095, fun μ => add_le_add (hBf μ) (hBg μ)⟩
  have pd := w883580.Cone.w136054 (p := p) (hf.sub hg) ⟨w439279, fun μ => tsub_le_self.trans (hBf μ)⟩
  have pf := w883580.Cone.w136054 (p := p) hf ⟨w439279, hBf⟩
  have w605533 := w883580.Cone.w136054 (p := p) hg ⟨w269095, hBg⟩
  unfold w025060
  rw [← integral_add (w883580.Cone.v817523 pf.1 pf.1) (w883580.Cone.v817523 w605533.1 w605533.1), ← integral_div, ← integral_div,
    ← integral_add ((w883580.Cone.v817523 w603763.1 w603763.1).div_const 2) ((w883580.Cone.v817523 pd.1 pd.1).div_const 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [w883580.v036057]
  by_cases hμ : μ ∈ v383305 p
  · simp only [Set.indicator_of_mem hμ, Pi.add_apply, Pi.sub_apply, NNReal.coe_add, NNReal.coe_sub (hgf μ hμ)]
    ring
  · simp [Set.indicator_of_notMem hμ]

theorem w060513 (hW : w356041) {t lam e w508236 : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : w464998 t lam e w508236 k i₀ n om)
    {w651553 w479881 : w131897 → ZMod (p ^ n)} (w943045 : w369767 (v908891 w651553 w479881)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : w137023 w886607 n w651553 w479881 t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ N) {M : ℝ} (hM : 1 ≤ M)
    (w749884 : v376252 p n (pS t lam e om n) (pS t lam e om n) + v376252 p n (w571447 t lam e om n) (w571447 t lam e om n) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (w : w250134 p W.M) (hw : w.w106031) :
    ∑ v ∈ N, (w628217.v748064 (v343061 (K := w702044 p) p v)
        (t.toNNReal • w372404 w886607 n (w970840 t lam e om n) (w302485 t lam e om n) w651553 w479881 v) w - t * w530770 T.β.η w) - w.v201174 ≤
      w225675 w ^ 2 / 2 + (1 / 2) * (lam ^ 2 * (v376252 p n (w218785 t lam e om) (w218785 t lam e om) +
        v376252 p n (w356057 e om) (w356057 e om)) + w469653 N t lam e om n + 10 * lam ^ 2 * M * ε₁) := by
  classical
  have ht := h.w162176
  have w740422 : 0 ≤ lam := by rw [h.w193262]; positivity
  have w803139 : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ w740422
  have w627094 : lam.toNNReal = (k : ℝ≥0) * t.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, w803139, Real.coe_toNNReal _ ht.le, h.w193262]
    simp
  obtain ⟨hpS, w569101, w912682, w364623⟩ := w585337 h
  have w817308 : w849085 n (w218785 t lam e om) := (w028869 h).1
  have w098717 : w849085 n (w356057 e om) := (w028869 h).2
  have hpos : ∀ μ ∈ v383305 p, 0 < μ := fun μ hμ => one_pos.trans (w150995 hW hμ).1
  have hint : ∀ i, ∀ μ ∈ v383305 p, w302485 t lam e om n i μ ≤ w970840 t lam e om n i μ ∧
      w970840 t lam e om n (i + 1) μ ≤ w302485 t lam e om n i μ := fun i μ hμ => (w903596 h i (hpos μ hμ)).2.1
  have hinv : ∀ v, Function.invFun (v343061 (K := w702044 p) p) (v343061 (K := w702044 p) p v) = v :=
    fun v => Function.leftInverse_invFun (v343061 (K := w702044 p) p).injective v
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => t.toNNReal • w372404 w886607 n (w970840 t lam e om n) (w302485 t lam e om n) w651553 w479881 v with hz
  have H := w739140 N z
  have w795580 : ∑ v ∈ N, (w628217.v748064 (v343061 (K := w702044 p) p v) (z v) w - t * w530770 T.β.η w) - w.v201174 =
      w628217.w943908 (N.map (v343061 (K := w702044 p) p)) (fun v => z (Function.invFun (v343061 (K := w702044 p) p) v)) w -
        lam * w530770 w T.β.η := by
    rw [w628217.w943908, Finset.sum_map, Finset.sum_sub_distrib, Finset.sum_const, hN, nsmul_eq_mul, w044525 T.β.η w]
    simp only [hinv]
    linear_combination (w530770 w T.β.η) * h.w193262
  rw [w795580]
  have h1 := H.le w hw
  have h2 := w000746 w (w784561 N z) (lam.toNNReal • T.β.η)
  rw [w903466.w659468, w803139] at h2
  have hd := v758105 (w784561 N z) (lam.toNNReal • T.β.η)
  rw [w889675, w903466.w659468, w803139] at hd
  have hframe : ∀ u, w999350 w651553 w479881 u (w339665 w651553 w479881 u) (w734374 w651553 w479881 u) := w088717 w651553 w479881
  have hzf : (fun v => z (Function.invFun (v343061 (K := w702044 p) p) v)) = fun v => t.toNNReal •
      (w255659 w886607 n (w970840 t lam e om n) (w339665 w651553 w479881 (Function.invFun (v343061 (K := w702044 p) p) v)) ⊞₂
        w255659 w886607 n (w302485 t lam e om n) (w734374 w651553 w479881 (Function.invFun (v343061 (K := w702044 p) p) v))) := by
    funext v
    simp only [hz]
    rw [w685585 w886607 w912682 w364623 hint w943045 (hframe _)]
  have hnew := T.w727061 N hNN hN (w339665 w651553 w479881) (w734374 w651553 w479881)
    (fun v _ => hframe v)
  have w054397 := H.le T.β.η T.β.w361703
  rw [hzf] at w054397
  rw [w044525 T.β.η] at w054397

  have ha : ∀ _v : OnePoint (ZMod p), w849085 n (t.toNNReal • w970840 t lam e om n) :=
    fun _ => w792252 w912682 _
  have hc : ∀ _v : OnePoint (ZMod p), w849085 n (t.toNNReal • w302485 t lam e om n) :=
    fun _ => w792252 w364623 _
  have hac : ∀ (_v : OnePoint (ZMod p)) i, ∀ μ ∈ v383305 p,
      (t.toNNReal • w302485 t lam e om n) i μ ≤ (t.toNNReal • w970840 t lam e om n) i μ ∧
        (t.toNNReal • w970840 t lam e om n) (i + 1) μ ≤ (t.toNNReal • w302485 t lam e om n) i μ := by
    intro _ i μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hint i μ hμ).1 (by positivity),
      mul_le_mul_of_nonneg_left (hint i μ hμ).2 (by positivity)⟩
  have w974735 := w942401 w886607 (N := N) (a := fun _ => t.toNNReal • w970840 t lam e om n)
    (c := fun _ => t.toNNReal • w302485 t lam e om n) ha hc (fun v i μ hμ => (hac v i μ hμ).1) w943045
    (Z := fun _ : w131897 => ()) (v724198.w873154 w943045.1) (y := fun _ => 0) (fun _ _ => fun g _ => w834850 g)
    OnePoint.infty
  have w833458 : (fun v => w372404 w886607 n ((fun _ => t.toNNReal • w970840 t lam e om n) v)
      ((fun _ => t.toNNReal • w302485 t lam e om n) v) w651553 w479881 v ⊞₂ (fun _ => (0 : W.M.F)) v) = z := by
    funext v
    simp only [w360789, hz]
    exact w883580.Cone.w569116.w487934 w886607 w912682 w364623 _ w943045 v
  rw [w833458, ← w336367 N z, w628217.w528274, w714229.w971349, w986523,
    ← w694056 hW ha hc hac] at w974735

  have hdiff : ((fun _ => t.toNNReal • w970840 t lam e om n) - fun _ => t.toNNReal • w302485 t lam e om n) =
      fun (_ : OnePoint (ZMod p)) i ν => t.toNNReal * w970840 t lam e om n i ν - t.toNNReal * w302485 t lam e om n i ν := by
    funext v i ν
    rfl
  have w032394 : w401640 p n N (fun _ => t.toNNReal • w970840 t lam e om n) (fun _ => t.toNNReal • w302485 t lam e om n) =
      w469653 N t lam e om n := by
    have hd' : ((fun _ => t.toNNReal • w970840 t lam e om n) - fun _ => t.toNNReal • w302485 t lam e om n) =
        fun (_ : OnePoint (ZMod p)) i ν => t.toNNReal * (w970840 t lam e om n i ν - w302485 t lam e om n i ν) := by
      rw [hdiff]
      funext v i ν
      rw [mul_tsub]
    unfold w401640 w469653
    rw [hd', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_const_mul]

  have hA := w897255 (N := N) hW ha hc hac
  have hC := w156049 (N := N) hW ha hc hac
  have hCA := w649752 (N := N) hW ha hc hac
  have hsum := w311632 (N := N) ha hc hac
  have hsub := w580019 (N := N) ha hc hac
  have w156420 : v376252 p n (w418272 N (fun _ => t.toNNReal • w970840 t lam e om n) (fun _ => t.toNNReal • w302485 t lam e om n)) (w418272 N (fun _ => t.toNNReal • w970840 t lam e om n) (fun _ => t.toNNReal • w302485 t lam e om n)) + v376252 p n (w994188 N (fun _ => t.toNNReal • w970840 t lam e om n) (fun _ => t.toNNReal • w302485 t lam e om n)) (w994188 N (fun _ => t.toNNReal • w970840 t lam e om n) (fun _ => t.toNNReal • w302485 t lam e om n)) =
      lam ^ 2 * (v376252 p n (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ)
          (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ) +
        v376252 p n (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ) (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ)) := by
    rw [← v812545 hW h]
    simp only [v376252]
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨w418024, hBA⟩ := hA.2.1
    obtain ⟨w748115, hBC⟩ := hC.2.1
    rw [w114332 (hA.1 m) ⟨w418024, fun μ => hBA m μ⟩ (hC.1 m) ⟨w748115, fun μ => hBC m μ⟩
      fun μ hμ => (hCA m μ hμ).1]
    congr 1
    · congr 1
      refine w122692.w457041 fun μ hμ => ?_
      have e1 : (w418272 N (fun _ => t.toNNReal • w970840 t lam e om n) (fun _ => t.toNNReal • w302485 t lam e om n) m + w994188 N (fun _ => t.toNNReal • w970840 t lam e om n) (fun _ => t.toNNReal • w302485 t lam e om n) m) μ = lam.toNNReal * (w970840 t lam e om n m μ + w302485 t lam e om n m μ) := by
        rw [Pi.add_apply, hsum m μ hμ]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_const, hN, nsmul_eq_mul, w627094]
        ring
      rw [e1]
    · congr 1
      refine w122692.w457041 fun μ hμ => ?_
      have e2 : (w418272 N (fun _ => t.toNNReal • w970840 t lam e om n) (fun _ => t.toNNReal • w302485 t lam e om n) m - w994188 N (fun _ => t.toNNReal • w970840 t lam e om n) (fun _ => t.toNNReal • w302485 t lam e om n) m) μ = w609171 t lam e om n m μ := by
        rw [Pi.sub_apply, hsub m μ hμ, hdiff]
        exact w040176 hW h N hN m (Finset.mem_range.1 hm) hμ
      rw [e2]
  rw [w156420, w032394] at w974735

  have hQ := w883580.Cone.w569116.w461574 w886607 hpS w569101 w943045 OnePoint.infty
  have w526626 : w225675 T.β.η ≤ ε₁ + w225675 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 OnePoint.infty) := by
    rw [← w628217.w528274 T.β.η (v343061 (K := w702044 p) p OnePoint.infty)]
    have h3 := dist_triangle (T.β.η.v892529 (v343061 (K := w702044 p) p OnePoint.infty))
      (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 OnePoint.infty) 0
    have h4 := T.β.w390840 OnePoint.infty
    show dist _ 0 ≤ ε₁ + dist _ 0
    linarith
  have hx0 := w603083 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 OnePoint.infty)
  have hy0 := w603083 T.β.η
  have w755455 : w225675 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 OnePoint.infty) ≤ M := by
    nlinarith
  have hy2 : w225675 T.β.η ^ 2 ≤ (ε₁ + w225675 (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 OnePoint.infty)) ^ 2 :=
    pow_le_pow_left₀ hy0 w526626 2
  have w508098 : w225675 T.β.η ^ 2 ≤ v376252 p n (pS t lam e om n) (pS t lam e om n) +
      v376252 p n (w571447 t lam e om n) (w571447 t lam e om n) + 3 * M * ε₁ := by
    nlinarith [mul_le_mul_of_nonneg_left w755455 hε₀, mul_le_mul_of_nonneg_left hε₁ hε₀]
  have hpb := w883580.Cone.w569116.w390647 hpS w817308
  have hqb := w883580.Cone.w569116.w390647 w569101 w098717
  have g1 : v376252 p n (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ) (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ) = v376252 p n (pS t lam e om n) (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ) +
      v376252 p n (w218785 t lam e om) (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ) :=
    w492283 (p := p) hpS w817308 hpb
  have g2 := w492283 (p := p) hpS w817308 hpS
  have w731638 := w492283 (p := p) hpS w817308 w817308
  have w969539 : v376252 p n (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ) (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ) = v376252 p n (w571447 t lam e om n) (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ) +
      v376252 p n (w356057 e om) (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ) :=
    w492283 (p := p) w569101 w098717 hqb
  have w120277 := w492283 (p := p) w569101 w098717 w569101
  have w393090 := w492283 (p := p) w569101 w098717 w098717
  have s1 := w571144 (p := p) n (pS t lam e om n) (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ)
  have s2 := w571144 (p := p) n (w218785 t lam e om) (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ)
  have w624511 := w571144 (p := p) n (pS t lam e om n) (w218785 t lam e om)
  have w886459 := w571144 (p := p) n (w571447 t lam e om n) (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ)
  have w407511 := w571144 (p := p) n (w356057 e om) (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ)
  have w215507 := w571144 (p := p) n (w571447 t lam e om n) (w356057 e om)
  have hip := hnew.trans w054397
  have w342501 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have w456038 := mul_le_mul_of_nonneg_left w508098 w342501
  have w475049 := mul_le_mul_of_nonneg_left hip (by positivity : (0 : ℝ) ≤ 2 * lam)
  have w303567 : lam ^ 2 * ε₁ ≤ lam ^ 2 * (M * ε₁) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hε₀ hM) w342501
  have w824431 : 0 ≤ lam ^ 2 * M * ε₁ := mul_nonneg (mul_nonneg w342501 (by linarith)) hε₀
  have key : v376252 p n (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ) (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ) +
      v376252 p n (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ) (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ) - 2 * (v376252 p n (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ) (pS t lam e om n) + v376252 p n (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ) (w571447 t lam e om n)) + (v376252 p n (pS t lam e om n) (pS t lam e om n) + v376252 p n (w571447 t lam e om n) (w571447 t lam e om n)) = (v376252 p n (w218785 t lam e om) (w218785 t lam e om) + v376252 p n (w356057 e om) (w356057 e om)) := by
    linarith
  have w502324 : dist (w784561 N z) (lam.toNNReal • T.β.η) ^ 2 ≤ lam ^ 2 * (v376252 p n (w218785 t lam e om) (w218785 t lam e om) +
      v376252 p n (w356057 e om) (w356057 e om)) + w469653 N t lam e om n + 10 * lam ^ 2 * M * ε₁ := by
    rw [hd]
    linear_combination w974735 + w456038 + w475049 + 2 * w303567 + 5 * w824431 + lam ^ 2 * key
  linear_combination h1 + h2 + (1 / 2 : ℝ) * sq_nonneg (w225675 w - dist (w784561 N z) (lam.toNNReal • T.β.η)) +
    (1 / 2 : ℝ) * w502324

end w883580
