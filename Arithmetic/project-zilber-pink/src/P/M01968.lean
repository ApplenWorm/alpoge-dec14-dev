module
public import P.M99739
public import P.M71721
public import P.M31893
public import P.M52367
public import P.M66939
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

private theorem w800110 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  have h := w933315 x y x y'
  simpa using h

private theorem w451120 {n : ℕ} (a c : ℕ → ℝ → ℝ≥0) (w651553 w479881 : w131897 → ZMod (p ^ n)) (s : ZMod p) :
    w372404 w886607 n a c w651553 w479881 (s : OnePoint (ZMod p)) =
      w255659 w886607 n a (fun o => w651553 o + (((s.val : ℕ) : ℤ) : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 w886607 n c w479881 := by
  simp only [Int.cast_natCast]
  rfl

private theorem w070308 {n : ℕ} {I₀ : Finset v642603} {w651553 w479881 : w131897 → ZMod (p ^ n)} {w009972 ϱ : ℝ}
    (hH : w355778 w886607 n I₀ ![w651553, w479881] w009972 ϱ) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (w891735 : ∀ i μ, (a i μ : ℝ) ≤ ϱ) (w592038 : ∀ i μ, (c i μ : ℝ) ≤ ϱ) (s : ZMod p) :
    w445844 I₀ w009972 (w372404 w886607 n a c w651553 w479881 (s : OnePoint (ZMod p))) := by
  have h := hH a c ha hc w891735 w592038 ((s.val : ℕ) : ℤ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [w451120]
  exact h

private theorem w558610 {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : w464998 t lam e S k i₀ n om) :
    (fun i μ => w072119 t lam e om n i μ - e.toNNReal) = w970840 t lam e om n ∧
      (fun i μ => w561584 t lam e om n i μ - e.toNNReal) = w302485 t lam e om n := by
  obtain ⟨hu1, hu2, -, -⟩ := w431054 h
  obtain ⟨-, -, hx1, hx2⟩ := w585337 h
  have he : (e.toNNReal : ℝ) = e := Real.coe_toNNReal _ h.w126749.le
  refine ⟨funext fun i => funext fun μ => ?_, funext fun i => funext fun μ => ?_⟩
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := w720946 h hμ i
        obtain ⟨w912682, -, huX, -, -⟩ := hc hi
        have hpp := (w579144.w621444 (w221917 h hμ) i hi).1
        apply NNReal.eq
        rw [NNReal.coe_sub_def, huX, w912682, he, ← hpp]
        simp only [w579144.w456816]
        congr 1
        ring
      · have h1 : w072119 t lam e om n i μ = 0 := by simp [w072119, v512875, hμ]
        have h2 : w970840 t lam e om n i μ = 0 := by simp [w970840, v512875, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu1.2.2.2 i hi, hx1.2.2.2 i hi]
      simp
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := w720946 h hμ i
        obtain ⟨-, w364623, -, w325884, -⟩ := hc hi
        have hpp := (w579144.w621444 (w221917 h hμ) i hi).2
        apply NNReal.eq
        rw [NNReal.coe_sub_def, w325884, w364623, he, ← hpp]
        simp only [w579144.w456816]
        congr 1
        ring
      · have h1 : w561584 t lam e om n i μ = 0 := by simp [w561584, v512875, hμ]
        have h2 : w302485 t lam e om n i μ = 0 := by simp [w302485, v512875, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu2.2.2.2 i hi, hx2.2.2.2 i hi]
      simp

private theorem w572644 {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : w464998 t lam e S k i₀ n om)
    {w651553 w479881 : w131897 → ZMod (p ^ n)} (w943045 : w369767 (v908891 w651553 w479881)) (s : OnePoint (ZMod p)) :
    w080701.v036057 W e.toNNReal (w372404 w886607 n (w072119 t lam e om n) (w561584 t lam e om n) w651553 w479881 s) =
      w372404 w886607 n (w970840 t lam e om n) (w302485 t lam e om n) w651553 w479881 s := by
  obtain ⟨hu1, hu2, -, -⟩ := w431054 h
  have hc := w261455 w886607 hu1 hu2 e.toNNReal (w418397 w943045 s).1
  obtain ⟨hX, hY⟩ := w558610 h
  rw [hX, hY] at hc
  exact hc

private theorem w752094 {M x η w009972 : ℝ} (hM : 1 ≤ M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hη : 0 ≤ η)
    (w604525 : 0 ≤ w009972) (hxd : w009972 + 2 * η ≤ x) :
    √(200 * M ^ 2 * x) + 9 * w009972 + 6 * η ≤ 100 * M ^ 2 * √x := by
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hs1 : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
  have hss : √x * √x = x := Real.mul_self_sqrt hx0
  have hxs : x ≤ √x := by nlinarith
  have w646646 : 0 ≤ M := by linarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hR : √(200 * M ^ 2 * x) ≤ 15 * M * √x := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt hx0]
    nlinarith [sq_nonneg M]
  have h1 : 15 * M * √x ≤ 15 * M ^ 2 * √x := by nlinarith
  have h2 : 9 * w009972 + 6 * η ≤ 9 * (M ^ 2 * √x) := by nlinarith
  nlinarith

theorem w996897 (hw : w356041) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : w464998 t lam e S k i₀ n om) {w651553 w479881 : w131897 → ZMod (p ^ n)} (w943045 : w369767 (v908891 w651553 w479881))
    {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η w009972 ϱ : ℝ} (T : w137023 w886607 n w651553 w479881 t lam e k om N' ε₁ δ)
    (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t)
    {v : ℤ} (hs : ((v : ZMod p) : OnePoint (ZMod p)) ∉ N') {I₀ : Finset v642603} {L L' : w131897 → ℤ}
    (w558391 : w739071 W n v w651553 w479881 I₀ L L' η) (hη : 0 ≤ η) (w604525 : 0 ≤ w009972) (w527560 : w009972 + 2 * η + ε₁ ≤ 1)
    (hH : w355778 w886607 n I₀ ![w651553, w479881] w009972 ϱ) (w041845 : S + n + 2 ≤ ϱ)
    {G : Subgroup w328301} [Fintype G] (hG : ∀ g ∈ G, w205776 g (w886509 I₀) = w886509 I₀) (w : w250134 p W.M)
    (w343787 : w225675 (w851296 W (w886509 I₀)) + 1 ≤ M)
    (hpr : dist (Lift.w123375 G (w831599 (w886509 I₀) (w372404 w886607 n (w072119 t lam e om n) (w561584 t lam e om n) w651553 w479881
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • w457746 W I₀))
        (w831599 (w886509 I₀) (w831599 (w886509 I₀) (w372404 w886607 n (w072119 t lam e om n) (w561584 t lam e om n) w651553 w479881
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • w457746 W I₀)) ≤ w009972) :
    (w933820 I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((w255659 w886607 n om (fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 w886607 n om w479881) ⊞₂ w851296 W L) +
      w933820 I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((w255659 w886607 n om (fun o => w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 w886607 n om w479881) ⊞₂
          w851296 W L')) / 2 ≤
      w628217.v748064 (v343061 (K := w702044 p) p ((v : ZMod p) : OnePoint (ZMod p)))
          (t.toNNReal • w372404 w886607 n (w970840 t lam e om n) (w302485 t lam e om n) w651553 w479881 ((v : ZMod p) : OnePoint (ZMod p))) w -
        t * w530770 T.β.η w + t * w225675 w * (100 * M ^ 2 * √(w009972 + 2 * η + ε₁)) := by
  have w846707 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith)
  have he0 : (e.toNNReal : ℝ) = e := Real.coe_toNNReal _ h.w126749.le
  have hε₁ : 0 ≤ ε₁ := le_trans dist_nonneg (T.β.w390840 OnePoint.infty)
  have hw0 : 0 ≤ w225675 w := w603083 w
  have w635146 : 0 ≤ t * w225675 w := mul_nonneg (by linarith) hw0
  have w387727 : η ≤ 1 := by linarith
  have w568966 : i₀ ≤ n := by
    have w032940 : (0 : ℝ) < 1 / (2 * e) := one_div_pos.mpr (by linarith [h.w126749])
    have : (i₀ : ℝ) ≤ n := by linarith [h.w917391]
    exact_mod_cast this
  have hom : w849085 n om :=
    ⟨h.w321324.1, h.w321324.2.1, h.w321324.2.2.1, fun m hm => h.w321324.2.2.2 m (le_trans w568966 hm)⟩
  have hθ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [he0]
    linarith [h.w174030]
  have hcast : ((v + p : ℤ) : ZMod p) = (v : ZMod p) := by push_cast; simp
  have w213400 : S + n ≤ ϱ := by linarith
  have w033741 : S + n + 2 ≤ ϱ := w041845
  obtain ⟨hu1, hu2, -, -⟩ := w431054 h
  obtain ⟨-, -, hx1, hx2⟩ := w585337 h
  obtain ⟨hA, hA', w361177, w040440⟩ := w558391.w082615 w886607 hH hw h w213400 w943045
  obtain ⟨hB, hB'⟩ := w558391.w501422 w886607 hw hom w943045
  obtain ⟨hl, hl'⟩ := w558391.w252854 w886607 hw h w943045
  obtain ⟨w512847, hZ'⟩ := w558391.w666349
  obtain ⟨hN, hN'⟩ := w558391.w280655
  have w601808 := w558391.w544278 w886607 hw h w943045 hM hn hnp hSM hη
  have w911673 : 6 * η * M ^ 2 ≤ 6 * (w009972 + 2 * η) * M ^ 2 := by
    have := sq_nonneg M
    nlinarith
  have w425988 : ∀ s' : OnePoint (ZMod p), v296260 p n (pS t lam e om n) + v296260 p n (w571447 t lam e om n) -
      6 * (w009972 + 2 * η) * M ^ 2 ≤ w530770 (w851296 W (w886509 I₀)) (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') :=
    fun s' => le_trans (by linarith) (w601808 s')
  have w203289 := w202505 w651553 w479881 v
  have w392273 : w999350 w651553 w479881 ((v : ZMod p) : OnePoint (ZMod p))
      (fun o => w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o) w479881 := by
    have := w202505 w651553 w479881 (v + p)
    rwa [hcast] at this
  have w449987 : w225675 (w851296 W w558391.w719592) ≤ M := by linarith
  have w433407 : w225675 (w851296 W w558391.w040413) ≤ M := by linarith
  have w803452 : w225675 (w851296 W (w886509 I₀)) ≤ M := by linarith
  have w667592 : 0 ≤ w009972 + 2 * η := by linarith
  rw [hB] at hA
  rw [hB'] at hA'
  have r1 := w125490 w886607 hw h T hδ hM hn hnp hSM ht w667592 w527560 hs w203289 (Z := w558391.w719592) w512847 hG w hA w803452 w449987
    w425988 hθ
  have r2 := w125490 w886607 hw h T hδ hM hn hnp hSM ht w667592 w527560 hs w392273 (Z := w558391.w040413) hZ' hG w hA' w803452
    w433407 w425988 hθ
  rw [hl] at r1
  rw [hl'] at r2
  have w994276 : ∀ (θ : ℝ≥0) (u u' : W.M.F), w933820 I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u ≤
      w933820 I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u' + t * w225675 w * dist u u' := by
    intro θ u u'
    have := w356782 (I₀ := I₀) (G := G) (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal)
      (w := w) θ u u'
    rw [w846707] at this
    linarith
  have e1 := w994276 (1 / 2 + e.toNNReal)
    ((w255659 w886607 n om (fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 w886607 n om w479881) ⊞₂ w851296 W L)
    ((w255659 w886607 n om (fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 w886607 n om w479881) ⊞₂
      w851296 W (v908891 w558391.E₁ w558391.R))
  have d1 := (w800110 (w255659 w886607 n om (fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o) ⊞₂
    w255659 w886607 n om w479881) _ _).trans w558391.w305471
  rw [hB] at e1 d1
  have e2 := w994276 (1 / 2 + e.toNNReal)
    ((w255659 w886607 n om (fun o => w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 w886607 n om w479881) ⊞₂ w851296 W L')
    ((w255659 w886607 n om (fun o => w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 w886607 n om w479881) ⊞₂
      w851296 W (v908891 (fun o => w558391.E₁ o + (p : ZMod (p ^ (n + 1))) * w558391.E₂ o) w558391.R'))
  have d2 := (w800110 (w255659 w886607 n om (fun o => w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o) ⊞₂
    w255659 w886607 n om w479881) _ _).trans w558391.w040689
  rw [hB'] at e2 d2
  have m := w792357 (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG w361177 w040440
    (1 / 2 + e.toNNReal)
  rw [w558391.w678961 w886607 hw h w943045, w846707] at m
  have f := w994276 (1 / 2 + e.toNNReal)
    (w372404 w886607 n (w072119 t lam e om n) (w561584 t lam e om n) w651553 w479881 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • w851296 W (fun o => (w558391.E₁ o, w479881 o, w558391.R o, w558391.R' o)))
    (w372404 w886607 n (w072119 t lam e om n) (w561584 t lam e om n) w651553 w479881 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • w851296 W (w886509 I₀))
  have w309973 : dist (w372404 w886607 n (w072119 t lam e om n) (w561584 t lam e om n) w651553 w479881 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • w851296 W (fun o => (w558391.E₁ o, w479881 o, w558391.R o, w558391.R' o)))
      (w372404 w886607 n (w072119 t lam e om n) (w561584 t lam e om n) w651553 w479881 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • w851296 W (w886509 I₀)) ≤ η := by
    refine (w800110 _ _ _).trans ?_
    rw [w903466.v039638, dist_comm]
    have := w558391.w273388
    push_cast
    linarith [dist_nonneg (x := w851296 W (w886509 I₀)) (y := w851296 W (fun o => (w558391.E₁ o, w479881 o, w558391.R o, w558391.R' o)))]
  have hu0 := w070308 w886607 hH hu1 hu2 (fun i μ => (w162517 h i μ).2.2.2.2.1.trans w033741)
    (fun i μ => (w162517 h i μ).2.2.2.2.2.1.trans w033741) (v : ZMod p)
  have hx0 := w070308 w886607 hH hx1 hx2 (fun i μ => (w162517 h i μ).2.2.1.trans w033741)
    (fun i μ => (w162517 h i μ).2.2.2.1.trans w033741) (v : ZMod p)
  have hf := w923131 (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hu0
    e.toNNReal
  rw [w846707] at hf
  have hIP : w406324 (w372404 w886607 n (w072119 t lam e om n) (w561584 t lam e om n) w651553 w479881 ((v : ZMod p) : OnePoint (ZMod p))) :=
    (w569116.w838667 w886607 hu1 hu2 w943045 _).2.w982659 w943045.1
  have c := w197832 (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hIP hu0
    e.toNNReal (by rw [w572644 w886607 h w943045]; exact hx0) hpr
  rw [w572644 w886607 h w943045, w846707] at c
  have w032394 := w752094 hM (by linarith : 0 ≤ w009972 + 2 * η + ε₁) w527560 hη w604525 (by linarith)
  have key : t * w225675 w * √(200 * M ^ 2 * (w009972 + 2 * η + ε₁)) + 9 * (t * w225675 w * w009972) + 6 * (t * w225675 w * η) ≤
      t * w225675 w * (100 * M ^ 2 * √(w009972 + 2 * η + ε₁)) := by
    calc _ = t * w225675 w * (√(200 * M ^ 2 * (w009972 + 2 * η + ε₁)) + 9 * w009972 + 6 * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w032394 w635146
  have w282388 := mul_le_mul_of_nonneg_left d1 w635146
  have w376859 := mul_le_mul_of_nonneg_left d2 w635146
  have df' := mul_le_mul_of_nonneg_left w309973 w635146
  linarith

end w883580
