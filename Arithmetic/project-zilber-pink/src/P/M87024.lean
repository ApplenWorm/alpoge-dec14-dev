module
public import P.M95462
public import P.M47574
public import P.M36440

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282 w883580.w812913

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (w886607 : w911996 D)


theorem w908323 (hw : w356041) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : w464998 t lam e S k i₀ n om) {w651553 w479881 : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 w651553 w479881))
    {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) :
    Nonempty (w137023 w886607 n w651553 w479881 t lam e k om N' (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) δ) := by
  classical
  have w846707 : 0 < t := h.w162176
  have hpos : ∀ μ ∈ v383305 p, 0 < μ := fun μ hμ => one_pos.trans (w150995 hw hμ).1
  have w800614 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hng : (i₀ : ℝ) + 3 ≤ n := by
    have h1 := h.w917391
    have h2 : 0 < 1 / (2 * e) := by have := h.w126749; positivity
    linarith
  have hi₀ : i₀ ≤ n := by exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith [(Nat.cast_nonneg i₀ : (0 : ℝ) ≤ i₀)] : (1 : ℝ) ≤ n)
  set tt : ℝ≥0 := t.toNNReal with w837619
  have w654578 : (tt : ℝ) = t := Real.coe_toNNReal t w846707.le
  obtain ⟨hpS, w569101, w912682, w364623⟩ := w585337 h
  obtain ⟨-, -, w234599, -⟩ := w431054 h
  obtain ⟨w817308, w098717⟩ := w028869 h
  obtain ⟨w073567, w916902, w510453, haN⟩ := w154282.w094703 h
  have hom : w849085 n om := w515749 h.w321324 hi₀
  obtain ⟨w708367, hBc⟩ := w234599.2.1
  obtain ⟨w912200, w790301⟩ := hpS.2.1
  have w782608 : ∀ μ, (w154282.w687699 t μ : ℝ) ≤ t := fun μ => by
    simp only [w154282.w687699, Real.coe_toNNReal']; exact max_le (min_le_right _ _) w846707.le
  have w272114 : ∀ μ, w154282.w687699 t μ ≤ tt := fun μ => Real.toNNReal_le_toNNReal (min_le_right _ _)
  have w051494 : ∀ μ ∈ v383305 p, (w154282.w687699 t μ : ℝ) ≤ μ := fun μ hμ => by
    simp only [w154282.w687699, Real.coe_toNNReal']; exact max_le (min_le_left _ _) (hpos μ hμ).le
  have w376754 : Measurable (w154282.w687699 t) := (measurable_id.min measurable_const).real_toNNReal
  have w789970 : ∀ μ, 0 < μ → t * w957514.v599770 t μ = min μ t := fun μ hμ => by
    simp only [w957514.v599770, w437900, max_eq_left hμ.le]
    rw [mul_min_of_nonneg _ _ w846707.le, mul_one, mul_div_cancel₀ _ w846707.ne', min_comm]
  have w191378 : ∀ μ, 0 ≤ w957514.v599770 t μ := fun μ => by
    simp only [w957514.v599770, w437900]; exact le_min zero_le_one (div_nonneg (le_max_right _ _) w846707.le)
  have hτ1 : ∀ m, ∀ μ ∈ v383305 p, ((pS t lam e om n m μ - w571447 t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    obtain ⟨hp, hq, -⟩ := w720946 h (hpos μ hμ) m
    have h1 := w579144.w266981 (w221917 h (hpos μ hμ)) m
    have h2 := w191378 μ
    have h3 : pS t lam e om n m μ ≤ w571447 t lam e om n m μ + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast; rw [hp, hq]; unfold w579144.p; linarith
    exact_mod_cast tsub_le_iff_left.2 h3
  have w079997 : ∀ m, ∀ μ ∈ v383305 p, w571447 t lam e om n m μ ≤ pS t lam e om n m μ :=
    fun m μ hμ => (w903596 h m (hpos μ hμ)).1.1
  have w423948 : ∀ m, ∀ μ ∈ v383305 p, w356057 e om m μ ≤ w218785 t lam e om m μ :=
    fun m μ hμ => (w903596 h m (hpos μ hμ)).2.2.2.1
  have hb1 : ∀ m, ∀ μ ∈ v383305 p, ((w218785 t lam e om m μ - w356057 e om m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    obtain ⟨hX, hY⟩ := w303427 t lam e om m μ
    obtain ⟨h1, h2⟩ := w579144.w024791 (w221917 h (hpos μ hμ)) m
    have h3 : w218785 t lam e om m μ ≤ w356057 e om m μ + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast
      simp only [w218785, w356057]; rw [hX, hY]; linarith
    exact_mod_cast tsub_le_iff_left.2 h3
  have w032394 : ∀ R : ℝ, R ≤ n * (t * 1 * Real.log p) →
      4 * n * (N'.card : ℝ)⁻¹ * R + δ ≤ t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) := by
    intro R hR
    have hc : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have h1 : (n : ℝ) * R ≤ t * M ^ 2 := by
      calc (n : ℝ) * R ≤ n * (n * (t * 1 * Real.log p)) := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n)
        _ = t * (n * (n * Real.log p)) := by ring
        _ ≤ t * (M * M) := mul_le_mul_of_nonneg_left
            (mul_le_mul hn hnp (mul_nonneg (Nat.cast_nonneg n) w800614) (by linarith)) w846707.le
        _ = t * M ^ 2 := by ring
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h2 : 1 ≤ t * M ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    nlinarith [mul_nonneg hc (by linarith : (0 : ℝ) ≤ t * M ^ 2), mul_le_mul_of_nonneg_right h2 hδ.le]
  have w423081 : ∀ g : ℝ, g ≤ n * (1 * 1 * Real.log p) →
      (N'.card : ℝ)⁻¹ * √(2 * g) + δ ≤ 10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ) := by
    intro g hg
    have hc : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h1 : √(2 * g) ≤ 10 * M ^ 2 := by
      calc √(2 * g) ≤ √((10 * M ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 10 * M ^ 2 := Real.sqrt_sq (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_right hM2 hδ.le]
  have w741465 : v376252 p n (pS t lam e om n - w571447 t lam e om n) (pS t lam e om n - w571447 t lam e om n) ≤
      n * (1 * 1 * Real.log p) := w751783 zero_le_one zero_le_one hτ1 hτ1
  have hgb : v376252 p n (w218785 t lam e om - w356057 e om) (w218785 t lam e om - w356057 e om) ≤
      n * (1 * 1 * Real.log p) := w751783 zero_le_one zero_le_one hb1 hb1
  let w041300 : ℕ → ℝ → ℝ≥0 := fun m μ =>
    if w571447 t lam e om n m μ < pS t lam e om n m μ then tt * (w970840 t lam e om n m μ - w302485 t lam e om n m μ) else 0
  have w983957 : ∀ m μ, w571447 t lam e om n m μ < pS t lam e om n m μ → m < n := by
    intro m μ hlt
    by_contra hm
    rw [hpS.2.2.2 m (not_lt.1 hm)] at hlt
    exact (not_lt_zero hlt)
  have w457600 : ∀ m, ∀ μ ∈ v383305 p, (w041300 m μ : ℝ) ≤ min μ t := by
    intro m μ hμ
    have hμ0 := hpos μ hμ
    by_cases hlt : w571447 t lam e om n m μ < pS t lam e om n m μ
    · have hm := w983957 m μ hlt
      obtain ⟨hp, hq, hx, -⟩ := w720946 h hμ0 m
      obtain ⟨w394560, w432114, -⟩ := hx hm
      have hxy := (w903596 h m hμ0).2.1.1
      have hτ : 0 < w579144.v918804 e (w957514.v599770 t μ) (w957514.w353116 lam μ) (w957514.v519385 om μ) m := by
        have : (w571447 t lam e om n m μ : ℝ) < pS t lam e om n m μ := by exact_mod_cast hlt
        rw [hp, hq] at this; unfold w579144.p at this; linarith
      obtain ⟨-, hd⟩ := w579144.w024897 (w221917 h hμ0) m hm hτ
      have w107972 : (w041300 m μ : ℝ) = t * ((w970840 t lam e om n m μ : ℝ) - w302485 t lam e om n m μ) := by
        simp only [w041300, hlt, ↓reduceIte]; push_cast [NNReal.coe_sub hxy, w654578]; ring
      rw [w107972, ← w789970 μ hμ0, w394560, w432114]
      unfold w579144.d at hd
      exact mul_le_mul_of_nonneg_left hd w846707.le
    · simp only [w041300, hlt, ↓reduceIte, NNReal.coe_zero]; exact le_min hμ0.le w846707.le
  have w971802 : ∀ m, Measurable (w041300 m) := fun m =>
    Measurable.ite (measurableSet_lt (w569101.1 m) (hpS.1 m))
      (measurable_const.mul ((w912682.1 m).sub (w364623.1 m))) measurable_const
  let w309507 : Bool → ℕ → ℝ → ℝ≥0 := fun j => bif j then tt • w466947 t lam e om n else tt • w970840 t lam e om n
  let w175595 : Bool → ℕ → ℝ → ℝ≥0 := fun j => bif j then tt • v799669 t lam e om n else tt • w302485 t lam e om n
  let w492949 : Bool → ℕ → ℝ → ℝ≥0 := fun j m => bif j then w154282.w687699 t else w041300 m
  have w888399 : ∀ j m, ∀ μ ∈ v383305 p, w571447 t lam e om n m μ < pS t lam e om n m μ →
      w175595 j m μ + w492949 j m μ ≤ w309507 j m μ := by
    intro j m μ hμ hlt
    have hμ0 := hpos μ hμ
    have hm := w983957 m μ hlt
    cases j
    · show tt * w302485 t lam e om n m μ + w041300 m μ ≤ tt * w970840 t lam e om n m μ
      have hxy := (w903596 h m hμ0).2.1.1
      simp only [w041300, hlt, ↓reduceIte]
      rw [← mul_add, add_tsub_cancel_of_le hxy]
    · show tt * v799669 t lam e om n m μ + w154282.w687699 t μ ≤ tt * w466947 t lam e om n m μ
      obtain ⟨-, -, hx, ha⟩ := w720946 h hμ0 m
      have hc := (hx hm).2.2.2.2
      have haS := ha hm.le
      have hτ := w579144.w266981 (w221917 h hμ0) m
      have w854456 : w466947 t lam e om n m μ = w536034 t lam e om n m μ := by simp [w466947, hm]
      have hr : (w154282.w687699 t μ : ℝ) = min μ t := by
        simp only [w154282.w687699, Real.coe_toNNReal']; exact max_eq_left (le_min hμ0.le w846707.le)
      rw [← NNReal.coe_le_coe]; push_cast
      rw [w854456, w654578, hc, haS, hr, ← w789970 μ hμ0]
      have := mul_le_mul_of_nonneg_left hτ w846707.le
      simp only [w579144.a', w579144.c', w579144.p]
      nlinarith
  have w892186 : ∀ j, (∃ t0 : ℝ≥0, ∀ m, ∀ μ ∈ v383305 p, w492949 j m μ ≤ t0 ∧ t0 ≤ w309507 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ v383305 p, w175595 j m μ ≤ w309507 j m μ ∧ w309507 j (m + 1) μ ≤ w175595 j m μ := by
    intro j
    cases j
    · right
      intro m μ hμ
      have hi := (w903596 h m (hpos μ hμ)).2.1
      exact ⟨mul_le_mul_of_nonneg_left hi.1 (by positivity), mul_le_mul_of_nonneg_left hi.2 (by positivity)⟩
    · left
      refine ⟨tt, fun m μ hμ => ⟨w272114 μ, ?_⟩⟩
      show tt ≤ tt * w466947 t lam e om n (n - 1) μ
      have hμ0 := hpos μ hμ
      have hlt : n - 1 < n := by omega
      obtain ⟨hp, hq, -, ha⟩ := w720946 h hμ0 (n - 1)
      have w190203 := (w579144.w371635 (w221917 h hμ0) (n - 1)).1
      have h1 : 1 ≤ w466947 t lam e om n (n - 1) μ := by
        have w854456 : w466947 t lam e om n (n - 1) μ = w536034 t lam e om n (n - 1) μ := by simp [w466947, hlt]
        rw [w854456, ← NNReal.coe_le_coe, ha hlt.le]
        simp only [w579144.a', w957514.v519385, NNReal.coe_one]
        have := (om (n - 1) μ).2
        linarith
      exact le_mul_of_one_le_right (by positivity) h1
  obtain ⟨η₁, w554964, w424197, w885079, w842142, hpos₁, w807281, w614446, w429525⟩ :=
    w474556 w886607 hw hN' (A := pS t lam e om n) (C := w571447 t lam e om n) hpS w569101
      (fun m μ hμ => (w903596 h m (hpos μ hμ)).1) hE hδ w309507 w175595 w492949
      (fun j => by cases j; exacts [w001316 w912682 tt, w001316 haN tt])
      (fun j => by cases j; exacts [w001316 w364623 tt, w001316 w234599 tt])
      (fun j m => by
        cases j
        exacts [⟨w971802 m, fun μ hμ => (w457600 m μ hμ).trans (min_le_left _ _)⟩, ⟨w376754, w051494⟩])
      w888399 w892186
  have w165830 : ∀ (_ : Unit) m, ∀ μ ∈ v383305 p, w356057 e om m μ < w218785 t lam e om m μ →
      w410798 t om m μ + w154282.w687699 t μ ≤ w074798 t om n m μ := by
    intro _ m μ _ hlt
    have hm : m < n := by
      by_contra hm
      rw [show w218785 t lam e om m = 0 from w817308.2.2.2 m (not_lt.1 hm)] at hlt
      exact not_lt_zero hlt
    calc w410798 t om m μ + w154282.w687699 t μ ≤ tt * om m μ + tt := add_le_add le_rfl (w272114 μ)
      _ = w074798 t om n m μ := by simp [w074798, hm, mul_add, tt]
  obtain ⟨η₂, w700341, w066712, w431224, w022308, hpos₂, w491299, w190045, w497355⟩ :=
    w474556 w886607 hw hN' (A := w218785 t lam e om) (C := w356057 e om) (J := Unit) w817308 w098717
      (fun m μ hμ => (w903596 h m (hpos μ hμ)).2.2.2) hE hδ
      (fun _ => w074798 t om n) (fun _ => w410798 t om) (fun _ _ => w154282.w687699 t)
      (fun _ => w073567) (fun _ => w916902) (fun _ _ => ⟨w376754, w051494⟩) w165830
      (fun _ => Or.inl ⟨tt, fun m μ _ => ⟨w272114 μ, by
        show tt ≤ w074798 t om n (n - 1) μ
        rw [show w074798 t om n (n - 1) μ = tt * (om (n - 1) μ + 1) from by simp [w074798, (by omega : n - 1 < n), tt]]
        exact le_mul_of_one_le_right (by positivity) le_add_self⟩⟩)
  refine ⟨⟨⟨η₁, w554964, w424197, fun s => (w885079 s).trans (w423081 _ w741465), w842142, hpos₁, w807281, w614446⟩,
    ⟨η₂, w700341, w066712, fun s => (w431224 s).trans (w423081 _ hgb), w022308, hpos₂, w491299, w190045⟩, ?_, ?_, ?_⟩⟩
  · intro s hs L L' hF
    have w257914 := w483432 hE hF
    have key := w429525 {s} (Finset.disjoint_singleton_left.2 hs) (fun _ => true) (fun _ => L) (fun _ => L')
      (fun v w573381 => by rw [Finset.mem_singleton.1 w573381]; exact hF)
    simp only [Finset.map_singleton, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at key
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : v376252 p n (w309507 true + w175595 true) (w571447 t lam e om n) =
          t * v376252 p n (fun i μ => w466947 t lam e om n i μ + v799669 t lam e om n i μ) (w571447 t lam e om n) := by
        have := w792968 (p := p) n tt (w466947 t lam e om n) (v799669 t lam e om n) (w571447 t lam e om n)
        rw [w654578] at this; exact this
      have e2 : ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w175595 true m + w492949 true m))
            (w883580.v036057 p (pS t lam e om n m - w571447 t lam e om n m)) =
          t * ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (v799669 t lam e om n m)) (w883580.v036057 p (w161457 t lam e om n m)) +
            ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w154282.w687699 t)) (w883580.v036057 p (w161457 t lam e om n m)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have := w589730 (p := p) (f := tt • v799669 t lam e om n m) (g := w154282.w687699 t)
          (h := w161457 t lam e om n m) ((w234599.1 m).const_smul tt) w376754 ((hpS.1 m).sub (w569101.1 m))
          ⟨tt * w708367, fun μ => mul_le_mul_of_nonneg_left (hBc m μ) (by positivity)⟩ ⟨tt, w272114⟩
          ⟨w912200, fun μ => tsub_le_self.trans (w790301 m μ)⟩
        rw [w789969, w654578] at this; exact this
      have w694113 : ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w492949 true m))
            (w883580.v036057 p (pS t lam e om n m - w571447 t lam e om n m)) =
          ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w154282.w687699 t)) (w883580.v036057 p (w161457 t lam e om n m)) := rfl
      have w033666 : ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((pS t lam e om n m μ : ℝ) - w571447 t lam e om n m μ) * μ ∂w099946 p =
          ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w161457 t lam e om n m)) (w883580.v036057 p w008687) :=
        Finset.sum_congr rfl fun m _ => (w618145 hw (w079997 m)).symm
      have w574061 := w154282.w338348 (p := p) hw h
      have hR := w751783 (p := p) (n := n) (f := fun _ => w154282.w687699 t) (g := w161457 t lam e om n)
        w846707.le zero_le_one (fun _ μ _ => w782608 μ) hτ1
      have := w032394 _ hR
      rw [e1, e2, w694113, w033666]
      unfold w154282.w744351
      linarith
    · congr 1; funext v
      show w255659 w886607 n (tt • w466947 t lam e om n) L ⊞₂ w255659 w886607 n (tt • v799669 t lam e om n) L' =
        tt • (w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L')
      rw [w524991 w886607 haN tt (w056492 w257914), w524991 w886607 w234599 tt (w742937 w257914), w658576]
  · intro N hN hcard L L' hF
    have key := w429525 N hN (fun _ => false) L L' hF
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : v376252 p n (w309507 false + w175595 false) (w571447 t lam e om n) =
          t * v376252 p n (fun i μ => w970840 t lam e om n i μ + w302485 t lam e om n i μ) (w571447 t lam e om n) := by
        have := w792968 (p := p) n tt (w970840 t lam e om n) (w302485 t lam e om n) (w571447 t lam e om n)
        rw [w654578] at this; exact this
      have e2 : ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w175595 false m + w492949 false m))
            (w883580.v036057 p (pS t lam e om n m - w571447 t lam e om n m)) =
          t * ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w970840 t lam e om n m)) (w883580.v036057 p (w161457 t lam e om n m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [show t * w025060 p (w883580.v036057 p (w970840 t lam e om n m)) (w883580.v036057 p (w161457 t lam e om n m)) =
          w025060 p (w883580.v036057 p (tt • w970840 t lam e om n m)) (w883580.v036057 p (w161457 t lam e om n m)) by rw [w789969, w654578]]
        refine w457041 fun μ hμ => ?_
        show (tt * w302485 t lam e om n m μ + w041300 m μ) * (pS t lam e om n m μ - w571447 t lam e om n m μ) =
          (tt * w970840 t lam e om n m μ) * (pS t lam e om n m μ - w571447 t lam e om n m μ)
        by_cases hlt : w571447 t lam e om n m μ < pS t lam e om n m μ
        · have hxy := (w903596 h m (hpos μ hμ)).2.1.1
          simp only [w041300, hlt, ↓reduceIte]
          rw [← mul_add, add_tsub_cancel_of_le hxy]
        · rw [tsub_eq_zero_of_le (not_lt.1 hlt), mul_zero, mul_zero]
      have w694113 : ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w492949 false m))
            (w883580.v036057 p (pS t lam e om n m - w571447 t lam e om n m)) =
          ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w041300 m)) (w883580.v036057 p (w161457 t lam e om n m)) := rfl
      have w033666 : ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((pS t lam e om n m μ : ℝ) - w571447 t lam e om n m μ) * μ ∂w099946 p =
          ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w161457 t lam e om n m)) (w883580.v036057 p w008687) :=
        Finset.sum_congr rfl fun m _ => (w618145 hw (w079997 m)).symm
      have w574061 := w154282.w734303 (p := p) hw h
      have hR := w751783 (p := p) (n := n) (f := w041300) (g := w161457 t lam e om n) w846707.le zero_le_one
        (fun m μ hμ => (w457600 m μ hμ).trans (min_le_right _ _)) hτ1
      have w911673 := mul_le_mul_of_nonneg_left (w032394 _ hR) (Nat.cast_nonneg k)
      have h7 : lam * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) =
          k * (t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ))) := by rw [h.w193262]; ring
      rw [Finset.sum_const, hcard, nsmul_eq_mul, e1, e2, w694113, w033666]
      linarith
    · refine w449268 fun v w573381 => ?_
      have w257914 := w483432 hE (hF v w573381)
      simp only [w714229.w737623]
      show w255659 w886607 n (tt • w970840 t lam e om n) (L v) ⊞₂ w255659 w886607 n (tt • w302485 t lam e om n) (L' v) =
        tt • (w255659 w886607 n (w970840 t lam e om n) (L v) ⊞₂ w255659 w886607 n (w302485 t lam e om n) (L' v))
      rw [w524991 w886607 w912682 tt (w056492 w257914), w524991 w886607 w364623 tt (w742937 w257914), w658576]
  · intro N hN hcard L L' hF
    have key := w497355 N hN (fun _ => ()) L L' hF
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : v376252 p n (w074798 t om n + w410798 t om) (w356057 e om) =
          v376252 p n (fun i μ => w074798 t om n i μ + w410798 t om i μ) (w356057 e om) := rfl
      have e2 : ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w410798 t om m + w154282.w687699 t))
            (w883580.v036057 p (w218785 t lam e om m - w356057 e om m)) =
          ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (fun μ => w410798 t om i μ + w154282.w687699 t μ))
            (w883580.v036057 p (fun μ => w218785 t lam e om i μ - w356057 e om i μ)) :=
        Finset.sum_congr rfl fun _ _ => rfl
      have w694113 : ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w154282.w687699 t))
            (w883580.v036057 p (w218785 t lam e om m - w356057 e om m)) =
          ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (w154282.w687699 t))
            (w883580.v036057 p (fun μ => w218785 t lam e om i μ - w356057 e om i μ)) :=
        Finset.sum_congr rfl fun _ _ => rfl
      have w033666 : ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((w218785 t lam e om m μ : ℝ) - w356057 e om m μ) * μ ∂w099946 p =
          ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p (fun μ => w218785 t lam e om i μ - w356057 e om i μ))
            (w883580.v036057 p w008687) :=
        Finset.sum_congr rfl fun m _ => (w618145 hw (w423948 m)).symm
      have w574061 := w154282.v388482 (p := p) hw h
      have hR := w751783 (p := p) (n := n) (f := fun _ => w154282.w687699 t)
        (g := fun i μ => w218785 t lam e om i μ - w356057 e om i μ) w846707.le zero_le_one (fun _ μ _ => w782608 μ) hb1
      have w911673 := mul_le_mul_of_nonneg_left (w032394 _ hR) (Nat.cast_nonneg k)
      have h7 : lam * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) =
          k * (t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ))) := by rw [h.w193262]; ring
      rw [Finset.sum_const, hcard, nsmul_eq_mul, e1, e2, w694113, w033666]
      linarith
    · refine w449268 fun v w573381 => ?_
      have w257914 := w483432 hE (hF v w573381)
      simp only [w714229.w737623]
      have hA : w074798 t om n = tt • w551851 om n := by
        funext i μ
        simp only [w074798, w551851, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp [tt]
      show w255659 w886607 n (w074798 t om n) (L v) ⊞₂ w255659 w886607 n (w410798 t om) (L' v) =
        tt • (w255659 w886607 n (w551851 om n) (L v) ⊞₂ w255659 w886607 n om (L' v))
      rw [hA, show w410798 t om = tt • om from rfl, w524991 w886607 w510453 tt (w056492 w257914),
        w524991 w886607 hom tt (w742937 w257914), w658576]

end w883580
