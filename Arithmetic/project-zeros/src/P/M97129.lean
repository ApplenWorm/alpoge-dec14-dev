module

public import P.M22798
public import P.M19182
public import P.M12532
public import P.M34058
public import P.M73593
public import P.M83637

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w005804 {w688360 : w816080} (hω : w688360.ω = sc.ω) (hlo : w688360.lo = sc.lo) (hY : w688360.Y = sc.Y) {m q : ℕ}
    [NeZero q] (hm : w688360.n ≤ m) (he : w688360.e ≤ sc.e / sc.T ^ 2)
    (hd : (Fintype.card w.D : ℝ) ≤ w688360.τ * sc.lo) {a : w354910 L}
    (J : w.w464112 w688360 q a) (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    dist (w.w713064 J X) (R.w293067 a q X) ≤ sc.e * sc.T ^ 2 := by
  classical
  have w206306 := w802017.w000700 ha
  obtain ⟨g, w106278, -, -⟩ := ha.2.2
  have w798550 : w.w809109 ^ 10 ≤ sc.T := w106278.2.2.2
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have hc1 : (1 : ℝ) ≤ w.w809109 := w110546.trans hdc
  have w251034 : w.w809109 ≤ sc.T := (le_self_pow₀ hc1 (by norm_num)).trans w798550
  have hT := sc.w487912
  have w743664 := sc.w935568
  have hep := sc.w126749
  have w251178 := sc.w174030
  have he0 := w688360.w126749
  have w404670 := w688360.w487912
  have w691485 := w688360.w935568
  have w086634 := w688360.w174030
  have w735590 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := w251178.trans (by rw [div_le_one w735590]; linarith)
  have w762097 : w688360.e ≤ 1 := w086634.trans (by rw [div_le_one (by linarith)]; linarith)
  have w396909 : ∀ τ : L ≃ₐ[ℚ] L, ∃ ζ : w.w223076 sc.ω τ q w688360.n (a τ) w688360.G w688360.G w688360.e w688360.τ w688360.e,
      ζ.Y = (J τ).Y := by
    intro τ
    rw [← hω]
    exact ⟨(J τ).tow223076, rfl⟩
  choose ζ hζ using w396909
  have w167635 : w.w713064 J X = w381257 Finset.univ fun τ => (ζ τ).Y X := by
    simp only [w883580.Field.v690086.w178017.w713064, hζ]
  rw [w167635]
  obtain ⟨M, w357003⟩ : ∃ M : ℝ, M = max (w688360.G / w688360.e) (sc.G / sc.e) := ⟨_, rfl⟩
  have w140021 : w688360.G / w688360.e ≤ M := w357003 ▸ le_max_left _ _
  have hM₁ : sc.G / sc.e ≤ M := w357003 ▸ le_max_right _ _
  have w373525 : w688360.G ≤ w688360.G / w688360.e := le_div_self (by linarith) he0 w762097
  have w415612 : sc.G ≤ sc.G / sc.e := le_div_self (by linarith) hep he1
  have w024934 : 100 ≤ M := by linarith
  have hΛ : M ^ 20 ≤ sc.ω.Λ := by
    rcases le_total (w688360.G / w688360.e) (sc.G / sc.e) with h | h
    · rw [w357003, max_eq_right h]; exact sc.w659948
    · rw [w357003, max_eq_left h, ← hω]; exact w688360.w659948
  have w798799 : 1 ≤ w688360.e * M ^ 3 := by
    have h1 : 1 ≤ M := by linarith
    have h2 : M ≤ M ^ 3 := le_self_pow₀ h1 (by norm_num)
    have h3 : w688360.e * (w688360.G / w688360.e) = w688360.G := by field_simp
    have h4 : w688360.e * M ≤ w688360.e * M ^ 3 := mul_le_mul_of_nonneg_left h2 he0.le
    have h5 : w688360.e * (w688360.G / w688360.e) ≤ w688360.e * M := mul_le_mul_of_nonneg_left w140021 he0.le
    linarith
  have w526117 : 1 ≤ sc.e * M := by
    have h5 : sc.e * (sc.G / sc.e) ≤ sc.e * M := mul_le_mul_of_nonneg_left hM₁ hep.le
    have h3 : sc.e * (sc.G / sc.e) = sc.G := by field_simp
    linarith
  have hcM : w.w809109 ≤ M := by linarith
  have w544008 : w688360.G ≤ M := by linarith
  have w121071 : sc.G ≤ M := by linarith
  obtain ⟨w424689, w760597⟩ := w744892.w273031 (w608293 := w688360.G) (w808137 := w688360.G) (e₁ := w688360.e) (e := sc.e) (G := sc.G)
    w110546 hdc hcM (by linarith) w544008 (by linarith) w544008 he0 w762097 w798799 hep he1 w526117 (by linarith) w121071 w024934 hΛ
    rfl rfl rfl
  have w958299 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans w251034
  have hde : (Fintype.card w.D : ℝ) * w688360.e ≤ sc.e / sc.T := by
    calc (Fintype.card w.D : ℝ) * w688360.e ≤ sc.T * (sc.e / sc.T ^ 2) := mul_le_mul w958299 he he0.le w735590.le
      _ = sc.e / sc.T := by field_simp
  have w082073 : sc.e / sc.T ≤ sc.e / 100 := div_le_div_of_nonneg_left hep.le (by norm_num) hT
  have hε : (Fintype.card w.D : ℝ) * w688360.e ≤ 1 / 20 := by linarith
  have hτ : (Fintype.card w.D : ℝ) / sc.lo ≤ w688360.τ := by
    rw [div_le_iff₀ (by linarith)]; exact hd
  have w359813 := w802017.w706478 R hc ha hq hm hX (fun τ => (ζ τ).Y X)
    (fun τ => ((ζ τ).w252960 X hX).v463997) (fun τ => (ζ τ).approx X hX) (fun τ => (ζ τ).names X hX)
    (fun τ => (J τ).w321324) (by linarith) (by linarith) he0 w762097 he0.le he0.le hε hτ rfl rfl rfl w424689 w760597
  have w944431 : (14 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have w465636 := mul_le_mul_of_nonneg_left w944431 hep.le
  linarith

theorem w580808 {m q n : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m q)
    (hn : n ≤ m) {w608293 w808137 e₁ τ₁ ε₁ : ℝ} (J : ∀ τ : L ≃ₐ[ℚ] L, w.w223076 sc.ω τ q n (a τ) w608293 w808137 e₁ τ₁ ε₁)
    (hst : ∀ τ, w849085 n (a τ)) (he₁ : e₁ ≤ 1)
    (hR : w608293 ≤ sc.G) (w287275 : w808137 ≤ sc.G) (hε : ε₁ ≤ 1 / (20 * Fintype.card w.D)) {X : w131897 → w778835 w.D q}
    (hX : w369767 X)
    (w441161 : ∀ P ∈ sc.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : w131897 → ZMod ((P : ℕ) ^ n), w.w625872 P n τ₁ E (w.w623945 τ X)) :
    dist (w381257 Finset.univ fun τ => (J τ).Y X) (R.w293067 a q X) ≤
      Fintype.card w.D * (1000 * e₁ + 1000 * w176568 (2 * τ₁) sc.T) + sc.e * sc.T ^ 2 := by
  classical
  have w206306 := w802017.w000700 ha
  have w060693 := w802017.w174752 hc ha
  obtain ⟨g, w106278, -, w408410⟩ := ha.2.2
  have w798550 : w.w809109 ^ 10 ≤ sc.T := w106278.2.2.2
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := by linarith
  have w994962 : (Fintype.card w.D : ℝ) ≠ 0 := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have hc1 : (1 : ℝ) ≤ w.w809109 := w110546.trans hdc
  have w251034 : w.w809109 ≤ sc.T := (le_self_pow₀ hc1 (by norm_num)).trans w798550
  have hT := sc.w487912
  have w743664 := sc.w935568
  have hep := sc.w126749
  have w251178 := sc.w174030
  have w735590 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := w251178.trans (by rw [div_le_one w735590]; linarith)
  have w958299 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans w251034
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.w654244]; norm_num : ∑ P ∈ sc.ω.S, sc.ω.w P ≠ 0)
  have w551961 : 0 ≤ τ₁ := by
    obtain ⟨E, hE⟩ := w441161 P₀ hP₀ 1
    exact le_trans (by exact MeasureTheory.measureReal_nonneg) hE.2
  have he0 : 0 ≤ e₁ := by
    by_contra h
    push_neg at h
    obtain ⟨y, -, hy⟩ := (J 1).approx X hX
    linarith [dist_nonneg (x := y) (y := (J 1).Y X)]
  have w828013 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have w213196 : 0 < sc.e / sc.T ^ 3 := by positivity
  have w157730 : sc.e / sc.T ^ 3 ≤ sc.e / sc.T := div_le_div_of_nonneg_left hep.le w735590 w828013
  have w526515 : sc.e / sc.T ≤ 1 / 100 := by
    rw [div_le_iff₀ w735590]; linarith only [he1, hT]
  obtain ⟨eA, w315143⟩ : ∃ eA : ℝ, eA = max e₁ (sc.e / sc.T ^ 3) := ⟨_, rfl⟩
  have w376931 : 0 < eA := w315143 ▸ lt_max_of_lt_right w213196
  have w680136 : eA ≤ 1 := w315143 ▸ max_le he₁ (by linarith)
  have w520230 : e₁ ≤ eA := w315143 ▸ le_max_left _ _
  have w538469 : sc.e / sc.T ^ 3 ≤ eA := w315143 ▸ le_max_right _ _
  have w999625 : eA ≤ e₁ + sc.e / sc.T ^ 3 := w315143 ▸ max_le (by linarith) (by linarith)
  have w851128 : (Fintype.card w.D : ℝ) * max ε₁ 0 ≤ 1 / 20 := by
    rcases le_total ε₁ 0 with h | h
    · rw [max_eq_right h]; norm_num
    · rw [max_eq_left h]
      have h2 := mul_le_mul_of_nonneg_left hε w579870
      have h3 : (Fintype.card w.D : ℝ) * (1 / (20 * Fintype.card w.D)) = 1 / 20 := by
        field_simp
      linarith
  have hu0 : 0 ≤ sc.e / sc.T := by positivity
  have w265392 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hu0 w526515 4
  have hu2 : (sc.e / sc.T) ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hu0 w526515 2
  have w472331 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (sc.e / sc.T) ^ 4 → w176568 x sc.T ≤ 3 * (sc.e / sc.T) := by
    intro x hx0 hx
    refine w883580.w101608 hx0 hu0 (by linarith) hx
      (w883580.w067379 hx0 w735590.le ?_)
    have key : (sc.e / sc.T) ^ 4 * sc.T ^ 2 = (sc.e / sc.T) ^ 2 * sc.e ^ 2 := by
      field_simp
    have w441559 : sc.e ^ 2 ≤ 1 := pow_le_one₀ hep.le he1
    have h1 := mul_le_mul_of_nonneg_right hx (sq_nonneg sc.T)
    calc x * sc.T ^ 2 ≤ 2 * (sc.e / sc.T) ^ 4 * sc.T ^ 2 := h1
      _ = 2 * ((sc.e / sc.T) ^ 2 * sc.e ^ 2) := by rw [mul_assoc, key]
      _ ≤ 2 * ((1 / 100) ^ 2 * 1) := by gcongr
      _ ≤ 1 := by norm_num
  have w971163 : 0 < sc.lo := by linarith
  obtain ⟨τ', w240417, hτ', w083955, heN, hnm⟩ : ∃ τ' w240417 : ℝ, (Fintype.card w.D : ℝ) / sc.lo ≤ τ' ∧ 0 ≤ w240417 ∧
      w240417 ≤ eA + 12 * (sc.e / sc.T) ∧
      ∀ τ, w.w851305 sc.ω n (a τ) τ X ((J τ).Y X) w240417 τ' (max ε₁ 0) := by
    rcases le_or_gt ((Fintype.card w.D : ℝ) / sc.lo) τ₁ with hA | hB
    · have hnA : ∀ τ, w.w851305 sc.ω n (a τ) τ X ((J τ).Y X) eA τ₁ (max ε₁ 0) := fun τ =>
        w883580.Field.v690086.w178017.w851305.mono w ((J τ).names X hX) w520230 le_rfl (le_max_left _ _)
      exact ⟨τ₁, eA, hA, w376931.le, by linarith, hnA⟩
    · have w487927 : 0 ≤ (Fintype.card w.D : ℝ) / sc.lo := by positivity
      have w239805 := sc.w840497
      have hx0 : 0 ≤ τ₁ + (Fintype.card w.D : ℝ) / sc.lo :=    by linarith
      have hx : τ₁ + (Fintype.card w.D : ℝ) / sc.lo ≤ 2 * (sc.e / sc.T) ^ 4 := by linarith
      have hf := w472331 _ hx0 hx
      have w029106 : 0 ≤ w176568 (τ₁ + (Fintype.card w.D : ℝ) / sc.lo) sc.T := by unfold w176568; positivity
      have hs : τ₁ + (Fintype.card w.D : ℝ) / sc.lo ≤ 1 / 2    := by linarith
      have w536135 : ∀ P ∈ sc.ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := by
        intro P hP
        have w768970 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
        have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
        have hl := Real.log_le_log (by linarith) w768970
        have w308160 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
        have hnn : (n : ℝ) ≤ sc.n := by exact_mod_cast hn.trans ha.2.1
        have hnl := sc.w746105
        linarith only [mul_le_mul_of_nonneg_right hnn w308160,
          mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) sc.n), hnl]
      refine ⟨(Fintype.card w.D : ℝ) / sc.lo,
        eA + 4 * w176568 (τ₁ + (Fintype.card w.D : ℝ) / sc.lo) sc.T, le_rfl, by positivity,
        by linarith only [hf],
        fun τ => ?_⟩
      have hW := w883580.Field.v690086.w178017.w851305.w124723 w (hst τ) (w408410 τ).2.2 ((J τ).names X hX) (fun P hP => w441161 P hP τ) w536135 hs
      exact w883580.Field.v690086.w178017.w851305.mono w hW (by linarith) le_rfl (le_max_left _ _)
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨M, w357003⟩ : ∃ M : ℝ, M = sc.G / sc.e := ⟨_, rfl⟩
  have w415612 : sc.G ≤ M := w357003 ▸ le_div_self (by linarith) hep he1
  have w024934 : 100 ≤ M := by linarith
  have hΛ : M ^ 20 ≤ sc.ω.Λ := w357003 ▸ sc.w659948
  have w526117 : 1 ≤ sc.e * M := by
    have h3 : sc.e * (sc.G / sc.e) = sc.G := by field_simp
    rw [w357003, h3]; exact w417284
  have w358242 : 1 ≤ eA * M ^ 3 := by
    have w463283 : sc.T / sc.e ≤ M := w357003 ▸ div_le_div_of_nonneg_right w743664 hep.le
    have h1 : (sc.T / sc.e) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) w463283 3
    have h2 : sc.e / sc.T ^ 3 * (sc.T / sc.e) ^ 3 = 1 / sc.e ^ 2 := by
      field_simp
    have h3 : 1 ≤ 1 / sc.e ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := pow_le_one₀ (n := 2) hep.le he1
      linarith only [this]
    calc (1 : ℝ) ≤ sc.e / sc.T ^ 3 * (sc.T / sc.e) ^ 3 := by rw [h2]; exact h3
      _ ≤ sc.e / sc.T ^ 3 * M ^ 3 := mul_le_mul_of_nonneg_left h1 w213196.le
      _ ≤ eA * M ^ 3 := mul_le_mul_of_nonneg_right w538469 (by positivity)
  have hcM : w.w809109 ≤ M := by linarith
  obtain ⟨w424689, w760597⟩ := w744892.w273031 (w608293 := sc.G) (w808137 := sc.G) (e₁ := eA) (e := sc.e) (G := sc.G)
    w110546 hdc hcM w417284 w415612 (by linarith) w415612 w376931 w680136 w358242 hep he1 w526117 (by linarith) w415612 w024934 hΛ
    rfl rfl rfl
  have w359813 := w802017.w706478 R hc ha hq hn hX (fun τ => (J τ).Y X)
    (fun τ => ((J τ).w252960 X hX).v463997) (fun τ => w883580.Field.v690086.w178017.v090508.mono w ((J τ).approx X hX) hR w287275 w520230) hnm
    hst w417284 (by linarith) w376931 w680136 w083955 (le_max_right _ _) w851128 hτ' rfl rfl rfl w424689 w760597
  have h1 : (Fintype.card w.D : ℝ) * eA ≤ (Fintype.card w.D : ℝ) * e₁ +
      (Fintype.card w.D : ℝ) * (sc.e / sc.T ^ 3) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left w999625 w579870
  have h2 : (Fintype.card w.D : ℝ) * w240417 ≤ (Fintype.card w.D : ℝ) * eA +
      12 * ((Fintype.card w.D : ℝ) * (sc.e / sc.T)) := by
    have := mul_le_mul_of_nonneg_left heN w579870
    linarith
  have w214229 : (Fintype.card w.D : ℝ) * (sc.e / sc.T) ≤ sc.e := by
    calc (Fintype.card w.D : ℝ) * (sc.e / sc.T) ≤ sc.T * (sc.e / sc.T) :=
          mul_le_mul_of_nonneg_right w958299 hu0
      _ = sc.e := by field_simp
  have w477016 : (Fintype.card w.D : ℝ) * (sc.e / sc.T ^ 3) ≤ sc.e :=
    (mul_le_mul_of_nonneg_left w157730 w579870).trans w214229
  have w044520 : 0 ≤ (Fintype.card w.D : ℝ) * (1000 * w176568 (2 * τ₁) sc.T) := by
    unfold w176568; positivity
  have w892354 : 0 ≤ (Fintype.card w.D : ℝ) * e₁ := mul_nonneg w579870 he0
  have w944431 : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith only [hT]
  have w465636 := mul_le_mul_of_nonneg_left w944431 hep.le
  have w354342 : (Fintype.card w.D : ℝ) * (1000 * e₁ + 1000 * w176568 (2 * τ₁) sc.T) =
      1000 * ((Fintype.card w.D : ℝ) * e₁) + (Fintype.card w.D : ℝ) * (1000 * w176568 (2 * τ₁) sc.T) := by
    ring
  rw [w354342]
  linarith

end w920300.v476373
