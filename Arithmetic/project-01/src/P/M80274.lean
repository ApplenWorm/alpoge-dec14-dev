import P.M98350
import P.M55603

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w616241
open w018216 w018216.v568754 Polynomial NumberField Finset Module Height
open scoped Classical

def w327126 (de : ℕ) (B D η : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de),
  (∃ T : Finset (Option K), B < (T.card : ℝ) ∧ ∀ x ∈ T, w633609 f x ≤ η * size f) →
    size f ≤ D * (finrank ℚ K : ℝ) * (1 + Real.log |((discr K : ℤ) : ℝ)|)

def w296072 (de c : ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de) (T : Finset (Option K)),
  (∀ x ∈ T, w633609 f x ≤ size f / (c * finrank ℚ K ^ 1080 : ℕ)) → T.card ≤ c * finrank ℚ K ^ 1080

theorem w058338 : w654583 := w913308.w894543 w913308.m0 (w913308.w066881 w137436.w905775 w913308.m0)

theorem w659029 : w882884 := w913308.w258653 w913308.m0 w058338

theorem w499486 : w967217 := w913308.w493812 w058338 w659029

private theorem v578396 {s d w p C B : ℝ} (hd : 1 ≤ d) (hs : 0 ≤ s) (hC : 1 ≤ C) (hB : 0 < B) (hw : 1024 * d ≤ w)
    (hw' : 4 * C * B ≤ w) (hp : 1 ≤ p) (h : s ≤ B * d * (1 + d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5) + 2 * p))) :
    120 * (2 * C * s) ≤ w ^ 7 * p := by
  have w247127 : 1024 ≤ w := by linarith
  have w080424 : d ≤ w := by linarith
  have a : B * d * (d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5))) ≤ s / 2 := by
    rw [show B * d * (d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5))) = 4 * C * B * d ^ 4 / w ^ 5 * (s / 2) by
      field_simp; ring]
    refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 ?_)
    calc 4 * C * B * d ^ 4 ≤ w * w ^ 4 := by gcongr
      _ = _ := by ring
  have b : d * (1 + d ^ 2 * (2 * p)) ≤ w * (w ^ 2 * p + w ^ 2 * (2 * p)) := by
    gcongr
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hp
  have c : s ≤ 6 * B * (w ^ 3 * p) := by nlinarith [mul_le_mul_of_nonneg_left b hB.le]
  calc 120 * (2 * C * s) ≤ 120 * (2 * C * (6 * B * (w ^ 3 * p))) := by gcongr
    _ = 360 * 1 * (4 * C * B) * (w ^ 3 * p) := by ring
    _ ≤ w * w ^ 2 * w * (w ^ 3 * p) := by
        gcongr
        · linarith
        · exact one_le_pow₀ (by linarith)
    _ = _ := by ring

theorem v879284 {de c₀ : ℕ} {C B D η : ℝ} (hde : 2 ≤ de) (hC : 1 ≤ C) (sup : w332475 de C) (hB : 0 < B) (hD : 0 < D)
    (hη : 0 < η) (w641148 : w327126 de B D η) (hc₀ : B + 4 * C * D + η⁻¹ ≤ c₀) (K : Type) [Field K] [NumberField K]
    (f : w247009 K de) (T : Finset (Option K)) (i W : ℕ) (hW : W = de ^ i) (h₀ : (c₀ + 1024) * finrank ℚ K ≤ W)
    (w240261 : v115716 f ≤ 2 * size f) (w942729 : ∀ x ∈ T, w633609 f x ≤ size f / W ^ 1000)
    (w456816 : ∀ σ σ' : K →+* w340002, σ ≠ σ' → ¬ w739545 σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)) :
    T.card ≤ W ^ 1041 := by
  obtain ⟨w849435, w407511, -⟩ := w137436.w421671
  have w493812 := w499486
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have hs := (w493812 de hde K f ∅).1
  have n₁ : c₀ + 1024 ≤ W := (Nat.le_mul_of_pos_right _ d0).trans h₀
  have n₂ : 1024 * finrank ℚ K ≤ W := (Nat.mul_le_mul_right _ (by omega)).trans h₀
  have w₁ : B + 4 * C * D + η⁻¹ ≤ W := hc₀.trans (Nat.cast_le.2 (by omega))
  have w247127 : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
  have p₁ : 0 < 4 * C * D := by positivity
  have p₂ : 0 < η⁻¹ := inv_pos.2 hη
  by_cases hc : B < T.card
  swap
  · have : T.card ≤ W := by exact_mod_cast (not_lt.1 hc).trans (show B ≤ (W : ℝ) by linarith)
    exact this.trans (Nat.le_self_pow (by norm_num) _)
  have b := w641148 K f ⟨T, hc, fun x hx => (w942729 x hx).trans (by
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hη ?_) (by linarith)
    exact le_trans (by linarith) (le_self_pow₀ w247127 (by norm_num)))⟩
  have l := w849435 K (W ^ 513) _ (by have : 0 ≤ size f := by linarith
                                      positivity) w456816
  have k := v578396 (p := (W : ℝ) ^ 513) (w := W) d1 (by linarith : 0 ≤ size f) hC hD (by exact_mod_cast n₂) (by linarith)
    (one_le_pow₀ w247127) (b.trans (by
      rw [Nat.cast_pow] at l
      gcongr))
  have w094317 : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith)
  have i0 : 1 ≤ i := Nat.pos_of_ne_zero fun h => by rw [h, pow_zero] at hW; omega
  obtain ⟨g, hg, w510753⟩ := (sup K f (2 * C * size f / finrank ℚ K) (by rw [w094317]; nlinarith)).1 (i * 520) (by omega)
  have w638097 : de ^ (i * 520) = W ^ 520 := by rw [pow_mul, ← hW]
  have := w407511 K _ (de ^ (i * 520)) T.eraseNone (by rw [w094317]; nlinarith)
    (by rw [w094317, w638097, Nat.cast_pow]; exact k.trans (le_of_eq (by rw [← pow_add]))) ⟨g, hg, fun x hx => w510753 x (by
      have a : w573381 f ![x, 1] ≤ size f / W ^ 1000 := w942729 (some x) (mem_eraseNone.1 hx)
      have a' : size f / (W : ℝ) ^ 1000 ≤ size f / W ^ 520 :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_right₀ w247127 (by norm_num))
      rw [Set.mem_ofPred_eq, w094317, w638097, Nat.cast_pow]
      have a'' := (le_div_iff₀' (by positivity)).1 (a.trans a')
      nlinarith)⟩
  rw [w638097, ← pow_mul, card_eraseNone_eq_card_erase] at this
  have e := pred_card_le_card_erase (s := T) (a := none)
  have : 65 * W ^ (520 * 2) ≤ W ^ 1041 := by
    rw [pow_succ' W 1040]; exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem w330398 {de c₀ : ℕ} {C B D η : ℝ} (hde : 2 ≤ de) (hC : 1 ≤ C) (sup : w332475 de C) (hB : 0 < B) (hD : 0 < D)
    (hη : 0 < η) (w641148 : w327126 de B D η) (hc₀ : B + 4 * C * D + η⁻¹ ≤ c₀) :
    w296072 de (2 * (de * (c₀ + 1024)) ^ 1080) := by
  have t := w913308
  have w493812 := w499486
  have ha := v879284 hde hC sup hB hD hη w641148 hc₀
  have hb := t.w896826 w137436.w421671.2.2 t.m0 w058338 w659029 t.w743280 (t.w708603 t.m0 t.m1 w058338) (t.w475316 t.m0)
    (t.w745251 t.m0) t.f1 t.f2 w493812 de C hde hC sup
  set c₁ := c₀ + 1024 with hc₁
  obtain ⟨A, hA⟩ : ∃ A, A = (de * c₁) ^ 1080 := ⟨_, rfl⟩
  have w160042 : 0 < A := by rw [hA]; exact pow_pos (Nat.mul_pos (by omega) (by omega)) _
  rw [← hA]
  suffices h : ∀ (d : ℕ) (K : Type) [Field K] [NumberField K] (f : w247009 K de) (T : Finset (Option K)),
      finrank ℚ K = d → (∀ x ∈ T, w633609 f x ≤ size f / (2 * A * d ^ 1080 : ℕ)) → T.card ≤ 2 * A * d ^ 1080 from
    fun K _ _ f T hT => h _ K f T rfl hT
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ f₀ T₀ hd hT₀
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := w493812 de hde K f₀ T₀
  have d0 : 0 < d := hd ▸ finrank_pos
  have hT : ∀ x ∈ T, w633609 f x ≤ size f / (2 * A * d ^ 1080 : ℕ) := fun x hx => by
    obtain ⟨y, hy, e⟩ := e₄ x hx
    rw [e, e₁]; exact hT₀ y hy
  have s0 : 0 ≤ size f := by rw [e₁]; exact (Nat.cast_nonneg _).trans hs
  rw [← e₃]
  obtain ⟨W, hW⟩ : ∃ W, W = de ^ (Nat.log de (c₁ * d) + 1) := ⟨_, rfl⟩
  have W₁ : c₁ * d ≤ W := by rw [hW]; exact (Nat.lt_pow_succ_log_self (by omega) _).le
  have W₂ : W ≤ de * c₁ * d := by
    rw [hW, pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.mul_pos (by omega) d0).ne')
  have w492572 : 0 < W := lt_of_lt_of_le (Nat.mul_pos (by omega) d0) W₁
  have W₃ : ∀ j ≤ 1080, W ^ j ≤ A * d ^ 1080 := fun j hj =>
    (Nat.pow_le_pow_right w492572 hj).trans (by rw [hA, ← mul_pow]; exact Nat.pow_le_pow_left W₂ _)
  have w942729 : ∀ x ∈ T, w633609 f x ≤ size f / W ^ 1000 := fun x hx => (hT x hx).trans (by
    refine div_le_div_of_nonneg_left s0 (pow_pos (Nat.cast_pos.2 w492572) _) ?_
    rw [← Nat.cast_pow, Nat.cast_le, mul_assoc]
    have := W₃ 1000 (by norm_num)
    omega)
  rw [mul_assoc]
  by_cases w456816 : ∀ σ σ' : K →+* w340002, σ ≠ σ' → ¬ w739545 σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)
  · have a := ha K f T _ W hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ w942729 w456816
    have b := W₃ 1041 (by norm_num)
    omega
  push Not at w456816
  obtain ⟨σ, σ', hσ, w456816⟩ := w456816
  rcases hb K f T _ W σ σ' hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ w942729 hσ w456816 with
    a | ⟨K', _, _, f', T', k₁, k₂, k₃⟩
  · have b := W₃ 673 (by norm_num)
    omega
  have w947292 : 0 < finrank ℚ K' := finrank_pos
  have p : 2 * finrank ℚ K' ^ 1080 ≤ d ^ 1080 := by
    rw [pow_succ' _ 1079, pow_succ' d 1079, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have p' : 2 * A * finrank ℚ K' ^ 1080 ≤ A * d ^ 1080 := by
    rw [mul_comm 2 A, mul_assoc]; exact Nat.mul_le_mul_left _ p
  have q := ih _ (by omega) K' f' T' rfl fun x hx => by
    refine (k₃ ((2 * A * d ^ 1080 : ℕ) : ℝ)⁻¹ (inv_nonneg.2 (Nat.cast_nonneg _))
      (fun x hx => by rw [← div_eq_inv_mul]; exact hT x hx) x hx).trans ?_
    rw [← div_eq_inv_mul]
    refine div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (w493812 de hde K' f' ∅).1)
      (Nat.cast_pos.2 (Nat.mul_pos (by omega) (pow_pos w947292 _))) (Nat.cast_le.2 (p'.trans ?_))
    rw [mul_assoc]; omega
  have b := W₃ 672 (by norm_num)
  omega

theorem w296072.mono {de c c' : ℕ} (hde : 2 ≤ de) (hc : 0 < c) (hc' : c ≤ c') (h : w296072 de c) :
    w296072 de c' := fun K _ _ f T hT =>
  (h K f T fun x hx => (hT x hx).trans (div_le_div_of_nonneg_left
    ((Nat.cast_nonneg _).trans (w499486 de hde K f ∅).1)
    (Nat.cast_pos.2 (Nat.mul_pos hc (pow_pos finrank_pos _))) (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc')))).trans
      (Nat.mul_le_mul_right _ hc')

theorem w296072.w946676 {de c : ℕ} (hde : 2 ≤ de) (h : w296072 de c) (K : Type) [Field K] [NumberField K]
    (f : w247009 K de) (T : Finset (Option K)) (hT : ∀ x ∈ T, w561505 f x) : T.card ≤ c * finrank ℚ K ^ 1080 := by
  have m0 := w913308.m0
  have w493812 := w499486
  have w894543 := w727006 hde
  refine h K f T fun x hx => ?_
  obtain ⟨m, n, hmn, a, ha, e⟩ := hT x hx
  have it : ∀ n, f.v089970^[n] (w752720 x) ≠ 0 ∧ w573381 f (f.v089970^[n] (w752720 x)) = (de : ℝ) ^ n * w573381 f (w752720 x) := by
    intro n
    induction n with
    | zero => exact ⟨w300491.w937067 x, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(m0 K de f).2.2.2.2.2.2.2.1 _ ih.1, by rw [(w894543 K f _ ih.1).2.2.2.1, ih.2, pow_succ']; ring⟩
  have k := (it n).2
  rw [e, (w894543 K f _ (it m).1).2.2.2.2.1 a ha, (it m).2] at k
  have lt : (de : ℝ) ^ m < (de : ℝ) ^ n := pow_lt_pow_right₀ (by exact_mod_cast hde) hmn
  have z : w573381 f (w752720 x) = 0 := (mul_eq_mul_right_iff.1 k).resolve_left lt.ne
  rw [w484841, z]
  exact div_nonneg ((Nat.cast_nonneg _).trans (w493812 de hde K f ∅).1) (Nat.cast_nonneg _)

open w129986 in
theorem w296072.w476549 {de c : ℕ} (hde : 2 ≤ de) (hc : 0 < c) (h : w296072 de c) (K : Type) [Field K]
    [NumberField K] (f : w247009 K de) (x : Option K) (hx : ¬ w561505 f x) :
    size f / (de : ℝ) ^ (2 * c * finrank ℚ K ^ 1080) ≤ w633609 f x := by
  have t := w913308
  have w894543 := w727006 hde
  have s0 : 0 ≤ size f := (Nat.cast_nonneg _).trans (w499486 de hde K f ∅).1
  have h := h K f
  have w314287 : 0 < c * finrank ℚ K ^ 1080 := Nat.mul_pos hc (pow_pos finrank_pos _)
  rw [mul_assoc]
  generalize c * finrank ℚ K ^ 1080 = N at h w314287 ⊢
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  have ht : ∀ n, w633609 f ((w373349 f)^[n] x) = (de : ℝ) ^ n * w633609 f x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', w484841, w373349.eq_1 f ((w373349 f)^[n] x),
        (w894543 K f _ ((t.m0 K de f).2.2.2.2.2.2.2.1 _ (w300491.w937067 _))).2.2.2.2.2, (w894543 K f _ (w300491.w937067 _)).2.2.2.1,
        ← w484841, ih, pow_succ', mul_assoc]
  by_contra hn
  have := h ((range (N + 1)).image fun n => (w373349 f)^[n] x) fun y hy => by
    obtain ⟨n, hn', rfl⟩ := mem_image.1 hy
    have p : (0 : ℝ) < (de : ℝ) ^ N := by positivity
    rw [ht]
    calc _ ≤ (de : ℝ) ^ N * (size f / de ^ (2 * N)) := mul_le_mul (pow_le_pow_right₀ D1 (Nat.lt_succ_iff.1
          (mem_range.1 hn'))) (not_le.1 hn).le (w894543 K f _ (w300491.w937067 x)).2.1 p.le
      _ = size f / de ^ N := by rw [two_mul, pow_add, ← mul_div_assoc, mul_div_mul_left _ _ p.ne']
      _ ≤ _ := div_le_div_of_nonneg_left s0 (Nat.cast_pos.2 w314287)
          (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < de)).le)
  rw [card_image_of_injective _ fun m n e => by_contra fun hmn => hx (w334565 f x hmn e), card_range] at this
  omega

open w129986 in
theorem w296072.v422919 {c : ℕ} (h : w296072 4 c) (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (T : Finset W.toAffine.Point) (hT : ∀ P ∈ T, IsOfFinAddOrder P) :
    T.card ≤ 2 * c * finrank ℚ K ^ 1080 := by
  have h := h.w946676 (by norm_num)
  have it : ∀ (P : W.toAffine.Point) n, (w373349 (w806642 W))^[n] (w231031 P.xRep) = w231031 (2 ^ n • P).xRep := fun P n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, w283336, pow_succ', mul_smul, two_smul]
  have a := h K (w806642 W) (T.image fun P => w231031 P.xRep) fun x hx => by
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hx
    obtain ⟨m, -, n, -, hmn, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ => 2 ^ n • P)
      (t := (AddSubmonoid.multiples P : Set W.toAffine.Point)) (fun n _ => ⟨2 ^ n, rfl⟩) (hT P hP).finite_multiples
    exact w334565 _ _ hmn (by rw [it, it, e])
  have back : ∀ P : W.toAffine.Point, w752720 (w231031 P.xRep) = P.xRep := fun P => by
    cases P with
    | zero => exact congrArg w752720 (w300491.w115115 none)
    | some x y h => exact congrArg w752720 (w300491.w115115 (some x))
  have b := card_le_mul_card_image (f := fun P : W.toAffine.Point => w231031 P.xRep) T 2 fun x hx => by
    obtain ⟨P, -, rfl⟩ := mem_image.1 hx
    refine (card_le_card (t := {P, -P}) fun Q hQ => ?_).trans card_le_two
    have := congrArg w752720 (mem_filter.1 hQ).2
    rw [back, back] at this
    simpa using WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep this
  rw [mul_assoc]
  exact b.trans (Nat.mul_le_mul_left _ a)


end w616241
