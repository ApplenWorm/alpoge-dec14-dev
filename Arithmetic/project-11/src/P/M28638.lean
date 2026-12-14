import P.M37540
import P.M67815
import P.M81703
import P.M28215
section
noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606 _root_.NumberField Matrix

set_option maxHeartbeats 1600000 in
theorem w890890 : w968121 := by
  intro w939421 C₃ w075691 hH hM hE hCB w696391 w641463 w676292 n R d s u hn K _ _ hd L h₁ hL hh₁ T w254510 w461042 w617340 a b x lam
    w159613 h S₀ w209012 hb hV k hk w578897 w328243 hG
  classical
  set X := w111614 K h₁ + S₀ with hX
  set w265480 : ℝ := (w235643 w939421 C₃ w075691 n R d s u : ℝ) with w793207
  set w099001 := w939421 (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u with w458855
  have w110546 : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne'
  have w579870 : (0 : ℝ) ≤ d := by linarith
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    rw [← Int.cast_abs]
    exact_mod_cast this
  have w404670 : 0 ≤ Real.log (w285502 T) := by
    apply Real.log_nonneg
    unfold w285502
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ => by
        have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact v.maximalIdeal.ne_bot
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have w450802 : 1 ≤ w111614 K h₁ := by simp only [w111614]; linarith
  have w190960 : h₁ ≤ X := by simp only [hX, w111614]; linarith
  have w029422 : w111614 K h₁ ≤ X := by simp only [hX]; linarith
  have w377070 : S₀ ≤ X := by simp only [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have w512983 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have w109008 : (0 : ℝ) ≤ w075691 n R d := Nat.cast_nonneg _
  have w665674 : (0 : ℝ) ≤ w099001 := Nat.cast_nonneg _
  have w659182 : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have w221876 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have w848679 : ((C₃ n R d : ℝ) + w075691 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + w099001) ≤ w265480 := by
    have hsum : (w099001 : ℝ) ≤ ∑ j ∈ Finset.range n,
        (w939421 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) :=
      Finset.single_le_sum
        (f := fun j => (w939421 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hk)
    have e1 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + R + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((C₃ n R d : ℝ) + w075691 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + w099001)
        ≤ ((C₃ n R d : ℝ) + w075691 n R d + 1) * ((n : ℝ) + R + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + ∑ j ∈ Finset.range n,
            (w939421 (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ)) := by
          gcongr
      _ = w265480 := by
          simp only [w793207, w235643]
          push_cast
          ring
  have w190651 : (1 : ℝ) ≤ (C₃ n R d : ℝ) + w075691 n R d + 1 := by linarith
  have hP1 : 1 ≤ ((C₃ n R d : ℝ) + w075691 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) := by
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w190651 h2) h3
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hP2 : 1 ≤ ((C₃ n R d : ℝ) + w075691 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
  have w152098 : ((n.factorial : ℝ) + 1) * w099001 ≤ w265480 := by
    refine le_trans ?_ w848679
    have e2 : 1 ≤ ((C₃ n R d : ℝ) + w075691 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
        ((s : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 hs1
    calc ((n.factorial : ℝ) + 1) * w099001 ≤ ((n.factorial : ℝ) + 1) * (1 + w099001) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (((C₃ n R d : ℝ) + w075691 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1)) *
          (((n.factorial : ℝ) + 1) * (1 + w099001)) := le_mul_of_one_le_left (by positivity) e2
      _ = _ := by ring
  have w343635 : ((C₃ n R d : ℝ) + w075691 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) ≤ w265480 := by
    refine le_trans ?_ w848679
    have e2 : 1 ≤ ((s : ℝ) + 1) * (1 + w099001) := one_le_mul_of_one_le_of_one_le hs1 (by linarith)
    calc ((C₃ n R d : ℝ) + w075691 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)
        ≤ (((C₃ n R d : ℝ) + w075691 n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)) * (((s : ℝ) + 1) * (1 + w099001)) :=
          le_mul_of_one_le_right (by linarith) e2
      _ = _ := by ring
  have w766677 : 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + w075691 n R d + 1) ≤ w265480 := by
    refine le_trans ?_ w848679
    have t1 : 2 * (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) *
        (1 + w099001) := by
      have a1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      have a2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      have a3 : (n.factorial : ℝ) ≤ n.factorial + 1 := by linarith
      have w560602 : (1 : ℝ) ≤ 1 + w099001 := by linarith
      calc 2 * (n.factorial : ℝ) = 1 * 2 * n.factorial * 1 := by ring
        _ ≤ _ := by gcongr
    calc 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + w075691 n R d + 1)
        = (((C₃ n R d : ℝ) + w075691 n R d + 1) * ((s : ℝ) + 1)) * (2 * n.factorial) := by ring
      _ ≤ (((C₃ n R d : ℝ) + w075691 n R d + 1) * ((s : ℝ) + 1)) * (((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * (1 + w099001)) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by ring
  have w417284 : 1 ≤ w265480 := le_trans hP2 w343635
  have hGX : w265480 * X ≤ h := hG
  have w393951 : X ≤ h := le_trans (le_mul_of_one_le_left (by linarith) w417284) hGX
  have w767044 : 0 < h := by linarith
  have w143865 : 0 < n := by omega
  have hmono : Monotone lam := w159613.v723215
  have hx0 := (w159613.2 ⟨0, w143865⟩).1
  have w740422 := w294168 w696391 hL hh₁ T w254510 w461042 w617340.1 b (h + S₀) hb (x ⟨0, w143865⟩) hx0.1
    (w159613.1.ne_zero _)
  rw [← (w159613.2 ⟨0, w143865⟩).2.1, hd] at w740422
  have w374857 : 0 < Real.exp (-(h + S₀)) *
      (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d + 1))⁻¹ := by positivity
  have w504295 : 0 < lam ⟨0, w143865⟩ := lt_of_lt_of_le w374857 w740422
  have w460734 : ∀ i, 0 < lam i := fun i =>
    lt_of_lt_of_le w504295 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  have w340483 : 0 ≤ Real.log n.factorial := Real.log_nonneg w659182
  have w008736 : -(h + S₀) - ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
      Real.log (lam ⟨0, w143865⟩) := by
    have := Real.log_le_log w374857 w740422
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    push_cast at this
    linarith
  have w607328 : ∀ i, Real.log (lam ⟨0, w143865⟩) ≤ Real.log (lam i) := fun i =>
    Real.log_le_log w504295 (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  set w852889 := ∑ i, Real.log (lam i) with w109900
  have hMk := hM n R d K hd L h₁ hL hh₁ T w254510 w461042 w617340 a b x lam w159613
  rw [Real.log_prod (s := Finset.univ) (f := lam) (fun i _ => (w460734 i).ne')] at hMk
  have w403742 : (d : ℝ) * w852889 + w289223 (w911996.w539137 L T w254510 w461042) a b ≤ C₃ n R d * w111614 K h₁ :=
    (abs_le.mp hMk).2
  have w475332 : w852889 ≤ R * h + S₀ + C₃ n R d * w111614 K h₁ := by
    have h2 : (C₃ n R d : ℝ) * w111614 K h₁ ≤ d * (C₃ n R d * w111614 K h₁) :=
      le_mul_of_one_le_left (mul_nonneg w512983 (by linarith)) w110546
    have : (d : ℝ) * w852889 ≤ d * (R * h + S₀ + C₃ n R d * w111614 K h₁) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have w921218 : k - 1 < n := by omega
  set w938749 := Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, w921218⟩) with w907294
  have w243978 : Real.log (w285502 T) / d + h / ((s : ℝ) + 1) ≤ w938749 := w328243
  have w427851 : h / ((s : ℝ) + 1) ≤ w938749 := by linarith [div_nonneg w404670 w579870]
  have w445991 : 0 ≤ w938749 := le_trans (div_nonneg w767044.le (by positivity)) w427851
  obtain ⟨g, π, w734549, w845307, w906147⟩ := hE n R d K hd L h₁ hL hh₁ T w254510 w461042 w617340 a b x lam w159613
  have w795655 : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i :=
    fun j => by
      obtain ⟨t, -, w846707, w163131⟩ := w845307 j
      exact ⟨t, w846707, w163131⟩
  have w748487 := w847232 w795655 k hk.le
  obtain ⟨ξ, y, w218222, w336783, w701061, w786090, w100784⟩ :=
    w676292 K n k hk g (w086647 w159613.1 w795655)
  have hp1 : 1 ≤ n - k := by omega
  have hkp : k + (n - k) = n := by omega
  have hgint : ∀ j i, IsIntegral ℤ (g j i) := fun j i => (w734549 j).1 i
  have w110784 : ∀ c i, IsIntegral ℤ (y c i) := fun c i => by
    obtain ⟨J, w513829, -, hyc⟩ := w100784 c
    rw [hyc]
    exact w433626 _ fun _ _ => hgint _ _
  let y' : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → 𝓞 K :=
    fun c i => ⟨y c i, w110784 c i⟩
  have w321595 : ∀ r j, IsIntegral ℤ (L r j) := fun r j => (hL r j).1
  have w068060 : ∀ w, (w536684 L (w254510 w)).det ≠ 0 := fun w => w436719 (w617340.1 w)
  have w821403 : ∀ v ∈ T, (w536684 L (w461042 v)).det ≠ 0 :=
    fun v w573381 => w436719 (w617340.2 v w573381)
  let w648101 : Finset (Fin n) :=
    Finset.univ.image fun a : Fin (n - k) => (⟨k + a.val, by have := a.isLt; omega⟩ : Fin n)
  let cond : InfinitePlace K → Fin (n.choose (n - k)) → Prop := fun w I =>
    Finset.univ.image (fun a => (π w).symm (w988794 n (n - k) I a)) = w648101
  let rat : ℝ := lam ⟨k - 1, w921218⟩ / lam ⟨k, hk⟩
  let F : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => if cond w I then rat else 1
  let w236842 : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I =>
    (n - k).factorial * Real.exp (w075691 n R d * w111614 K h₁) ^ (n - k) *
      (∏ j, Real.exp (b w (w988794 n (n - k) I j))) *
      ((∏ j, lam ((π w).symm (w988794 n (n - k) I j))) * F w I)
  have w575374 : 0 < rat := div_pos (w460734 _) (w460734 _)
  have w794159 : rat ≤ 1 := (div_le_one (w460734 _)).mpr (hmono (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
  have hF0 : ∀ w I, 0 < F w I := fun w I => by
    simp only [F]
    split_ifs
    · exact w575374
    · exact one_pos
  have w712295 : ∀ w I, 0 < w236842 w I := fun w I => by
    have hP : 0 < ∏ j, lam ((π w).symm (w988794 n (n - k) I j)) :=
      Finset.prod_pos fun _ _ => w460734 _
    exact mul_pos (mul_pos (by positivity) (Finset.prod_pos fun _ _ => Real.exp_pos _))
      (mul_pos hP (hF0 w I))
  have hinj : ∀ (w : InfinitePlace K) (I : Fin (n.choose (n - k))),
      Function.Injective fun a => (π w).symm (w988794 n (n - k) I a) :=
    fun w I => (π w).symm.injective.comp (w856547 n (n - k) I)
  have hwy : ∀ w I c, w ((w976337 (n - k) (w536684 L (w254510 w)) *ᵥ y c) I) ≤ w236842 w I := by
    intro w I c
    obtain ⟨J, w513829, w562577, hyc⟩ := w100784 c
    rw [hyc, ← (hCB K n (n - k) (w536684 L (w254510 w)) (w536684 L (w254510 w))).2.2]
    have w557112 := w696391 K w.1 (n - k)
      (Matrix.of fun a b' => (w536684 L (w254510 w) *ᵥ g (J.orderEmbOfFin w513829 b')) (w988794 n (n - k) I
          a))
      (fun a => Real.exp (b w (w988794 n (n - k) I a)))
      (fun a => lam ((π w).symm (w988794 n (n - k) I a))) (fun b' => lam (J.orderEmbOfFin w513829 b'))
      (Real.exp (w075691 n R d * w111614 K h₁))
      (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) (fun _ => (w460734 _).le)
      (fun _ => (w460734 _).le) (fun a b' => by
        have h1 := w906147 w ((π w).symm (w988794 n (n - k) I a)) (J.orderEmbOfFin w513829 b')
        rw [Equiv.apply_symm_apply, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
        refine le_of_le_of_eq h1 ?_
        ring)
    have w991087 : min (∏ a, lam ((π w).symm (w988794 n (n - k) I a)))
        (∏ b', lam (J.orderEmbOfFin w513829 b')) ≤
        (∏ a, lam ((π w).symm (w988794 n (n - k) I a))) * F w I := by
      by_cases hc : cond w I
      · simp only [F, rat, hc, ↓reduceIte]
        have e1 : ∏ i ∈ Finset.univ.image (fun a => (π w).symm (w988794 n (n - k) I a)), lam i =
            ∏ a, lam ((π w).symm (w988794 n (n - k) I a)) :=
          Finset.prod_image fun a _ b' _ hab => hinj w I hab
        have e2 : ∏ i ∈ w648101, lam i = ∏ a : Fin (n - k), lam ⟨k + a.val, by have := a.isLt; omega⟩ :=
          Finset.prod_image fun a _ b' _ hab => Fin.ext (by simpa using hab)
        have hc' : Finset.univ.image (fun a => (π w).symm (w988794 n (n - k) I a)) = w648101 := hc
        have key := w715455 hkp w578897 hp1 lam (fun i => (w460734 i).le) hmono J w513829
          w562577
        refine (min_le_right _ _).trans ?_
        rw [← e1, hc', e2, mul_div_assoc', le_div_iff₀ (w460734 _)]
        exact le_of_le_of_eq key (mul_comm _ _)
      · simp only [F, hc, ↓reduceIte, mul_one]
        exact min_le_left _ _
    calc w (v633096 (fun b' => w536684 L (w254510 w) *ᵥ g (J.orderEmbOfFin w513829 b')) I)
        = w.1 (Matrix.of fun a b' =>
            (w536684 L (w254510 w) *ᵥ g (J.orderEmbOfFin w513829 b')) (w988794 n (n - k) I a)).det := rfl
      _ ≤ _ := w557112
      _ ≤ w236842 w I := by
        simp only [w236842]
        gcongr
  have w295950 : ∀ w I, Real.log (F w I) ≤ 0 := fun w I => by
    simp only [F]
    split_ifs
    · exact Real.log_nonpos w575374.le w794159
    · simp
  have w795151 : ∀ w I, Real.log (w236842 w I) = Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (w075691 n R d * w111614 K h₁) + ∑ j, b w (w988794 n (n - k) I j) +
      ∑ j, Real.log (lam ((π w).symm (w988794 n (n - k) I j))) + Real.log (F w I) := fun w I => by
    have hf : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have w745764 : Real.exp (w075691 n R d * w111614 K h₁) ^ (n - k) ≠ 0 := by positivity
    have hP1 : ∏ j, Real.exp (b w (w988794 n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => Real.exp_pos _).ne'
    have hP2 : ∏ j, lam ((π w).symm (w988794 n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => w460734 _).ne'
    simp only [w236842]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hf w745764) hP1) (mul_ne_zero hP2 (hF0 w I).ne'),
      Real.log_mul (mul_ne_zero hf w745764) hP1, Real.log_mul hf w745764, Real.log_mul hP2 (hF0 w I).ne',
      Real.log_pow, Real.log_exp,
      Real.log_prod (s := Finset.univ) (f := fun j => Real.exp (b w (w988794 n (n - k) I j)))
        (fun j _ => (Real.exp_pos _).ne'),
      Real.log_prod (s := Finset.univ) (f := fun j => lam ((π w).symm (w988794 n (n - k) I j)))
        (fun j _ => (w460734 _).ne')]
    simp only [Real.log_exp]
    ring
  have w383438 : ∀ w, ∑ I, Real.log (F w I) ≤ -w938749 := fun w => by
    let S : Finset (Fin n) := w648101.map (π w).toEmbedding
    have w578805 : w648101.card = n - k := by
      rw [Finset.card_image_of_injective _ (fun a b' hab => Fin.ext (by simpa using hab))]
      simp
    have hS : S.card = n - k := by simp only [S, Finset.card_map, w578805]
    have hr : w988794 n (n - k) (w637225 n (n - k) ⟨S, hS⟩) = S.orderEmbOfFin hS := by
      simp [w988794]
    have hc : cond w (w637225 n (n - k) ⟨S, hS⟩) := by
      show Finset.univ.image
        (fun a => (π w).symm (w988794 n (n - k) (w637225 n (n - k) ⟨S, hS⟩) a)) = w648101
      have e1 : (Finset.univ.image (S.orderEmbOfFin hS)).image (π w).symm =
          Finset.univ.image (fun a => (π w).symm (S.orderEmbOfFin hS a)) := by
        rw [Finset.image_image]
        rfl
      rw [hr, ← e1, Finset.image_orderEmbOfFin_univ]
      simp only [S]
      rw [Finset.map_eq_image, Finset.image_image]
      simp
    obtain ⟨I₀, hI₀⟩ : ∃ I₀, cond w I₀ := ⟨_, hc⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I₀)]
    have h1 : ∑ I ∈ Finset.univ.erase I₀, Real.log (F w I) ≤ 0 :=
      Finset.sum_nonpos fun I _ => w295950 w I
    have h2 : Real.log (F w I₀) = -w938749 := by
      simp only [F, hI₀, ↓reduceIte, rat, w907294]
      rw [← inv_div, Real.log_inv]
    linarith
  have w702144 : ∀ w I, ∑ j, Real.log (lam ((π w).symm (w988794 n (n - k) I j))) ≤
      w852889 - k * Real.log (lam ⟨0, w143865⟩) := fun w I => by
    let S' := Finset.univ.image fun j => (π w).symm (w988794 n (n - k) I j)
    have h1 : ∑ j, Real.log (lam ((π w).symm (w988794 n (n - k) I j))) =
        ∑ i ∈ S', Real.log (lam i) :=
      (Finset.sum_image (s := Finset.univ) (f := fun i => Real.log (lam i))
        fun a _ b' _ hab => hinj w I hab).symm
    have hcard : S'.card = n - k := by
      have := Finset.card_image_of_injective (Finset.univ : Finset (Fin (n - k))) (hinj w I)
      simpa using this
    have h2 : ∑ i ∈ S', Real.log (lam i) + ∑ i ∈ S'ᶜ, Real.log (lam i) = w852889 :=
      Finset.sum_add_sum_compl _ _
    have hc : S'ᶜ.card = k := by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega
    have h3 : (k : ℝ) * Real.log (lam ⟨0, w143865⟩) ≤ ∑ i ∈ S'ᶜ, Real.log (lam i) := by
      calc (k : ℝ) * Real.log (lam ⟨0, w143865⟩) = ∑ i ∈ S'ᶜ, Real.log (lam ⟨0, w143865⟩) := by
            rw [Finset.sum_const, hc, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => w607328 i
    linarith
  have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hk.le]
  have w139424 : ∀ w I, ∑ j, b w (w988794 n (n - k) I j) ≤ ((n : ℝ) - k) * (h + S₀) := fun w I => by
    calc ∑ j, b w (w988794 n (n - k) I j) ≤ ∑ j : Fin (n - k), (h + S₀) :=
          Finset.sum_le_sum fun j _ => hb w _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
  have w524954 : Real.log n.factorial ≤ n.factorial := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have w563900 : Real.log ((n - k).factorial) ≤ Real.log n.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.sub_le n k))
  have w999132 : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hCs : (0 : ℝ) ≤ w075691 n R d * w111614 K h₁ := mul_nonneg w109008 (by linarith)
  have w224179 : (0 : ℝ) ≤ C₃ n R d * w111614 K h₁ := mul_nonneg w512983 (by linarith)
  have w040816 : ((n : ℝ) + 1) * S₀ + Real.log n.factorial + n * (w075691 n R d * w111614 K h₁) +
      C₃ n R d * w111614 K h₁ + k * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤ h := by
    have r1 : (n : ℝ) * h₁ ≤ n * X := mul_le_mul_of_nonneg_left w190960 (Nat.cast_nonneg _)
    have w330112 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
    have w087246 : Real.log n.factorial + n * h₁ ≤ (n.factorial + n) * X := by linarith
    have hA : 0 ≤ Real.log n.factorial + n * h₁ := by
      have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hh₁
      linarith
    have w569951 : (k : ℝ) * ((d : ℝ) + 1) ≤ n * ((d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right w999132 (by linarith)
    have w105579 : (k : ℝ) * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
        n * ((d : ℝ) + 1) * ((n.factorial + n) * X) :=
      le_trans (mul_le_mul_of_nonneg_right w569951 hA) (mul_le_mul_of_nonneg_left w087246 (by positivity))
    have w512847 := w597325 n d (C₃ n R d) (w075691 n R d) (by omega)
    have w358612 : (n : ℝ) * (w075691 n R d * w111614 K h₁) ≤ n * (w075691 n R d * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w029422 w109008) (Nat.cast_nonneg _)
    have w862949 : (C₃ n R d : ℝ) * w111614 K h₁ ≤ C₃ n R d * X := mul_le_mul_of_nonneg_left w029422 w512983
    have w343697 : ((n : ℝ) + 1) * S₀ ≤ ((n : ℝ) + 1) * X := mul_le_mul_of_nonneg_left w377070 (by
        positivity)
    have w437781 : (((n : ℝ) + 1) + n.factorial + n * w075691 n R d + C₃ n R d +
        n * ((d : ℝ) + 1) * (n.factorial + n)) * X ≤ w265480 * X :=
      mul_le_mul_of_nonneg_right (w512847.trans w343635) (by linarith)
    linarith
  have w281186 : 0 < ((n : ℝ) + R + 1) * h := mul_pos (by positivity) w767044
  have w404059 : ∀ w I, Real.log (w236842 w I) ≤ ((n : ℝ) + R + 1) * h := fun w I => by
    rw [w795151]
    have e2 : ((n - k : ℕ) : ℝ) * (w075691 n R d * w111614 K h₁) ≤ n * (w075691 n R d * w111614 K h₁) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) hCs
    have w727708 : (k : ℝ) * (-(Real.log (lam ⟨0, w143865⟩))) ≤
        k * ((h + S₀) + ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) w532320
    linarith [w139424 w I, w702144 w I, w295950 w I]
  set J : ℝ := ((n : ℝ) + R + 1) * h with w513829
  have w173942 : J ≠ 0 := w281186.ne'
  let c : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => Real.log (w236842 w I) / J
  have w354342 : ∀ w I, Real.exp (c w I * J) = w236842 w I := fun w I => by
    simp only [c]
    rw [div_mul_cancel₀ _ w173942, Real.exp_log (w712295 w I)]
  have hc1 : ∀ w I, c w I ≤ 1 := fun w I => (div_le_one w281186).mpr (w404059 w I)
  have hper : ∀ w, ∑ I, Real.log (w236842 w I) ≤
      (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (w075691 n R d * w111614 K h₁)) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ r, b w r +
      ((n - 1).choose (n - k - 1) : ℝ) * w852889 - w938749 := fun w => by
    rw [Finset.sum_congr rfl fun I _ => w795151 w I]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have s1 := w066112 hp1 (b w)
    have w694113 : ∑ r, Real.log (lam ((π w).symm r)) = w852889 :=
      Equiv.sum_comp (π w).symm fun i => Real.log (lam i)
    have s2 : ∑ I : Fin (n.choose (n - k)), ∑ j, Real.log (lam ((π w).symm (w988794 n (n - k) I
        j))) =
        ((n - 1).choose (n - k - 1) : ℝ) * w852889 := by
      rw [← w694113]
      exact w066112 hp1 fun r => Real.log (lam ((π w).symm r))
    have := w383438 w
    linarith
  have w098827 : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hm0 : (0 : ℝ) ≤ ((n - 1).choose (n - k - 1) : ℝ) := Nat.cast_nonneg _
  let a' : FinitePlace K → Fin (n.choose (n - k)) → ℕ := fun v I => ∑ j, a v (w988794 n (n - k) I j)
  have w495274 : ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (w131120 v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : ∑ I : Fin (n.choose (n - k)), ∑ j, (a v (w988794 n (n - k) I j) : ℝ) =
        ((n - 1).choose (n - k - 1) : ℝ) * ∑ i, (a v i : ℝ) :=
      w066112 hp1 fun r => (a v r : ℝ)
    simp only [a', Nat.cast_sum, ← Finset.sum_mul, w131120]
    rw [hs]
    ring
  have w752375 : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J =
      ∑ w, (w.mult : ℝ) * ∑ I, Real.log (w236842 w I) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [c]
    rw [mul_assoc, div_mul_cancel₀ _ w173942]
  have w317757 : ∑ w, (w.mult : ℝ) * ∑ I, Real.log (w236842 w I) ≤
      (d : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (w075691 n R d * w111614 K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * w852889 - w938749) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ w, (w.mult : ℝ) * ∑ r, b w r := by
    have hC : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ I, Real.log (w236842 w I) ≤
        (w.mult : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (w075691 n R d * w111614 K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * w852889 - w938749) +
        ((n - 1).choose (n - k - 1) : ℝ) * ((w.mult : ℝ) * ∑ r, b w r) := fun w => by
      have := mul_le_mul_of_nonneg_left (hper w) (Nat.cast_nonneg w.mult : (0 : ℝ) ≤ w.mult)
      linarith
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hC w
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, w098827] at hsum
    linarith [hsum]
  have w480489 : w289223 (w911996.w539137 L T w254510 w461042) a b = (∑ w, (w.mult : ℝ) * ∑ r, b w r) -
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (w131120 v) := rfl
  have w215941 : (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (w075691 n R d * w111614 K h₁)) ≤ n.factorial * (1 + w075691 n R d * w111614 K h₁) := by
    have e1 : (n.choose (n - k) * (n - k).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast w107149 (Nat.sub_le n k)
    have e2 : Real.log ((n - k).factorial) ≤ (n - k).factorial := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n - k).factorial)
      linarith
    have w694113 : ((n - k : ℕ) : ℝ) ≤ (n - k).factorial := by exact_mod_cast Nat.self_le_factorial _
    have w595136 : (0 : ℝ) ≤ (n.choose (n - k) : ℝ) := Nat.cast_nonneg _
    have w033666 : (n.choose (n - k) : ℝ) * Real.log ((n - k).factorial) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e2 w595136) e1
    have w574061 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left w694113 w595136) e1
    have w727708 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) * (w075691 n R d * w111614 K h₁) ≤
        n.factorial * (w075691 n R d * w111614 K h₁) := mul_le_mul_of_nonneg_right w574061 hCs
    linarith
  have w542088 : ((n - 1).choose (n - k - 1) : ℝ) ≤ n.factorial := by
    have e1 : (n - 1).choose (n - k - 1) * (n - k - 1).factorial ≤ (n - 1).factorial :=
      w107149 (by omega)
    have e2 : (n - 1).choose (n - k - 1) ≤ (n - 1).factorial :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) e1
    have w694113 : (n - 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.sub_le n 1)
    exact_mod_cast e2.trans w694113
  have hW : 2 * ((s : ℝ) + 1) * ((d : ℝ) * ((n.choose (n - k) : ℝ) *
      (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (w075691 n R d * w111614 K h₁))) +
      ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * w111614 K h₁)) ≤ d * h := by
    have e1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (w075691 n R d * w111614 K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * w111614 K h₁) ≤
        d * (n.factorial * (((C₃ n R d : ℝ) + w075691 n R d + 1) * X)) := by
      have f1 := mul_le_mul_of_nonneg_left w215941 w579870
      have f2 : ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * w111614 K h₁) ≤
          n.factorial * (C₃ n R d * w111614 K h₁) := mul_le_mul_of_nonneg_right w542088 w224179
      have w207706 : (n.factorial : ℝ) * (C₃ n R d * w111614 K h₁) ≤
          d * (n.factorial * (C₃ n R d * w111614 K h₁)) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) w224179) w110546
      have w816711 : 1 + w075691 n R d * w111614 K h₁ + C₃ n R d * w111614 K h₁ ≤
          ((C₃ n R d : ℝ) + w075691 n R d + 1) * X := by
        linarith [mul_le_mul_of_nonneg_left w029422 w109008, mul_le_mul_of_nonneg_left w029422 w512983]
      have w337210 : (d : ℝ) * (n.factorial * (1 + w075691 n R d * w111614 K h₁ + C₃ n R d * w111614 K h₁)) ≤
          d * (n.factorial * (((C₃ n R d : ℝ) + w075691 n R d + 1) * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w816711 (by positivity)) w579870
      linarith
    have e2 : 2 * ((s : ℝ) + 1) * (d * (n.factorial * (((C₃ n R d : ℝ) + w075691 n R d + 1) * X))) ≤
        d * (w265480 * X) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w766677 (by
          linarith : (0 : ℝ) ≤ X))
        w579870
      linarith
    have w694113 : (d : ℝ) * (w265480 * X) ≤ d * h := mul_le_mul_of_nonneg_left hGX w579870
    have e0 : 0 ≤ 2 * ((s : ℝ) + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left e1 e0]
  have w151554 : ((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    push_cast
    ring
  have w034129 : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J -
      ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
        Real.log (w285502 T) ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    rw [w752375, w495274, w151554]
    have hJt : (d : ℝ) * J / (2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1)) =
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [w513829]
      have : ((n : ℝ) + R + 1) ≠ 0 := by positivity
      field_simp
    rw [hJt]
    have w936455 : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by positivity
    have g1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (w075691 n R d * w111614 K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * w111614 K h₁) ≤
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [le_div_iff₀ w936455]
      linarith
    have g2 : (d : ℝ) * h / ((s : ℝ) + 1) + Real.log (w285502 T) ≤ d * w938749 := by
      have e1 := mul_le_mul_of_nonneg_left w243978 w579870
      have e2 : (d : ℝ) * (Real.log (w285502 T) / d) = Real.log (w285502 T) := by
        field_simp
      rw [mul_add, e2, ← mul_div_assoc] at e1
      linarith
    have w731638 : (d : ℝ) * h / (2 * ((s : ℝ) + 1)) = (d : ℝ) * h / ((s : ℝ) + 1) / 2 := by
      field_simp
    have w969539 := mul_le_mul_of_nonneg_left w403742 hm0
    rw [w480489] at w969539
    linarith [w317757, g1, g2, w731638, w969539]
  have hvol : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J - w940780 T a' ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    have := w846198 T a'
    linarith
  have hfin : ∀ v ∈ T, ∀ (I : Fin (n.choose (n - k))) (c' : Fin (n.choose (n - k) - 1)),
      v (w577833 (w602963 L w321595 (n - k)) (finFunctionFinEquiv (w461042 v)) I
        fun j => ((y' c' j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
    intro v w573381 I c'
    rw [w061973 hCB L w321595 (n - k) (w461042 v) (w821403 v w573381)]
    obtain ⟨J, w513829, -, hyc⟩ := w100784 c'
    change v ((w976337 (n - k) (w536684 L (w461042 v)) *ᵥ y c') I) ≤ _
    rw [hyc, ← (hCB K n (n - k) (w536684 L (w461042 v)) (w536684 L (w461042 v))).2.2]
    have w557112 := w641463 K v.1 (fun p q => FinitePlace.add_le v p q) (n - k)
      (Matrix.of fun i b' => (w536684 L (w461042 v) *ᵥ g (J.orderEmbOfFin w513829 b')) (w988794 n (n - k) I
          i))
      (fun i => w131120 v ^ (-(a v (w988794 n (n - k) I i) : ℤ)))
      (fun i b' => (w734549 (J.orderEmbOfFin w513829 b')).2 v w573381 _)
    calc v (v633096 (fun b' => w536684 L (w461042 v) *ᵥ g (J.orderEmbOfFin w513829 b')) I)
        = v.1 (Matrix.of fun i b' =>
            (w536684 L (w461042 v) *ᵥ g (J.orderEmbOfFin w513829 b')) (w988794 n (n - k) I i)).det := rfl
      _ ≤ _ := w557112
      _ = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
        simp only [w131120, _root_.zpow_neg, _root_.zpow_natCast, a']
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have w285666 : (w939421 (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) *
      w758976 (w602963 L w321595 (n - k)) ≤ J := by
    have w705702 : (w939421 (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) = w099001 := by
      rw [Nat.choose_symm hk.le]
    rw [w705702]
    have hB : w715702 (w602963 L w321595 (n - k)) ≤ (n - k).factorial * Real.exp ((n - k : ℕ) *
        h₁) :=
      w114760 hL hh₁ (n - k)
    have hB1 : 1 ≤ w715702 (w602963 L w321595 (n - k)) := le_max_left _ _
    have w837082 : Real.log (w715702 (w602963 L w321595 (n - k))) ≤
        Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * h₁ := by
      have := Real.log_le_log (by linarith) hB
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
      exact this
    have hpn : ((n - k : ℕ) : ℝ) * h₁ ≤ n * X :=
      mul_le_mul (by exact_mod_cast Nat.sub_le n k) w190960 hh₁ (Nat.cast_nonneg _)
    have w581550 : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
    have w502788 : w758976 (w602963 L w321595 (n - k)) ≤ 2 * ((n.factorial : ℝ) + 1) * X := by
      unfold w758976
      have w330112 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
      have w622047 : (n : ℝ) * X ≤ n.factorial * X := mul_le_mul_of_nonneg_right w581550 (by linarith)
      have w092675 : 1 + Real.log |(discr K : ℝ)| ≤ X := by
        simp only [hX, w111614]
        linarith
      linarith
    calc (w099001 : ℝ) * w758976 (w602963 L w321595 (n - k)) ≤ w099001 * (2 * ((n.factorial : ℝ) + 1) * X) :=
          mul_le_mul_of_nonneg_left w502788 w665674
      _ = 2 * (((n.factorial : ℝ) + 1) * w099001) * X := by ring
      _ ≤ 2 * w265480 * X := by
          have := mul_le_mul_of_nonneg_right w152098 (show (0 : ℝ) ≤ X by linarith)
          linarith
      _ ≤ 2 * h := by linarith
      _ ≤ J := by
          rw [w513829]
          have : (2 : ℝ) ≤ (n : ℝ) + R + 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          exact mul_le_mul_of_nonneg_right this w767044.le
  have hres := hH (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u (w976677 hk
      w578897)
    K hd (w602963 L w321595 (n - k)) (w194168 L w321595 (n - k)) T
    (fun w => finFunctionFinEquiv (w254510 w)) (fun v => finFunctionFinEquiv (w461042 v)) y' w701061 c a' J hc1
    (fun w I c' => by
      rw [w354342, w061973 hCB L w321595 (n - k) (w254510 w) (w068060 w)]
      exact hwy w I c')
    hfin hvol w285666 ξ w218222 w786090
  rw [w336783, w748487] at hres
  exact hres
end w403962.w560503
