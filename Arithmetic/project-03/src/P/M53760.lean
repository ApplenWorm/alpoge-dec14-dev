import P.M16422
import P.M59128
import P.M55551

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

private theorem w893363 (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

theorem w910022 (w418712 : w572932) {s t : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} {β' : Fin t → ℂ} {Q' : Fin t → ℂ[X]} (hβ : Function.Injective β)
    (w814361 : ∀ i, β i ≠ 0) (hQ : ∀ i, Q i ≠ 0) (hβ' : Function.Injective β')
    (w512833 : ∀ j, β' j ≠ 0) (hsum : ∀ m, w321188 β Q m = w321188 β' Q' m) (i : Fin s) :
    ∃ j, β' j = β i ∧ Q' j = Q i := by
  classical
  set S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β' with hS
  have w265939 : ∀ i', β i' ∈ S := fun i' =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have w723707 : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ[X], P = fun b =>
      (∑ i' ∈ Finset.univ.filter (fun i' => β i' = b), Q i') -
        ∑ j ∈ Finset.univ.filter (fun j => β' j = b), Q' j := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin S.card → ℂ, γ = fun a => ((S.equivFin.symm a : S) : ℂ) := ⟨_, rfl⟩
  have w570326 : Function.Injective γ := fun a b h =>
    S.equivFin.symm.injective (Subtype.ext (by rw [hγ] at h; exact h))
  have w528902 : ∀ a, γ a ≠ 0 := by
    intro a
    have hmem : γ a ∈ S := by rw [hγ]; exact (S.equivFin.symm a).2
    rw [hS, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
    rcases hmem with ⟨i', _, hi'⟩ | ⟨j, _, hj⟩
    · rw [← hi']; exact w814361 i'
    · rw [← hj]; exact w512833 j
  have w423081 : ∀ {u : ℕ} (b' : Fin u → ℂ) (R' : Fin u → ℂ[X]), (∀ j, b' j ∈ S) → ∀ m : ℕ,
      ∑ b ∈ S, (∑ j ∈ Finset.univ.filter (fun j => b' j = b), R' j).eval (m : ℂ) * b ^ m =
        w321188 b' R' m := by
    intro u b' R' hb' m
    rw [w321188, ← Finset.sum_fiberwise_of_maps_to (g := b') (t := S) (fun j _ => hb' j)
      (fun j => (R' j).eval (m : ℂ) * b' j ^ m)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Polynomial.eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  have hP0 : ∀ m : ℕ, w321188 γ (fun a => P (γ a)) m = 0 := by
    intro m
    have h1 : w321188 γ (fun a => P (γ a)) m = ∑ b ∈ S, (P b).eval (m : ℂ) * b ^ m := by
      rw [w321188, hγ]
      exact (Equiv.sum_comp S.equivFin.symm
        (fun x : S => (P x).eval (m : ℂ) * (x : ℂ) ^ m)).trans
        (Finset.sum_coe_sort S (fun b => (P b).eval (m : ℂ) * b ^ m))
    rw [h1, hP]
    simp only [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib]
    rw [w423081 β Q w265939 m, w423081 β' Q' w723707 m, hsum m, sub_self]
  have hz := w418712 S.card γ (fun a => P (γ a)) w570326 w528902 hP0
  have hPi : P (β i) = 0 := by
    have h1 := hz (S.equivFin ⟨β i, w265939 i⟩)
    rw [hγ] at h1
    simpa only [Equiv.symm_apply_apply] using h1
  have hQi : ∑ i' ∈ Finset.univ.filter (fun i' => β i' = β i), Q i' = Q i := by
    rw [Finset.sum_eq_single i]
    · intro i' hi' w713276
      exact absurd (hβ (Finset.mem_filter.1 hi').2) w713276
    · intro hi
      exact absurd (by simp : i ∈ Finset.univ.filter fun i' => β i' = β i) hi
  have heq : ∑ j ∈ Finset.univ.filter (fun j => β' j = β i), Q' j = Q i := by
    have h1 := hPi
    rw [hP] at h1
    simp only at h1
    rw [hQi, sub_eq_zero] at h1
    exact h1.symm
  by_cases hex : ∃ j, β' j = β i
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j, hj, ?_⟩
    rw [← heq, Finset.sum_eq_single j]
    · intro j' hj' w713276
      exact absurd (hβ' ((Finset.mem_filter.1 hj').2.trans hj.symm)) w713276
    · intro hj'
      exact absurd (by simp [hj] : j ∈ Finset.univ.filter fun j' => β' j' = β i) hj'
  · exfalso
    push Not at hex
    rw [Finset.filter_false_of_mem (fun j _ => hex j), Finset.sum_empty] at heq
    exact hQ i heq.symm

theorem w045229 (w418712 : w572932) (w914480 : w816185)
    {B N : ℕ → ℕ → ℕ} (hF : w689213 B) (hS : w691623 N) :
    w662842 (w183705 B N) (w441640 B) := by
  intro k H a u hu r hr s β Q w365541 w944301 M hM
  classical
  obtain ⟨K, _, _, σ, τ, w795580, hτ, w005232⟩ := hF k H a u hu
  obtain ⟨t, w304611, w374916, w516666, hD0, w826361, w480332, hQb, w197104⟩ := w005232 r hr
  obtain ⟨w725415, -, -⟩ := w914480 k H a u hu r hr s β Q w365541
  have w159470 : ∀ i, ∃ j, σ (w304611 j) = β i ∧ C (σ w516666)⁻¹ * (w374916 j).map σ = Q i := fun i =>
    w910022 w418712 w365541.1 w365541.2.1 w365541.2.2.1 w197104.1 w197104.2.1
      (fun m => (w365541.2.2.2 m).symm.trans (w197104.2.2.2 m)) i
  choose f w509041 w606310 using w159470
  have w409975 : ∀ i j, (Q i).coeff j = σ ((w374916 (f i)).coeff j * w516666⁻¹) := by
    intro i j
    rw [← w606310 i, coeff_C_mul, coeff_map, map_mul, map_inv₀]
    ring
  have w774704 : ∀ x : K, w091271 (B k H) x → w321066 x ≤ B k H := by
    intro x hx
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    have h1 : w091271 ((B k H : ℝ) + 1) x :=
      ⟨hx.1, fun σ' => (hx.2 σ').trans (by linarith)⟩
    have h2 := w275519 K 1 ((B k H : ℝ) + 1) ![x] (by linarith)
      (fun j => by fin_cases j; exact h1)
    have h3 : w321066 x = w819823 ![x] := rfl
    have h4 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < B k H + 1)
    rw [h3]
    linarith
  have hmul : ∀ x y : K, w321066 (x * y) ≤ w321066 x + w321066 y :=
    fun x y => (w930033 w070094 K x y).1
  have hinv : ∀ x : K, w321066 x⁻¹ = w321066 x := fun x => by
    simpa using w326956 w070094 K x (-1)
  have w877999 : ∀ i j, w321066 ((w374916 (f i)).coeff j * w516666⁻¹) ≤ 2 * (B k H : ℝ) := by
    intro i j
    have h1 := hmul ((w374916 (f i)).coeff j) w516666⁻¹
    rw [hinv] at h1
    have h2 := w774704 _ (hQb (f i) j)
    have h3 := w774704 _ w826361
    linarith
  obtain ⟨w980798, w500163⟩ : ∃ w980798 : Fin s → K, w980798 = fun i => w304611 (f i) := ⟨_, rfl⟩
  obtain ⟨eK, w185869⟩ : ∃ eK : Fin s → K,
      eK = fun i => (w374916 (f i)).coeff (w146320 β Q) * w516666⁻¹ := ⟨_, rfl⟩
  have w979449 : ∀ i, σ (w980798 i) = β i := fun i => by rw [w500163]; exact w509041 i
  have w789497 : ∀ i, σ (eK i) = (Q i).coeff (w146320 β Q) := fun i => by
    rw [w185869, w409975]
  have hlead : ∀ m, w570454 β Q m =
      (w429092 (fun i => σ (eK i)) (fun i => σ (w980798 i)) (w966123 β) m).re := by
    intro m
    simp only [w570454, w429092, w141269, w979449, w789497]
  have hα0 : ∀ i, w980798 i ≠ 0 := fun i h0 => w365541.2.1 i (by rw [← w979449 i, h0, map_zero])
  have w066438 : ∀ i, w321066 (w980798 i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    have h1 := w774704 _ (w480332 (f i))
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    rw [w500163]; push_cast; linarith
  have w845982 : ∀ i, w321066 (eK i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    rw [w185869]; push_cast; exact w877999 i _
  have hneg : ∃ m₁, (w429092 (fun i => σ (eK i)) (fun i => σ (w980798 i))
      (w966123 β) m₁).re < 0 := by
    obtain ⟨m₁, hm₁⟩ := w944301
    exact ⟨m₁, by rw [← hlead]; exact hm₁⟩
  obtain ⟨m, hm1, w304552, w455733⟩ := w316663 σ τ hτ s (2 * B k H) w980798 eK
    (w966123 β) hα0 w066438 w845982 hneg M
  rw [← hlead] at w455733
  have hs : s ≤ k := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have w789554 : w146320 β Q ≤ k := by
    refine Finset.sup_le fun i _ => ?_
    have h1 : (Q i).natDegree + 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hcard : (w141269 β).card ≤ k :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]; exact hs)
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      obtain ⟨m₁, hm₁⟩ := w944301
      rw [w570454, w141269, Finset.univ_eq_empty, Finset.filter_empty,
        Finset.sum_empty, Complex.zero_re] at hm₁
      exact absurd hm₁ (lt_irrefl 0)
    · exact h0
  refine ⟨m, hm1, ?_, ?_⟩
  · refine lt_of_lt_of_le w304552 (Nat.add_le_add_left ?_ M)
    unfold w441640
    exact le_trans (Finset.le_sup (f := fun d => w500123 s d (2 * B k H))
      (Finset.mem_range.2 (Nat.lt_succ_of_le w795580)))
      (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
        w500123 n d (2 * B k H)) (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  have w426712 : w183705 B N k H ≤ m := hM.trans hm1
  have w194011 : N k H ≤ m := (le_max_left _ _).trans w426712
  have hTm : w376929 s (Module.finrank ℚ K) (2 * B k H) * k * k *
      3 ^ (Module.finrank ℚ K * (2 * B k H)) + 1 ≤ m := by
    refine le_trans (Nat.add_le_add_right ?_ 1) ((le_max_right _ _).trans w426712)
    exact le_trans (Finset.le_sup (f := fun d => w376929 s d (2 * B k H) * k * k *
        3 ^ (d * (2 * B k H))) (Finset.mem_range.2 (Nat.lt_succ_of_le w795580)))
      (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
        w376929 n d (2 * B k H) * k * k * 3 ^ (d * (2 * B k H)))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  set e := w146320 β Q with he
  set ρ := w966123 β with hρ
  set w646213 := w376929 s (Module.finrank ℚ K) (2 * B k H) with hMg
  set Cb : ℝ := (3 : ℝ) ^ (Module.finrank ℚ K * (2 * B k H)) with w155199
  have w916139 : (0 : ℝ) < w646213 := by
    rw [hMg]
    exact Nat.cast_pos.2 (by unfold w376929 w055708; positivity)
  have w619423 : (w646213 : ℝ) * k * k * Cb + 1 ≤ m := by
    rw [w155199]; exact_mod_cast hTm
  have w468104 : 0 ≤ Cb := by rw [w155199]; positivity
  have hm0 : (0 : ℝ) < m := by
    have : (0 : ℝ) ≤ (w646213 : ℝ) * k * k * Cb := by positivity
    linarith
  have w293533 : (1 : ℝ) ≤ m := by
    have : (0 : ℝ) ≤ (w646213 : ℝ) * k * k * Cb := by positivity
    linarith
  have w314729 : ∀ i ∈ w141269 β, ‖β i‖ = ρ := fun i hi => (Finset.mem_filter.1 hi).2
  have w401770 : 0 < ρ := by
    have h1 : ‖β ⟨0, hs0⟩‖₊ ≤ Finset.univ.sup fun i => ‖β i‖₊ :=
      Finset.le_sup (f := fun i => ‖β i‖₊) (Finset.mem_univ _)
    have h2 : ‖β ⟨0, hs0⟩‖ ≤ ρ := by
      rw [hρ, w966123]; exact_mod_cast h1
    exact lt_of_lt_of_le (norm_pos_iff.2 (w365541.2.1 _)) h2
  have w241104 : ∀ i j, ‖(Q i).coeff j‖ ≤ Cb := by
    intro i j
    rw [w409975, w155199]
    refine ((w317386 K).2.2.2.2.2 σ _).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans
      (w893363 (Module.finrank ℚ K * (2 * B k H)))
    push_cast
    exact mul_le_mul_of_nonneg_left (w877999 i j) (Nat.cast_nonneg _)
  obtain ⟨w433116, w858751⟩ : ∃ w433116 : ℂ, w433116 = ∑ i ∈ w141269 β,
      ∑ j ∈ Finset.range e, (Q i).coeff j * (m : ℂ) ^ j * β i ^ m := ⟨_, rfl⟩
  have w350140 : w035868 β Q m m = (m : ℝ) ^ e * w570454 β Q m + w433116.re := by
    have hsplit : ∑ i ∈ w141269 β, (Q i).eval ((m : ℝ) : ℂ) * β i ^ m =
        ((m : ℝ) ^ e : ℝ) * ∑ i ∈ w141269 β, (Q i).coeff e * β i ^ m + w433116 := by
      rw [w858751, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : (Q i).natDegree < e + 1 := by
        rw [he]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (Q i).natDegree) hi)
      rw [Complex.ofReal_natCast, eval_eq_sum_range' hdi, Finset.sum_range_succ, add_mul,
        Finset.sum_mul]
      push_cast
      ring
    rw [w035868, hsplit, Complex.add_re, Complex.re_ofReal_mul]
    rfl
  have w220495 : ∀ i ∈ w141269 β, ∀ j ∈ Finset.range e,
      (m : ℝ) * ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ ≤ Cb * ((m : ℝ) ^ e * ρ ^ m) := by
    intro i hi j hj
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, w314729 i hi]
    have w242643 : (m : ℝ) * (m : ℝ) ^ j ≤ (m : ℝ) ^ e := by
      rw [← pow_succ']; exact pow_le_pow_right₀ w293533 (Finset.mem_range.1 hj)
    have h1 : ‖(Q i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) ≤ Cb * (m : ℝ) ^ e :=
      mul_le_mul (w241104 i j) w242643 (by positivity) w468104
    calc (m : ℝ) * (‖(Q i).coeff j‖ * (m : ℝ) ^ j * ρ ^ m)
        = ‖(Q i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) * ρ ^ m := by ring
      _ ≤ Cb * (m : ℝ) ^ e * ρ ^ m := mul_le_mul_of_nonneg_right h1 (pow_nonneg w401770.le _)
      _ = Cb * ((m : ℝ) ^ e * ρ ^ m) := by ring
  have w220781 : (m : ℝ) * ‖w433116‖ ≤ k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) := by
    have hX : 0 ≤ Cb * ((m : ℝ) ^ e * ρ ^ m) := by positivity
    have hce : ((w141269 β).card : ℝ) * e ≤ k * k := by
      exact_mod_cast Nat.mul_le_mul hcard w789554
    calc (m : ℝ) * ‖w433116‖
        ≤ (m : ℝ) * ∑ i ∈ w141269 β, ∑ j ∈ Finset.range e,
            ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hm0.le
          rw [w858751]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ = ∑ i ∈ w141269 β, ∑ j ∈ Finset.range e,
            (m : ℝ) * ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ w141269 β, ∑ _j ∈ Finset.range e, Cb * ((m : ℝ) ^ e * ρ ^ m) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => w220495 i hi j hj
      _ = ((w141269 β).card : ℝ) * e * (Cb * ((m : ℝ) ^ e * ρ ^ m)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ k * k * (Cb * ((m : ℝ) ^ e * ρ ^ m)) := mul_le_mul_of_nonneg_right hce hX
      _ = k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) := by ring
  have hP0 : 0 < (m : ℝ) ^ e * ρ ^ m := by positivity
  have w575453 : (k : ℝ) * k * Cb < m / w646213 := by
    rw [lt_div_iff₀ w916139]
    linarith
  have h1 : (m : ℝ) * w570454 β Q m ≤ -(ρ ^ m) * (m / w646213) := by
    have h2 : (m : ℝ) * (-(ρ ^ m) / w646213) = -(ρ ^ m) * (m / w646213) := by ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left w455733 hm0.le
  have h3 : (m : ℝ) * w433116.re ≤ k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) :=
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hm0.le).trans w220781
  have h4 : (m : ℝ) ^ e * ((m : ℝ) * w570454 β Q m) ≤
      (m : ℝ) ^ e * (-(ρ ^ m) * (m / w646213)) :=
    mul_le_mul_of_nonneg_left h1 (pow_nonneg hm0.le _)
  have h5 : (m : ℝ) ^ e * ρ ^ m * (k * k * Cb - m / w646213) < 0 :=
    mul_neg_of_pos_of_neg hP0 (by linarith)
  have e1 : (m : ℝ) * w035868 β Q m m =
      (m : ℝ) ^ e * ((m : ℝ) * w570454 β Q m) + (m : ℝ) * w433116.re := by
    rw [w350140]; ring
  have e2 : (m : ℝ) ^ e * (-(ρ ^ m) * (m / w646213)) + k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) =
      (m : ℝ) ^ e * ρ ^ m * (k * k * Cb - m / w646213) := by ring
  have hV : w035868 β Q m m < 0 := by
    have w911673 : (m : ℝ) * w035868 β Q m m < 0 := by linarith
    by_contra hcon
    push Not at hcon
    linarith [mul_nonneg hm0.le hcon]
  have w997474 := hS k H a u hu r hr s β Q w365541 hs0 m w194011
  by_contra hcon
  push Not at hcon
  have hu0 : (0 : ℝ) ≤ u (w558593 k * m + r) := by exact_mod_cast hcon
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hu0 hV.le]

theorem w339928 (w418712 : w572932) (w914480 : w816185)
    (hF : w993394) (hS : w276568) : w120272 := by
  obtain ⟨B, hBc, hB⟩ := hF
  obtain ⟨N, w291209, hN⟩ := hS
  exact ⟨w183705 B N, w441640 B, w772793 hBc w291209,
    w757244 hBc, w045229 w418712 w914480 hB hN⟩

end w439130.v447140.v204334
