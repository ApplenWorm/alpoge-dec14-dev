import P.M06427
import P.M14982
import P.M86422
import P.M68949
import P.M45228
import P.M50034
import P.M15187
import P.M95738
import P.M93854
import P.M16133
import P.M05238

set_option autoImplicit false

noncomputable section
namespace w810138.N
open w810138.w052580 w439130.w611278 Matrix Complex MvPolynomial

theorem w927692 : w960567.w958583 fun g => 2 * w530582 g (v040221 g) := by
  have h := w319391 _
    (fun g c => max (w960567.w249641 g c) (w530582 g (v040221 g))) w998996 w276103
    (fun g c hc M hM => w309855 g c hc M ((le_max_left _ _).trans hM))
    (w806382 w998996 w317927
      w677155)
  convert h using 3 with g
  rw [max_eq_right (show _ ≤ w530582 g (v040221 g) from w624035.w893206 g (w546157 g)), max_eq_left (Nat.succ_pos _)]

theorem w915894 : w960567.w490670 w969275 := by
  have h := w591463 _ (fun g c => max (w960567.w119285 g c) (w111859 g (v040221 g)))
    w998996 w276103 w317927 w677155
    fun g c hc M hM => w976390 g c hc M ((le_max_left _ _).trans hM)
  have h' : w960567.w224569 fun g => 2 * w111859 g (v040221 g) := by
    convert h using 3 with g
    rw [max_eq_right (show _ ≤ w111859 g (v040221 g) from w624035.w251850 g (w546157 g)), max_eq_left (Nat.succ_pos _)]
  exact w126282 _ _ (w198763 w677155)
    (w977331 w998996 w301335) w927692 w677155 h'
    w300926 w766040
    (w260579 w124467 w064038)
    w168237

theorem w973435 (g M n : ℕ) (hn : 0 < n) (hM : w111859 g n ≤ M) : w778139 g M n := by
  haveI : NeZero M := ⟨by unfold w111859 at hM; omega⟩
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w911673 : (1 : ℝ) ≤ (6 * (n : ℝ) ^ 2) ^ g := one_le_pow₀ (by nlinarith)
  rintro τ ⟨hτ, r1, r2, w080042, w773159⟩
  obtain ⟨⟨c', w456038⟩, w475049, w303567⟩ := w802759 g (1 / n) (by positivity) M ((w624035.w251850 g hn).trans hM) _ w911673
    (fun c => tsum_le_of_sum_le' (by positivity) (w624035.w500493 hn
      (by have : 0 ≤ Real.pi * (1 / (n : ℝ)) ^ 2 := by positivity
          linarith)
      (fun i => by positivity) fun i => (div_le_one hM').2 (Nat.cast_le.2 (c.1 i).2.le))) τ
    ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), w080042, w773159⟩
  have e : (v989340 g n : ℝ) = ((6 * (n : ℝ) ^ 2) ^ g) ^ 4 ^ g + 32 * n := by rw [v989340, ← pow_mul]; push_cast; rfl
  have h7 := le_self_pow₀ w911673 (by positivity : 4 ^ g ≠ 0)
  have hδ : 1 / (v989340 g n : ℝ) ≤ min (1 / 2) (Real.pi * (1 / n) / 32) := by
    refine (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 32 * n) (by linarith)).trans
      (le_min (one_div_le_one_div_of_le two_pos (by linarith)) ?_)
    rw [show Real.pi * (1 / (n : ℝ)) / 32 = Real.pi / (32 * n) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
  refine ⟨⟨v157470.symm c', hδ.trans ?_⟩, fun i => ?_, fun T hT => ?_⟩
  · rwa [w243383, norm_mul, w664587, one_mul, Equiv.apply_symm_apply]
  · rw [w243383, norm_mul, w664587, one_mul]; linarith [w475049 (v157470 i)]
  · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => w664587 i, one_mul, w498016]
    refine (w303567 _ ((w418897 T).1 (w052368.1 hT))).trans ?_
    rw [Finset.card_map, w394781 (w052368.1 hT)]
    have w592256 : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => le_trans (by positivity) (r1 i)
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hδ w592256)))
      (Real.exp_pos _).le (Nat.cast_nonneg _)

theorem w881349 : w686423 := by
  intro g n M hn hM hd
  haveI : NeZero M := ⟨hM.ne'⟩
  have w175369 : w969275 g ∣ M := ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans hd
  have w485701 : 4 ∣ M := dvd_trans ⟨w530582 g (v040221 g) * w111859 g (v040221 g), by rw [w969275]; ring⟩ w175369
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ w485701
  have h₁ := w973435 g M n hn (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd))
  have h₂ := (w915894 g).2 M hM w175369
  have h₃ := w015186 g M hM (((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans hd)
  have h₄ := (w916341 g 2 le_rfl).2 M hM w485701 d2
  have h₅ := (w927692 g).2 M hM ((dvd_mul_right _ _).trans w175369)
  refine ⟨w485701, ⟨w609646, fun T hT => w394781 (w052368.1 hT), w272890 d2, w916053 w485701,
    ⟨_, _, one_div_pos.2 (Nat.cast_pos.2 (by unfold v989340; positivity)), h₁⟩, ?_, ?_, ?_, w149450 h₅⟩, h₁⟩
  · rintro x ⟨T, hT, hx⟩ hP
    obtain ⟨τ, hτ, s, e⟩ := h₂ (tow151962 x) (fun P w022361 => by
        show eval (tow151962 x) P = 0
        rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨Q, hQ, w137746⟩ := v818778.w254252 (homogeneousComponent_isHomogeneous k P) (tow151962 (g := g) (M := M))
        refine (w137746 x).trans (hP k Q hQ fun τ hτ => (w137746 _).symm.trans ?_)
        show eval (tow151962 (w814753 M τ)) _ = 0
        rw [w498016]
        exact w747929 P _ (fun s => w022361 _ ⟨τ, hτ, s, rfl⟩) k)
      ⟨_, (w418897 T).1 (w052368.1 hT), fun h0 => hx (by rw [prod_eq, h0, mul_zero])⟩
    have e' : x = s • w814753 M τ := w276592 (by rw [map_smul, w498016]; exact e)
    refine ⟨τ, hτ, s, fun h0 => hx ?_, e'⟩
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [w394781 (w052368.1 hT)]; positivity)
    exact Finset.prod_eq_zero hi (by rw [e', h0, zero_smul, Pi.zero_apply])
  · intro τ hτ τ' hτ' hp
    obtain ⟨κ, hκ, w977435⟩ := (w294847 τ τ').1 hp
    obtain ⟨γ, hγ, hcg, e⟩ := h₃ τ τ' hτ hτ' ⟨κ, hκ, w977435⟩
    refine ⟨⟨γ, hγ⟩, Subgroup.subset_closure fun σ hσ => (w294847 _ _).2 ?_, e⟩
    obtain ⟨ε, hε, ht⟩ := h₄ γ hγ hcg
    obtain ⟨A, h, h0, e1⟩ := ht τ hτ
    obtain ⟨A', h', w918091, e2⟩ := ht σ hσ
    refine ⟨h' 0 * (κ / h 0), mul_ne_zero (w918091 0) (div_ne_zero hκ (h0 0)), funext fun c => ?_⟩
    obtain ⟨c', hc', hn⟩ := w040287 w949397.w556755 g M τ c hM d2 hτ
    have w456038 := e1 0 c'
    have w475049 := e2 0 c
    rw [mulVec_zero] at w456038 w475049
    have w303567 : κ * w667951 M τ c' = h 0 * ε c' * w667951 M τ c' := by
      rw [← e] at w456038
      exact (congrFun w977435 c').symm.trans w456038
    have w824431 : ε c = κ / h 0 := by
      rw [hε c c' hc', mul_right_cancel₀ hn w303567, mul_div_cancel_left₀ _ (h0 0)]
    rw [w824431] at w475049
    exact w475049
  · intro γ hγ
    obtain ⟨τ, hτ, w559697⟩ := w962030 g
    obtain ⟨δ, hδ, hcg, e⟩ := h₃ τ (v089970 γ.1 τ) hτ (w893077 g _ _ γ.2 hτ).2
      ((w294847 _ _).1 (w809356 hγ τ hτ))
    let d : w467740 g := ⟨δ, hδ⟩
    have hM' := w543235 g
    have hfix : w004090 (d⁻¹ * γ).1 τ = τ := by
      rw [show w004090 (d⁻¹ * γ).1 τ = w004090 d⁻¹.1 (v089970 γ.1 τ) from (hM' _ _ _ d⁻¹.2 γ.2 hτ).1, e,
        ← show w004090 (d⁻¹ * d).1 τ = w004090 d⁻¹.1 (w004090 δ τ) from (hM' _ _ _ d⁻¹.2 hδ hτ).1,
        inv_mul_cancel]
      exact w262558 g τ
    have w609581 : γ.1 = δ * (d⁻¹ * γ).1 := congrArg Subtype.val (mul_inv_cancel_left d γ).symm
    rw [mul_comm M 2] at hcg
    rcases w559697 _ (d⁻¹ * γ).2 hfix with h1 | h1
    · left; rw [w609581, h1, mul_one]; exact hcg
    · right; rw [w609581, h1]
      intro i j
      have : δ * -1 - -1 = -(δ - 1) := by simp only [mul_neg, mul_one, neg_sub]; abel
      rw [this, Matrix.neg_apply]
      exact (hcg i j).neg_right

theorem w881023 : w938703 := by
  intro g L hL hd σ k hk τ hτ
  have w485701 : 4 ∣ L := dvd_trans ⟨w530582 g (v040221 g) * w111859 g (v040221 g), by rw [w969275]; ring⟩ hd
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  obtain ⟨⟨k', hk'⟩, t, w568829⟩ := w463359 (L := 2 * L ^ 2) (by positivity) k
  have w681501 : (k : ℂ) = k' + 2 * L ^ 2 * t := by exact_mod_cast w568829
  have hσ : ∀ n : ℤ, σ (ex (n / (2 * L ^ 2))) = ex (n * k / (2 * L ^ 2)) := by
    intro n
    rw [div_eq_mul_one_div, w228187, map_zpow₀, hk, ← w228187, mul_div_assoc]
  have w378092 : σ (w281611 L 1) = w281611 L k' := by
    have e1 : w281611 L 1 = ex ((2 : ℤ) / (2 * L ^ 2)) := by
      rw [w281611, ex]; congr 1; push_cast; field_simp
    rw [e1, hσ, w281611, ex, exp_eq_exp_iff_exists_int]
    refine ⟨2 * t, ?_⟩
    rw [w681501]; push_cast; field_simp
  have hcop : Nat.Coprime k' L := by
    have hp : IsPrimitiveRoot (w281611 L 1) (L ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (L ^ 2) (by positivity)
      simpa [w281611] using this
    have hq := hp.map_of_injective (f := σ) σ.injective
    have e : w281611 L k' = w281611 L 1 ^ k' := by
      rw [w281611, w281611, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [w378092, e] at hq
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self L two_ne_zero)
      ((hp.pow_iff_coprime (by positivity) k').1 hq)
  obtain ⟨w, hw⟩ := w691043 g L hL k' hcop
  have hε : ∀ c : w935068 g L, w566588 L k' c ≠ 0 := fun c => exp_ne_zero _
  obtain ⟨T, hT, hχ⟩ := w105417 g L hL w485701 τ hτ
  have hχ' : ∀ c ∈ T, w667951 L τ c ≠ 0 := by
    rw [w787330, map_prod, Finset.prod_ne_zero_iff] at hχ
    exact fun c hc => by simpa [w453003] using hχ c hc
  obtain ⟨τ', hτ', s, e⟩ := (w915894 g).2 L hL hd
    (fun c => σ (w667951 L τ (w.symm c)) / w566588 L k' (w.symm c))
    (fun P hP => by
      have := w362637 g L hL σ k' hcop w378092 w hw τ hτ 0 (rename Sum.inl P) (by
        rintro _ ⟨ρ, hρ, z, s, r, rfl⟩
        have := hP _ ⟨ρ, hρ, s, rfl⟩
        rw [aeval_rename]
        exact this)
      rw [eval_rename] at this
      exact this)
    ⟨_, w331960 g L hL k' w485701 hcop w hw T hT, by
      rw [w787330, map_prod, Finset.prod_map, Finset.prod_ne_zero_iff]
      intro c hc
      simpa [hε] using hχ' c hc⟩
  have e' : ∀ c, σ (w667951 L τ c) = w566588 L k' c * (s * w667951 L τ' (w c)) := by
    intro c
    have := congrFun e (w c)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, w453003] at this
    rw [← this, mul_div_cancel₀ _ (hε c)]
  refine ⟨τ', hτ', s, fun h0 => ?_, fun y => ?_⟩
  · obtain ⟨c, hc, -⟩ := hT.2.2.2 (show ((0, 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈ _ from fun j => by simp)
    have := e' c
    rw [h0, zero_mul, mul_zero, map_eq_zero] at this
    exact hχ' c hc this
  · choose a p hp using fun j => w463359 hL (-y (.inr j))
    choose b q hq using fun j => w463359 hL (y (.inl j))
    have hp' : ∀ j, -(y (.inr j) : ℂ) = (a j : ℕ) + L * p j := fun j => by exact_mod_cast hp j
    have hq' : ∀ j, (y (.inl j) : ℂ) = (b j : ℕ) + L * q j := fun j => by exact_mod_cast hq j
    have w679534 : ∀ j, ((fromBlocks (k • 1) 0 0 1 : v460876 g ℤ) *ᵥ y) (.inl j) = k * y (.inl j) := by
      intro j; simp [fromBlocks_mulVec, smul_mulVec]
    have yr : ∀ j, ((fromBlocks (k • 1) 0 0 1 : v460876 g ℤ) *ᵥ y) (.inr j) = y (.inr j) := by
      intro j; simp [fromBlocks_mulVec]
    have hdm : ∀ j, ((k' * (b j : ℕ) % L : ℕ) : ℂ) + L * ((k' * (b j : ℕ) / L : ℕ) : ℂ) = k' * (b j : ℕ) :=
      fun j => by exact_mod_cast Nat.mod_add_div (k' * (b j : ℕ)) L
    rw [w416130 τ _ (a, b) p q (fun j => by push_cast; field_simp; linear_combination hp' j)
        (fun j => by push_cast; field_simp; linear_combination hq' j),
      w416130 τ' _ (w (a, b)) p (fun j => ((k' * (b j : ℕ) / L : ℕ) : ℤ) + 2 * L * t * (b j : ℕ) + k * q j)
        (fun j => by
          rw [hw, yr]; show _ = ((a j : ℕ) : ℂ) / L + _
          push_cast; field_simp; linear_combination hp' j)
        (fun j => by
          rw [hw, w679534]; show _ = ((k' * (b j : ℕ) % L : ℕ) : ℂ) / L + _
          have := hdm j
          generalize (k' * (b j : ℕ) % L : ℕ) = u at this ⊢
          generalize (k' * (b j : ℕ) / L : ℕ) = v at this ⊢
          push_cast; field_simp
          linear_combination (k : ℂ) * hq' j - this + ((b j : ℕ) : ℂ) * w681501),
      map_mul, e']
    have e1 : ∑ j, (((((y (.inr j) : ℚ) / L : ℚ)) : ℂ) * ((((y (.inl j) : ℚ) / L : ℚ)) : ℂ) / 2 +
        ((a j : ℕ) : ℂ) / L * q j) =
        ((∑ j, (y (.inr j) * y (.inl j) + 2 * L * (a j : ℕ) * q j) : ℤ) : ℂ) / (2 * L ^ 2) := by
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e1, hσ, ← mul_assoc, mul_left_comm]
    congr 2
    rw [w566588, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-∑ j, 2 * t * (a j : ℕ) * (b j : ℕ), ?_⟩
    simp only [w679534, yr, hw, w935257]
    rw [← mul_add, mul_comm _ (2 * (Real.pi : ℂ) * I), ← mul_add]
    congr 1
    rw [Int.cast_neg, Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize (k' * (b j : ℕ) / L : ℕ) = v
    push_cast; field_simp; ring

end w810138.N
