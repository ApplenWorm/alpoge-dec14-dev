import P.M73982

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400

theorem w633035 : w635892 := by
  intro w763812 w814129 w758559 A d n S b C J t Q pre
  have w338832 : v902892.w379816 := by
    have h := w763812.fib; unfold v902892.w767159 at h; casesm* _ ∧ _; assumption
  have w328941 : v902892.w134188 := by
    have h := w763812.fib; unfold v902892.w767159 at h; casesm* _ ∧ _; assumption
  have w930656 : v902892.w415856 := by
    have h := w763812.fib; unfold v902892.w767159 at h; casesm* _ ∧ _; assumption
  have w780057 : w422924 := by
    have h := w763812.rep; unfold w552555 at h; casesm* _ ∧ _; assumption
  have w133295 : w127549 := by
    have h := w763812.rep; unfold w552555 at h; casesm* _ ∧ _; assumption
  have w435810 : w702482 := by
    have h := w763812.w454235; unfold w564478 at h; casesm* _ ∧ _; assumption
  have w081872 : w482867 := by
    have h := w763812.w454235; unfold w564478 at h; casesm* _ ∧ _; assumption
  have w482491 : v902892.w332632 := w763812.w587498
  have hpb := w814129 S b C J t Q pre
  have w700263 := w758559 S b C J t Q pre
  intro σ _ _ Z z α γ a y hc
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.w118401
  have w146387 : (1 : ℝ) ≤ Q := by linarith
  have w404545 : 4000 ≤ t := hpb.1
  have w038255 : 1 ≤ t := by linarith
  have hJ1 : 1 ≤ J := by linarith [pre.w641148.w144903]
  have w605702 : t ^ b ≤ (S.lam : ℝ) := by rw [pre.num.lam]; exact Nat.le_ceil _
  have w763973 : 8 * (Q : ℝ) ^ 60 ≤ t :=
    calc 8 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Q : ℝ) ^ 61 := by ring
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ w146387 (by norm_num)
      _ ≤ t := pre.w115822
  have w802162 : t ≤ t ^ b := le_self_pow₀ w038255 (by have := pre.w641148.w233750; omega)
  have w666504 : ((Q ^ 122 : ℕ) : ℝ) ≤ t := by
    push_cast
    exact (pow_le_pow_right₀ w146387 (by norm_num)).trans pre.w115822
  have w578897 : (1 : ℝ) ≤ ((Q ^ 122 : ℕ) : ℝ) := by push_cast; exact one_le_pow₀ w146387
  have hρ : ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have w270717 : (w997149 S b J t Q).w485201 60 = (S.lam : ℝ) / (Q : ℝ) ^ 60 := rfl
  have w036682 : 2 + √(12 * ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) + 8) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 :=
    w579615 pre.w641148.w233750 (one_le_pow₀ w146387) w763973 w605702 hρ (Nat.cast_nonneg _)
  have w092435 : 1 + (S.lam : ℝ) * √((n : ℝ) / ((Q ^ 122 : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
    refine w674176 (by positivity) (by linarith) (Nat.cast_nonneg _) ?_ (by linarith)
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast pre.w804391
    have e1 : (((Q : ℝ) ^ 60) ^ 2) = (Q : ℝ) ^ 120 := by rw [← pow_mul]
    have e2 : ((Q ^ 122 : ℕ) : ℝ) = (Q : ℝ) ^ 120 * (Q * Q) := by push_cast; ring
    rw [e1, e2]
    have h0 : 0 ≤ (Q : ℝ) ^ 120 := by positivity
    generalize (Q : ℝ) ^ 120 = X at h0 ⊢
    have : (n : ℝ) * 4 ≤ Q * Q := by nlinarith
    nlinarith

  have hy : A.w152852 y := hc.w460362.1.1
  let N : Fin (Q ^ 122) → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have w440724 : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have w800749 : Function.Injective N := fun v w hvw => by
    simp only [N] at hvw; exact Fin.ext (by omega)
  have w729679 : ∀ v, |N v| ≤ ((Q ^ 122 : ℕ) : ℤ) := fun v => by
    have := v.isLt
    simp only [N]; rw [abs_le]; constructor <;> omega
  have w119855 : 1 ≤ Q ^ 122 := Nat.one_le_pow _ _ (by have := pre.w118401; omega)
  obtain ⟨F⟩ := w338832 Z z α γ y ⌊t ^ (b + 16)⌋₊ (Q ^ 122) (Q ^ 122) N 0 hc.w024166 hc.ne w800749 w729679 w119855 hy hc.w456294.1
  have w112801 : ∀ u : ℕ, F.v364617 ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by have := w440724 v; simp only [mul_one]; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    hc.sum.trans (((pow_le_pow_right₀ w146387 (by norm_num : 28 ≤ 200)).trans pre.w115822).trans
      (le_self_pow₀ w038255 (by norm_num)))
  have w077346 : 0 < Q ^ 122 ∧ ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 9 := ⟨w119855, w666504.trans (le_self_pow₀ w038255 (by norm_num))⟩
  have w269224 : ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 10 := w666504.trans (le_self_pow₀ w038255 (by norm_num))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    w482491 F S b C J t a _ _ _ ((u : ℤ), 1) pre.num pre.w641148 pre.w054410 hc.ne hc.w024166.1 hy hc.w460362.2 hsum hc.w281353 w077346
      w269224 hρ hc.w456294.2 (w112801 u) (w241281 hJ1 hu)
  have hπ' : 2 * 0 + 2 * ((Q ^ 122 : ℕ) : ℝ) * Real.exp (z γ - z α) ≤ 2 * J ^ (-1 / 2 : ℝ) := by
    have hx : z γ - z α ≤ -t ^ 2 := by
      have := hc.w938749; change z γ + t ^ 2 ≤ z α at this; linarith
    have := w734379 w404545 hJ1 hpb.2.2.2.2 w666504 hx
    linarith
  refine ⟨fun u => F.v892529 ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  ·
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have hff := w328941 F S ((u : ℤ), 1) hy (w112801 u)
    refine ⟨⟨hff.1, w904492.w327685.mono hff.2.1 (le_trans w700263.nodes.2.1 (Nat.le_mul_of_pos_left _ (by norm_num))), ?_⟩, ?_⟩
    · change d.D _ ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast; nlinarith [sq_nonneg J]
    · have h1 := w133295 S _ a _ _ _ _ ((Q ^ 122 : ℕ) : ℝ≥0) hrep
      rw [smul_inv_smul₀ (by positivity)] at h1
      refine w780057 S _ _ _ _ _ _ _ _ _ h1 ?_ ?_ ?_
      · rw [NNReal.coe_natCast, w270717]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      · change ((98 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) - _
        simp only [Nat.cast_ofNat]; linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        have : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        push_cast; linarith

  ·
    obtain ⟨τ₀, w551961, w441409, w408700⟩ := w930656 F S hy
      (le_trans (by have := pre.w118401; omega) (Nat.le_self_pow (by norm_num) Q)) w440724
    have w446516 : F.v764731 S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simp [Real.exp_nonneg])).1
    have w892596 := w081872 S τ₀ (J ^ (3 / 2 : ℝ)) 1 w551961 one_pos fun s => (w441409 s).trans w446516
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ J ^ 6 := by
      rw [div_one]
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 := le_trans (by linarith [pre.w641148.w144903]) (le_self_pow₀ hJ1 (by norm_num))
      have e : J ^ 6 = J ^ 2 * J ^ 4 := by ring
      nlinarith [sq_nonneg J]
    have hX : w225675 (F.v892529 (0, 1)).w219048 ≤ ((Q ^ 122 * ⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) :=
      w339620.w257955 (w328941 F S (0, 1) hy (w112801 0)).2.1
    rw [Nat.cast_mul] at hX
    have w123109 : w225675 (F.v892529 (0, 1)).w219048 / ((Q ^ 122 : ℕ) : ℝ) ≤ ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; linarith [mul_comm ((Q ^ 122 : ℕ) : ℝ) ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ)]
    refine w435810 S _ _ _ _ w892596 hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [w903466.zero_smul']
    · have w573381 : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        haveI := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := w408700 q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [w573381, NNReal.coe_natCast] at hs
      refine hs.trans ?_
      rw [w270717]
      exact w414485 (Nat.one_le_cast.2 hm) w578897 w123109 (Nat.cast_nonneg _) (w551961 q) hq w036682

end w439130.E.w816080
