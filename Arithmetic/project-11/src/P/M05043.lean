import P.M04381
import P.M55077

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField w439130


section Field
variable {F : Type} [Field F] [NumberField F]

theorem w037021 {ι : Type*} (s : Finset ι) (f : ι → F) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

theorem w969176 {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (E : ℝ)
    (hE : ∀ i j, house (M i j) ≤ E) :
    house M.det ≤ m.factorial * E ^ m := by
  rw [Matrix.det_apply']
  calc house (∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin m), house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i) :=
        house_sum_le_sum_house _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), E ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hε : house ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
          rw [house_intCast]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        calc house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
            ≤ house ((Equiv.Perm.sign σ : ℤ) : F) * house (∏ i, M (σ i) i) := house_mul_le _ _
          _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact w037021 _ _
          _ ≤ ∏ _i : Fin m, E := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => hE _ _
          _ = E ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = m.factorial * E ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem w586124 {N : ℕ} (y : Fin (N - 1) → Fin N → 𝓞 F) (j : Fin N) :
    ((w267720 y j : 𝓞 F) : F) = w267720 (fun b i => ((y b i : 𝓞 F) : F)) j := by
  simp only [w267720, RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

theorem w529109 {N : ℕ} (y : Fin (N - 1) → Fin N → F) (E : ℝ) (hE : ∀ b i, house (y b i) ≤ E)
    (j : Fin N) : house (w267720 y j) ≤ (N - 1).factorial * E ^ (N - 1) := by
  have h1 : house ((-1 : F) ^ (j : ℕ)) = 1 := by
    have : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
    rw [house_pow, this, one_pow]
  unfold w267720
  calc house ((-1 : F) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (w539149 j i)))
      ≤ house ((-1 : F) ^ (j : ℕ)) *
          house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (w539149 j i))) :=
              house_mul_le _ _
    _ = house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (w539149 j i))) := by
      rw [h1, one_mul]
    _ ≤ _ := w969176 _ E fun b i => hE b _

end Field

theorem w954314 (hMN : w770676) (w528673 : w479089) (hP : w950520) :
    w839753 w435140 := by
  intro N q d t u hN F _ _ hd B y hy J w100784 w513829 ξ hξ w573418 w743141
  obtain ⟨w239453, -, -, -, hint, -, w572827, -⟩ := w164605
  have hcoe : ∀ j, ((w267720 y j : 𝓞 F) : F) = w267720 (fun b i => ((y b i : 𝓞 F) : F)) j := w586124 y
  obtain ⟨μ, hμ, w861717⟩ := hMN N F hN (fun b i => ((y b i : 𝓞 F) : F)) hy ξ hξ w573418
  obtain ⟨X, hX⟩ : ∃ X : Fin N → F, X = w267720 (fun b i => ((y b i : 𝓞 F) : F)) := ⟨_, rfl⟩
  rw [← hX] at w861717
  have w070714 : ∀ j, ((w267720 y j : 𝓞 F) : F) = X j := fun j => by rw [hcoe, hX]
  have w419022 : X = μ • ξ := funext fun j => by simp [w861717 j]
  have w822548 : X ≠ 0 := by rw [w419022]; exact smul_ne_zero hμ hξ
  have w711106 : v818239 X = v818239 ξ := by rw [w419022]; exact w239453 F N ξ μ hμ
  obtain ⟨j₁, j₂, hj, hX1, w674471⟩ := w528673 N F hN X w822548
  have w512697 : w267720 y j₁ ≠ 0 := fun h => hX1 (by simpa [h] using (w070714 j₁).symm)
  obtain ⟨a, cc, g, s₀, t₀, M₀, w403562, w610183, w646646, w702196, hr1, w367731, w358853, hcc, w240261, hg, hnorm⟩ :=
    hP d F hd (w267720 y j₁) (w267720 y j₂) w512697
  have w286148 : (![((w267720 y j₁ : 𝓞 F) : F), ((w267720 y j₂ : 𝓞 F) : F)] : Fin 2 → F) = ![X j₁, X j₂] := by
    rw [w070714, w070714]
  obtain ⟨H, hH⟩ : ∃ H, H = v818239 (![X j₁, X j₂] : Fin 2 → F) := ⟨_, rfl⟩
  rw [w286148, ← hH] at w240261 hnorm
  rw [← hH] at w674471
  obtain ⟨S, hS⟩ : ∃ S, S = w730594 F d := ⟨_, rfl⟩
  rw [← hS] at w240261 hnorm hg w702196
  have w579870 : 0 < d := by rw [← hd]; exact Module.finrank_pos
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast w579870
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := (w572827 F 0 0 (fun _ _ => 0) ∅).1
  have w534046 : 0 ≤ Real.log (w715702 B) := Real.log_nonneg (le_max_left _ _)
  have w502788 : 1 ≤ w758976 B := by unfold w758976; linarith
  have hA : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hU : (1 : ℝ) ≤ (u : ℝ) + 1 := by have : (0 : ℝ) ≤ u := Nat.cast_nonneg u; linarith
  have hS0 : 0 ≤ S := by
    rw [hS]; unfold w730594; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w886785 : S ≤ 16 * ((d : ℝ) + 1) ^ 2 * w758976 B := by
    rw [hS]; unfold w730594 w087953 w758976; push_cast
    have h0 : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left
      (show 1 + Real.log |(discr F : ℝ)| ≤ 1 + Real.log |(discr F : ℝ)| + Real.log
          (w715702 B) by linarith) h0
    linarith
  have hc : ((w435140 N q d t u : ℕ) : ℝ) =
      2 * (N.factorial : ℝ) + 64 * (((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N) := by
    unfold w435140; push_cast; ring
  rw [hc] at w513829
  obtain ⟨P, hP'⟩ : ∃ P : ℝ, P = ((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N := ⟨_, rfl⟩
  rw [← hP'] at w513829
  have hfac : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have w895885 : ((d : ℝ) + 1) ^ 2 ≤ P := by
    rw [hP']
    have h1 : ((d : ℝ) + 1) ^ 2 * 1 ≤ ((d : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) * (((u : ℝ) + 1) * N)) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hA
        (one_le_mul_of_one_le_of_one_le hU (by linarith))) (by positivity)
    calc ((d : ℝ) + 1) ^ 2 = ((d : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := h1
      _ = _ := by ring
  have hP0 : 0 ≤ P := le_trans (by positivity) w895885
  have w281186 : 0 < J := by
    have h1 := mul_le_mul (show (2 : ℝ) ≤ 2 * N.factorial + 64 * P by linarith) w502788 (by norm_num)
        (by linarith)
    linarith
  have hm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have w143579 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ P := by
    rw [hP']
    have h1 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 3 :=
      calc (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have h2 : ((u : ℝ) + 1) * ((N : ℝ) - 1) ≤ ((u : ℝ) + 1) * N :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ ((d : ℝ) + 1) ^ 3 * (((u : ℝ) + 1) * N) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have w926895 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ J := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤
        4 * d * (16 * ((d : ℝ) + 1) ^ 2 * w758976 B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      gcongr
    have h2 : 4 * (d : ℝ) * (16 * ((d : ℝ) + 1) ^ 2 * w758976 B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) =
        64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * w758976 B := by ring
    have h3 : 64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * w758976 B ≤
        64 * P * w758976 B := by gcongr
    have h4 : 0 ≤ 2 * (N.factorial : ℝ) * w758976 B := by positivity
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (1 + 1 / (8 * (N : ℝ))) * J := ⟨_, rfl⟩
  have w597482 : 0 ≤ Y := by rw [hY]; exact mul_nonneg (by positivity) w281186.le
  obtain ⟨w763331, w262360⟩ : ∃ w763331 : ℝ, w763331 = Real.log ((N - 1).factorial : ℝ) + ((N - 1 : ℕ) : ℝ) * Y :=
      ⟨_, rfl⟩
  have w659182 : (1 : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have w565345 : 0 ≤ w763331 := by
    rw [w262360]; exact add_nonneg (Real.log_nonneg w659182) (mul_nonneg (Nat.cast_nonneg _) w597482)
  have w716559 : ∀ b i, house (((y b i : 𝓞 F) : F)) ≤ Real.exp Y := fun b i => by
    have h1 := w100784 b i
    rw [← hY] at h1
    unfold v896959.w168457 at h1
    calc house (((y b i : 𝓞 F) : F)) ≤ max 1 (house (((y b i : 𝓞 F) : F))) := le_max_right _ _
      _ = Real.exp (Real.log (max 1 (house (((y b i : 𝓞 F) : F))))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
      _ ≤ Real.exp Y := Real.exp_le_exp.2 h1
  have w393951 : ∀ j, house (X j) ≤ Real.exp w763331 := fun j => by
    rw [hX]
    refine (w529109 _ _ w716559 j).trans (le_of_eq ?_)
    rw [w262360, Real.exp_add, Real.exp_log (by linarith), ← Real.exp_nat_mul]
  have hlh : ∀ j, v896959.w168457 (w267720 y j) ≤ w763331 := fun j => by
    unfold v896959.w168457
    rw [w070714]
    calc Real.log (max 1 (house (X j))) ≤ Real.log (max 1 (Real.exp w763331)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (w393951 j))
      _ = w763331 := by rw [max_eq_right (Real.one_le_exp w565345), Real.log_exp]
  have w014067 : H ≤ w763331 := by
    rw [hH]
    refine hint F 2 _ w763331 (fun h => hX1 (by simpa using congrFun h 0)) ?_ ?_
    · intro k
      fin_cases k
      · show IsIntegral ℤ (X j₁)
        exact w070714 j₁ ▸ RingOfIntegers.isIntegral_coe (w267720 y j₁)
      · show IsIntegral ℤ (X j₂)
        exact w070714 j₂ ▸ RingOfIntegers.isIntegral_coe (w267720 y j₂)
    · intro k
      fin_cases k
      · exact w393951 j₁
      · exact w393951 j₂
  have E2 : w763331 + S ≤ N * J := by
    have h1 : Real.log ((N - 1).factorial : ℝ) ≤ N.factorial := by
      have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos w659182)
      have h2 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
      linarith
    have h2 : ((N - 1 : ℕ) : ℝ) * Y ≤ ((N : ℝ) - 7 / 8) * J := by
      rw [hY, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have h3 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) ≤ (N : ℝ) - 7 / 8 := by
        have h4 : ((N : ℝ) - 1) / (8 * N) ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have h5 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) =
            (N : ℝ) - 1 + ((N : ℝ) - 1) / (8 * N) := by
          rw [mul_add, mul_one, mul_one_div]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 w281186.le
    have h3 : (N.factorial : ℝ) + 16 * ((d : ℝ) + 1) ^ 2 * w758976 B ≤ 7 / 8 * J := by
      have h4 : (N.factorial : ℝ) ≤ N.factorial * w758976 B :=
          le_mul_of_one_le_right (by positivity) w502788
      have h5 : 16 * ((d : ℝ) + 1) ^ 2 * w758976 B ≤ 16 * P * w758976 B := by gcongr
      have w911673 : 0 ≤ (N.factorial : ℝ) * w758976 B := by positivity
      have h7 : 0 ≤ P * w758976 B := mul_nonneg hP0 (by linarith)
      linarith
    rw [w262360]
    linarith
  have w473348 : J < ((u : ℝ) + 1) * ((N : ℝ) - 1) * H := by
    rw [w711106.symm] at w743141
    have h1 : J / ((u : ℝ) + 1) < ((N : ℝ) - 1) * H := lt_of_lt_of_le w743141 w674471
    rw [div_lt_iff₀ (by linarith)] at h1
    linarith
  have w504689 : 4 * d * S ≤ H := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) <
        H * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h1 (by positivity))
  have w126156 : S ≤ H / (4 * d) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hwb : (N : ℝ) + 1 ≤ w993189 N q d t := by
    have : N + 1 ≤ w993189 N q d t := by unfold w993189; omega
    exact_mod_cast this
  have w983587 : H / J * J = H := div_mul_cancel₀ H w281186.ne'
  have hsize : ∀ x ∈ [a, cc, s₀, t₀], v896959.w168457 x ≤ (1 + 1 / (4 * (d : ℝ))) * (H / J) * J :=
      fun x hx => by
    rw [mul_assoc, w983587]
    have h1 := w240261 x hx
    have h2 : (1 + 1 / (4 * (d : ℝ))) * H = H + H / (4 * d) := by ring
    linarith
  have w193087 : ∀ x ∈ [a, cc, s₀, t₀], v896959.w168457 x ≤ (w993189 N q d t : ℝ) * J := fun x hx => by
    have h1 := w240261 x hx
    have h2 := mul_le_mul_of_nonneg_right hwb w281186.le
    linarith
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hr1
    exact mul_ne_zero (Int.cast_ne_zero.2 w646646) w512697 hr1
  refine ⟨j₁, j₂, w403562, M₀, a, cc, g, s₀, t₀, H / J, ?_⟩
  exact
    { w833129 := hj
      w837950 := w610183
      w520187 := w646646
      w048669 := by
        rw [hc, ← hP']
        have h1 : 16 * ((d : ℝ) + 1) ^ 2 * w758976 B ≤ 16 * P * w758976 B := by gcongr
        have h2 : 0 ≤ (N.factorial : ℝ) * w758976 B := by positivity
        have h3 : 0 ≤ P * w758976 B := mul_nonneg hP0 (by linarith)
        linarith
      w839619 := hr1
      w793289 := w367731
      w388209 := w358853
      w637925 := hg0
      w007331 := hcc
      h_pos := by
        rw [show ((u : ℝ) + 1) * ((N : ℝ) - 1) * (H / J) =
            ((u : ℝ) + 1) * ((N : ℝ) - 1) * H / J by ring,
          one_lt_div w281186]
        exact w473348
      h_le := by rw [div_le_iff₀ w281186]; linarith
      w566705 := hsize a (by simp)
      w267250 := hsize cc (by simp)
      w579190 := by
        have := max_le (hlh j₁) (hlh j₂)
        linarith
      w202884 := w193087 s₀ (by simp)
      w353940 := w193087 t₀ (by simp)
      norm := by
        rw [mul_assoc, w983587]
        have := mul_le_mul_of_nonneg_right w110546 hS0
        linarith }

end w403962.w560503.w338905
