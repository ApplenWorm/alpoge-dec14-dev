module

public import P.M22798
public import P.M19182
public import P.M12591
public import P.M98436
public import P.M05796

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w802017
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L}

theorem w650086 {n n' : ℕ} {b : ℕ → ℝ → ℝ≥0} (h : w849085 n b) (hn : n ≤ n') : w849085 n' b :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => h.2.2.2 k (le_trans hn hk)⟩

theorem w554542 : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
  rw [Finset.card_univ, w.v462080, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]

theorem w174752 {sc : w816080} {c : ℕ} {B : ℝ} {m : ℕ} {a : w354910 L} (hc : 1 ≤ c)
    (ha : w733139 w sc c B m a) : (Fintype.card w.D : ℝ) / sc.lo ≤ sc.τ := by
  obtain ⟨-, -, g, ⟨⟨⟨-, w665466⟩, hW⟩, w144036⟩, -, -⟩ := ha
  obtain ⟨-, -, w874779, w691213, -⟩ := hW
  have hT := sc.w487912
  have w916902 : w.w809109 ^ 10 ≤ sc.T := w144036.2.2
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have hc1 : (1 : ℝ) ≤ w.w809109 := w110546.trans hdc
  have hcc : w.w809109 ≤ w.w809109 ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
  have hβ : sc.T ≤ g.β := w236722.trans w874779
  have w814361 : 0 < g.β := by linarith
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) w857782
  have w829595 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ w813904 (by omega)
  have hlo : g.β * sc.T ≤ sc.lo := w829595.trans w691213
  have w971163 : 0 < sc.lo := by nlinarith
  rw [div_le_iff₀ w971163]
  have hinv : g.β⁻¹ * g.β = 1 := inv_mul_cancel₀ w814361.ne'
  have w551961 := sc.w282656
  have h1 : (Fintype.card w.D : ℝ) ≤ sc.T := by linarith
  have h2 : sc.T = g.β⁻¹ * (g.β * sc.T) := by rw [← mul_assoc, hinv, one_mul]
  have h3 : g.β⁻¹ * (g.β * sc.T) ≤ sc.τ * sc.lo :=
    mul_le_mul w665466 hlo (by positivity) w551961.le
  linarith


theorem w000700 {sc : w816080} {c : ℕ} {B : ℝ} {m : ℕ} {a : w354910 L} (ha : w733139 w sc c B m a) : 1 ≤ sc.lo := by
  obtain ⟨-, -, g, ⟨⟨-, hW⟩, -⟩, -, -⟩ := ha
  obtain ⟨-, -, w874779, w691213, -⟩ := hW
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have hβ : 1 ≤ g.β := (one_le_pow₀ w857782).trans w874779
  exact (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ w857782)).trans w691213

theorem w706478 {sc : w816080} {c : ℕ} {B : ℝ} (R : v476373 w sc c B) {m q n : ℕ} [NeZero q]
    {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m q) (hn : n ≤ m)
    {w608293 w808137 e₁ w240417 τ₁ ε₁ : ℝ} {X : w131897 → w778835 w.D q} (hX : w369767 X) (w899674 : (L ≃ₐ[ℚ] L) → w.W.M.F)
    (w850081 : ∀ τ, (w899674 τ).v463997 = 0) (happ : ∀ τ, w.v090508 (w899674 τ) w608293 w808137 e₁)
    (hnm : ∀ τ, w.w851305 sc.ω n (a τ) τ X (w899674 τ) w240417 τ₁ ε₁)
    (hst : ∀ τ, w849085 n (a τ)) (hR1 : 1 ≤ w608293) (hB0 : 0 ≤ w808137) (he₁ : 0 < e₁) (w728826 : e₁ ≤ 1)
    (heN : 0 ≤ w240417) (hε0 : 0 ≤ ε₁) (hε : (Fintype.card w.D : ℝ) * ε₁ ≤ 1 / 20)
    (hτ : (Fintype.card w.D : ℝ) / sc.lo ≤ τ₁) {S₀ w384056 S : ℝ}
    (w209012 : S₀ = (Fintype.card w.D : ℝ) * (w608293 + 2))
    (w757326 : w384056 = (Fintype.card w.D : ℝ) * w808137 +
      w.w809109 * (Fintype.card w.D : ℝ) * S₀ * Real.log (2 * S₀ / e₁))
    (hS : S = 2 * S₀ + sc.G + 2 * sc.e)
    (w424689 : (Fintype.card w.D : ℝ) * (8 * S₀ * (Fintype.card w.D : ℝ) ^ 3 * w384056) / sc.e ^ 3 ≤ sc.ω.Λ)
    (w760597 : (Fintype.card w.D : ℝ) * (w384056 + sc.G + w.w809109 * S * (2 * S / sc.e)) /
      (sc.e ^ 2 / (8 * S) * sc.ω.Λ) ≤ 1 / 2) :
    dist (w381257 Finset.univ fun τ => w899674 τ) (R.w293067 a q X) ≤
      70 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * w240417 + 13 * sc.e := by
  classical
  have w060693 := w174752 hc ha
  have w206306 := w000700 ha
  obtain ⟨g, w106278, -, -⟩ := ha.2.2
  have hω : w.w231743 sc.ω := w106278.2.2.1.w131364
  have hcard := w554542 (w := w)
  have hN : 1 ≤ Fintype.card w.D := w.v304463
  have hT := sc.w487912
  have w743664 := sc.w935568
  have he := sc.w126749
  have he1 : sc.e ≤ 1 / 100 := sc.w174030.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  rw [w757326] at w424689
  obtain ⟨w626069, w008207⟩ := w.w250156 Finset.univ hcard hN (fun τ => w899674 τ) (fun _ => 1) sc.ω hω
    (fun τ _ => w850081 τ) (fun τ _ => happ τ) (fun _ _ => le_rfl) hR1 hB0 he₁ w728826 he
    w209012 w424689
  simp only [one_smul] at w626069 w008207
  rw [← w757326] at w626069
  have w599502 := v052466.w600634 (ω := sc.ω) (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun _ => ε₁)
    (fun τ P => ∀ E : w131897 → ZMod ((P : ℕ) ^ n), w.w625872 P n τ₁ E (fun o => w136914 (w.v072991 τ) (X o)) →
      dist (w.v040221 P (w899674 τ)) (w.v886128.v439092 P n (a τ) E) ≤ w240417)
    fun τ _ => hnm τ
  simp only [Finset.sum_const, nsmul_eq_mul] at w599502
  have w592256 := R.w973593 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1)
    (by simp only [Fintype.card_unit, Nat.cast_one]; linarith) (fun _ => ha) (fun _ => hq) (fun _ => hX)
    (fun _ => le_rfl)
  obtain ⟨-, -, w351038⟩ := w592256
  have w264725 := v052466.w953472.v873474 (ω := sc.ω) (v052466.w953472.v873474 (ω := sc.ω) w599502 w008207) w351038
  have w825786 : (w816080.depth sc m).n = m := w816080.w495889 ha.1 ha.2.1
  have hnn' : n ≤ (w816080.depth sc m).n := by rw [w825786]; exact hn
  have w559366 : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hcard
  have key : sc.ω.w953472 ((Fintype.card w.D : ℝ) * ε₁ + sc.e + 1 / 10) fun P =>
      dist (w.v040221 P (w381257 Finset.univ fun τ => w899674 τ)) (w.v040221 P (R.w293067 a q X)) ≤
        20 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * w240417 + 2 * sc.e := by
    refine v052466.w953472.mono sc.ω w264725 ?_ ?_
    · have := mul_le_mul_of_nonneg_right w559366 hε0
      linarith
    rintro P w572634 ⟨⟨hN', hM'⟩, hT'⟩
    have hSp : P ∈ w.w467740 := hω w572634
    haveI : NeZero ((P : ℕ) ^ (w816080.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have w768970 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.w694196 P w572634).2
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have w773064 : ((P : ℕ) : ℝ) ^ (w816080.depth sc m).n ≤ sc.Y ^ m := by
      rw [w825786]; exact pow_le_pow_left₀ hP0.le w768970 m
    have w857546 : 0 ≤ sc.Y ^ m := le_trans (pow_nonneg hP0.le _) w773064
    have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have w094685 : sc.Y ^ m * sc.lo ≤ q := hq.1
    have w158248 : (P : ℕ) ^ (w816080.depth sc m).n ≤ q := by
      have : ((P : ℕ) : ℝ) ^ (w816080.depth sc m).n ≤ q := by nlinarith
      exact_mod_cast this
    have w651203 : w369767 fun o (_ : Unit) => X o :=
      w357961.w080701.w063112.w523873 hX (Equiv.funUnique Unit _).symm
    obtain ⟨E, w904687, w655835⟩ := w.w715382 (ν := Unit) hSp (w816080.depth sc m).n (q := fun _ => q) q w158248
      (fun _ => le_rfl) (fun _ => X) w651203
    have w504623 : w369767 fun o (i : Unit × (L ≃ₐ[ℚ] L)) => E i o := by convert w904687
    have w032394 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (w816080.depth sc m).n : ℕ) : ℝ) / q ≤
        (Fintype.card w.D : ℝ) / sc.lo := by
      rw [div_le_div_iff₀ w190203 (by linarith)]
      push_cast
      have h1 : ((P : ℕ) : ℝ) ^ (w816080.depth sc m).n * sc.lo ≤ q := by nlinarith
      have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have hy := hT' E ⟨w904687, fun α τ' => (w655835 α τ').trans (w032394.trans w060693)⟩
    simp only [one_smul, Finset.univ_unique, w068635] at hy
    have w304839 : ∀ α : Unit × (L ≃ₐ[ℚ] L), w849085 (w816080.depth sc m).n (a α.2) :=
      fun α => w650086 (hst α.2) hnn'
    have hci : (w381257 Finset.univ fun τ => w.v886128.v439092 P (w816080.depth sc m).n (a τ) (E ((), τ))) =
        w381257 Finset.univ fun α : Unit × (L ≃ₐ[ℚ] L) => w.v886128.v439092 P (w816080.depth sc m).n (a α.2) (E α) :=
      w.w951617 P _ (fun α : Unit × (L ≃ₐ[ℚ] L) => a α.2) w304839 E w504623
        (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun τ => ((), τ)) (fun i _ j _ h => congrArg Prod.snd h)
        (fun α h => absurd rfl (h α.2 (Finset.mem_univ _)))
    have w833458 : ∀ τ : L ≃ₐ[ℚ] L,
        dist (w.v040221 P (w899674 τ)) (w.v886128.v439092 P (w816080.depth sc m).n (a τ) (E ((), τ))) ≤ w240417 := by
      intro τ
      have w430404 : w369767 (E ((), τ)) := w883580.w684230 w504623 ((), τ)
      have w400209 : w369767 (w357961.w080701.v040221 (P : ℕ) n ∘ E ((), τ)) :=
        w430404.comp (w884073 (p := (P : ℕ)) hnn')
      have w418967 : ∀ o, E ((), τ) o = w.w293067 P (w816080.depth sc m).n (τ • w.w623945 1 X o) →
          (w357961.w080701.v040221 (P : ℕ) n ∘ E ((), τ)) o = w.w293067 P n (w136914 (w.v072991 τ) (X o)) := by
        intro o h
        have e : τ • w.w623945 1 X o = w136914 (w.v072991 τ) (X o) := (w.w453859 τ X o).symm
        simp only [Function.comp_apply, h, e, w357961.w080701.v040221]
        rw [ZMod.natCast_val, ← w.w680422 hSp hnn', ZMod.castHom_apply]
      have hpr : v780494 (fun o => (w357961.w080701.v040221 (P : ℕ) n ∘ E ((), τ)) o ≠ w.w293067 P n (w136914 (w.v072991 τ) (X o))) ≤
          v780494 (fun o => E ((), τ) o ≠ w.w293067 P (w816080.depth sc m).n (τ • w.w623945 1 X o)) :=
        MeasureTheory.measureReal_mono (fun o h h' => h (w418967 o h')) (MeasureTheory.measure_ne_top _ _)
      have hcone : w.v886128.v439092 P (w816080.depth sc m).n (a τ) (E ((), τ)) =
          w.v886128.v439092 P n (a τ) (w357961.w080701.v040221 (P : ℕ) n ∘ E ((), τ)) := by
        unfold w883580.w178017.v439092
        by_cases h7 : 7 ≤ (P : ℕ)
        · simp only [dif_pos h7]
          rw [(w883580.Cone.w761562 (w.v886128.sys P h7) (hst τ) hnn' w430404).2]
        · simp only [dif_neg h7]
      rw [hcone]
      exact hN' τ (Finset.mem_univ _) _ ⟨w400209, hpr.trans ((w655835 () τ).trans (w032394.trans hτ))⟩
    have hsum : dist (w381257 Finset.univ fun τ => w.v040221 P (w899674 τ))
        (w381257 Finset.univ fun τ => w.v886128.v439092 P (w816080.depth sc m).n (a τ) (E ((), τ))) ≤
          (Fintype.card w.D : ℝ) * w240417 := by
      refine (w121177 _ _ _).trans ?_
      calc (∑ τ : L ≃ₐ[ℚ] L, dist (w.v040221 P (w899674 τ))
            (w.v886128.v439092 P (w816080.depth sc m).n (a τ) (E ((), τ))))
          ≤ ∑ w354584 : L ≃ₐ[ℚ] L, w240417 := Finset.sum_le_sum fun τ _ => w833458 τ
        _ ≤ (Fintype.card w.D : ℝ) * w240417 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right w559366 heN
    have hy' : dist (w381257 Finset.univ fun τ => w.v886128.v439092 P (w816080.depth sc m).n (a τ) (E ((), τ)))
        (w.v040221 P (R.w293067 a q X)) ≤ sc.e := by
      rw [hci]
      exact (dist_comm _ _).trans_le hy
    have h4 := dist_triangle4 (w.v040221 P (w381257 Finset.univ fun τ => w899674 τ))
      (w381257 Finset.univ fun τ => w.v040221 P (w899674 τ))
      (w381257 Finset.univ fun τ => w.v886128.v439092 P (w816080.depth sc m).n (a τ) (E ((), τ)))
      (w.v040221 P (R.w293067 a q X))
    refine h4.trans ?_
    have h5 := add_le_add (add_le_add hM' hsum) hy'
    refine h5.trans (le_of_eq ?_)
    ring
  have hy := R.approx X ha hq hX
  have hS0 : 0 ≤ S₀ := by rw [w209012]; positivity
  have w736210 : 0 ≤ sc.G := by linarith
  have w871604 : 0 < S := by rw [hS]; positivity
  have hK : 0 < sc.e ^ 2 / (8 * S) := by positivity
  have hd' := w.w761885 (S := S) (K := sc.e ^ 2 / (8 * S)) (η := 20 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * w240417 + 2 * sc.e) (ε := (Fintype.card w.D : ℝ) * ε₁ + sc.e + 1 / 10) w626069 hy he (by rw [hS]; linarith) (by rw [hS]; linarith) hK sc.ω hω key
    (by linarith)
  have hsq : Real.sqrt (8 * S * (sc.e ^ 2 / (8 * S))) = sc.e := by
    rw [show 8 * S * (sc.e ^ 2 / (8 * S)) = sc.e ^ 2 by field_simp]
    exact Real.sqrt_sq he.le
  rw [hsq] at hd'
  have w944431 : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  have hde : 0 ≤ (Fintype.card w.D : ℝ) * e₁ := by positivity
  linarith

end w920300.v476373.w802017
