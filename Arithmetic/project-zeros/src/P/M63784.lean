module

public import P.M09698
public import P.M67785
public import P.M63204
public import P.M88786
public import P.M00916
public import P.M19106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w039189

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

private theorem w278227 {w : w883580.w178017} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ w005195 : w889322 w Γ} {y y' : w889322 w Δ} {δ : ℝ} (hξ : ∀ X, ξ.Y X = w005195.Y X) (hy : ∀ X, y.Y X = y'.Y X)
    (h : Le act ξ y δ) : Le act w005195 y' δ := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  simp only [← hξ, ← hy]
  exact h.2 A X w611673

private theorem w829249 {w : w883580.w178017} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : w889322 w (Γ × Δ))
    (X : w131897 → Δ) :
    (v477383.push (v477383.v663963 (Equiv.prodComm Δ Γ) (v477383.w546029 _) y)).Y X = (w889322.proj y).Y X := by
  classical
  by_cases h : ∃ U : w131897 → Γ, w369767 (v908891 X U)
  · obtain ⟨U, hU⟩ := h
    have hU' : w369767 (v908891 U X) := w357961.w080701.w063112.w523873 hU (Equiv.prodComm Δ Γ)
    rw [v477383.w870069 _ X U hU, w889322.w636330 y U X hU']
    rfl
  · have h' : ¬ ∃ C : w131897 → Γ, w369767 (v908891 C X) := by
      rintro ⟨C, hC⟩
      exact h ⟨C, w357961.w080701.w063112.w523873 hC (Equiv.prodComm Γ Δ)⟩
    show v477383.w085893 _ X = w889322.w642889 y X
    unfold v477383.w085893 w889322.w642889
    simp [h, h']

private theorem w101127 {κ m N N₁ : ℕ} {𝓔 : Finset (w536022 κ m → ℤ)} (D : w536022 κ m → ZMod N₁) :
    Function.Bijective fun x : w799124 𝓔 N => w137588 x D := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x => (x.1, fun α => x.2 α - ((D α).val : ZMod N)), fun x => ?_, fun x => ?_⟩
  · refine Prod.ext rfl (funext fun α => ?_)
    simp [w137588, w961946]
  · refine Prod.ext rfl (funext fun α => ?_)
    simp [w137588, w961946]


private theorem w455050 {sc : w816080} {Θ x S τ : ℝ} (hT : w648824.w841544 sc) (hΘ : 100 ≤ Θ)
    (w671688 : Θ ^ 3000 ≤ sc.T) (hx0 : 0 ≤ x) (hx : x ≤ 2 * Θ ^ 2) (w551961 : 0 ≤ τ) (hτ : τ ≤ x * (sc.T ^ 10)⁻¹)
    (hS0 : 0 ≤ S) (hS : S ≤ x * sc.T ^ (1 / 1000 : ℝ)) :
    x ≤ sc.T ^ (1 / 1000 : ℝ) ∧ τ ≤ 1 ∧ w648824.v670591 sc 1 * √x + 8 * w001460 τ S ≤ w648824.v670591 sc 3 := by
  have w857782 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) w857782
  set t := sc.T ^ (1 / 27000 : ℝ) with ht
  have w846707 : 0 < t := Real.rpow_pos_of_pos w735590 _
  have w462571 : ∀ r : ℝ, sc.T ^ r = t ^ (27000 * r) := by
    intro r
    rw [ht, ← Real.rpow_mul w735590.le]
    congr 1
    ring
  have w083233 : ∀ k : ℕ, t ^ (k : ℝ) = t ^ k := fun k => Real.rpow_natCast t k
  have w421401 : sc.T = t ^ 27000 := by
    have h1 := w462571 1
    rw [Real.rpow_one, mul_one] at h1
    rw [h1]
    exact_mod_cast w083233 27000
  have w436657 : 3 / 2 ≤ t := by
    by_contra h
    rw [not_le] at h
    have h1 : t ^ 27000 < (3 / 2 : ℝ) ^ 27000 := pow_lt_pow_left₀ h w846707.le (by norm_num)
    have h2 : (3 / 2 : ℝ) ^ 27000 ≤ 10 ^ 5000 := by
      have h3 : (3 / 2 : ℝ) ^ 27 ≤ 10 ^ 5 := by norm_num
      calc (3 / 2 : ℝ) ^ 27000 = ((3 / 2) ^ 27) ^ 1000 := by rw [← pow_mul]
        _ ≤ (10 ^ 5) ^ 1000 := pow_le_pow_left₀ (by norm_num) h3 _
        _ = 10 ^ 5000 := by rw [← pow_mul]
    rw [w421401] at w857782
    exact absurd (lt_of_lt_of_le h1 h2) (not_lt.mpr w857782)
  have w038255 : 1 ≤ t := by linarith
  have w923935 : Θ ≤ t ^ 9 := by
    have h1 : Θ ^ 3000 ≤ (t ^ 9) ^ 3000 := by
      calc Θ ^ 3000 ≤ sc.T := w671688
        _ = (t ^ 9) ^ 3000 := by rw [w421401, ← pow_mul]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have w910656 : sc.T ^ (1 / 1000 : ℝ) = t ^ 27 := by
    rw [w462571, ← w083233]
    norm_num
  have w032394 : ∀ k : ℕ, ∀ n : ℕ, (27000 : ℝ) * (1 / 3) ^ k = n → w648824.v670591 sc k = (t ^ n)⁻¹ := by
    intro k n w999132
    unfold w648824.v670591
    rw [w462571, mul_neg, w999132, Real.rpow_neg w846707.le, w083233]
  have w037412 : w648824.v670591 sc 1 = (t ^ 9000)⁻¹ := w032394 1 9000 (by norm_num)
  have w244091 : w648824.v670591 sc 3 = (t ^ 1000)⁻¹ := w032394 3 1000 (by norm_num)
  have w997707 : 2 ≤ t ^ 9 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w436657 9)
  have hx' : x ≤ t ^ 27 := by
    have w423507 : 0 ≤ Θ := by linarith
    calc x ≤ 2 * Θ ^ 2 := hx
      _ ≤ t ^ 9 * (t ^ 9) ^ 2 := by gcongr
      _ = t ^ 27 := by ring
  have hpos : ∀ n : ℕ, 0 < t ^ n := fun n => pow_pos w846707 n
  have hmono : ∀ a b : ℕ, a ≤ b → t ^ a ≤ t ^ b := fun a b h => pow_le_pow_right₀ w038255 h
  have hτ' : τ ≤ (t ^ 4000)⁻¹ := by
    calc τ ≤ x * (sc.T ^ 10)⁻¹ := hτ
      _ ≤ t ^ 27 * (t ^ 270000)⁻¹ := by
          rw [w421401, ← pow_mul]
          gcongr
      _ = (t ^ 269973)⁻¹ := by
          rw [show (270000 : ℕ) = 27 + 269973 by norm_num, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (hpos 27).ne', one_mul]
      _ ≤ (t ^ 4000)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  refine ⟨w910656 ▸ hx', le_trans hτ' (inv_le_one_of_one_le₀ (one_le_pow₀ w038255)), ?_⟩
  have hS' : S ≤ t ^ 54 := by
    calc S ≤ x * sc.T ^ (1 / 1000 : ℝ) := hS
      _ ≤ t ^ 27 * t ^ 27 := by rw [w910656]; gcongr
      _ = t ^ 54 := by ring
  have w822509 : τ ^ (3 / 4 : ℝ) ≤ (t ^ 3000)⁻¹ := by
    calc τ ^ (3 / 4 : ℝ) ≤ ((t ^ 4000)⁻¹) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow w551961 hτ' (by norm_num)
      _ = (t ^ 3000)⁻¹ := by
          rw [Real.inv_rpow (hpos _).le, ← w083233, ← w083233, ← Real.rpow_mul w846707.le]
          norm_num
  have w438600 : τ * S ≤ (t ^ 3000)⁻¹ := by
    calc τ * S ≤ (t ^ 4000)⁻¹ * t ^ 54 := mul_le_mul hτ' hS' hS0 (by positivity)
      _ = (t ^ 3946)⁻¹ := by
          rw [show (4000 : ℕ) = 3946 + 54 by norm_num, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (hpos 54).ne', mul_one]
      _ ≤ (t ^ 3000)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  have w046116 : 9 ≤ t ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w436657 6)
  have w376305 : 4 ≤ t ^ 800 := by linarith [hmono 6 800 (by norm_num)]
  have hk : w001460 τ S ≤ (t ^ 1100)⁻¹ := by
    unfold w001460
    rw [Real.sqrt_le_left (by positivity)]
    calc 3 * τ ^ (3 / 4 : ℝ) + τ * S ≤ 4 * (t ^ 3000)⁻¹ := by linarith
      _ ≤ ((t ^ 1100)⁻¹) ^ 2 := by
          rw [inv_pow, ← pow_mul, show (3000 : ℕ) = 800 + 1100 * 2 by norm_num, pow_add, mul_inv,
            ← mul_assoc]
          have : 4 * (t ^ 800)⁻¹ ≤ 1 := by
            rw [mul_inv_le_iff₀ (hpos _)]
            linarith
          have h0 : 0 ≤ (t ^ (1100 * 2))⁻¹ := by positivity
          nlinarith
  have hsx : √x ≤ t ^ 27 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [hmono 0 27 (by norm_num), pow_zero t]
  have h1 : w648824.v670591 sc 1 * √x ≤ (t ^ 1100)⁻¹ := by
    rw [w037412]
    calc (t ^ 9000)⁻¹ * √x ≤ (t ^ 9000)⁻¹ * t ^ 27 := by gcongr
      _ = (t ^ 8973)⁻¹ := by
          rw [show (9000 : ℕ) = 8973 + 27 by norm_num, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (hpos 27).ne', mul_one]
      _ ≤ (t ^ 1100)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  have w715732 : 9 ≤ t ^ 100 := by linarith [hmono 6 100 (by norm_num)]
  rw [w244091]
  have w004267 : 9 * (t ^ 1100)⁻¹ ≤ (t ^ 1000)⁻¹ := by
    rw [show (1100 : ℕ) = 100 + 1000 by norm_num, pow_add, mul_inv, ← mul_assoc]
    have : 9 * (t ^ 100)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (hpos _)]
      linarith
    have h0 : 0 ≤ (t ^ 1000)⁻¹ := by positivity
    nlinarith
  linarith


theorem shift (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322)
        (v477383.w062687 1 id (v477383.v665726 : w889322 w (w536022 κ m → ZMod N₁))) (w648824.v670591 sc 3) := by
  refine ⟨0, 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 _ w223642 _ _ Q _ _ w869645 J N₁ _ hN₁
  classical
  set hat : w889322 w (w231710 (κ := κ) Q × w799124 𝓔 N) :=
    v477383.v663963 (fun p : w231710 (κ := κ) Q × w799124 𝓔 N => w345773 1 p.1 p.2) w889345
      (w889322.v361912 fun α => (J α).tow223076.tow889322)
  let w643525 : w231710 (κ := κ) Q × w799124 𝓔 N → (w536022 κ m → ZMod N₁) → w231710 (κ := κ) Q × w799124 𝓔 N := fun p D =>
    (fun α => p.1 α + ((w877402 𝓔 N p.2 α - w877402 𝓔 N (w137588 p.2 D) α : ℤ) : ZMod (Q α.2)), w137588 p.2 D)
  let act : w231710 (κ := κ) Q × w799124 𝓔 N → (w536022 κ m → ZMod N₁) → w231710 (κ := κ) Q × w799124 𝓔 N := fun p D =>
    (fun α => p.1 α - (((D α).val : ℕ) : ZMod (Q α.2)), w137588 p.2 D)
  have w905690 : ∀ (x : w799124 𝓔 N) (D : w536022 κ m → ZMod N₁),
      w137588 (x.1, fun α => x.2 α - (((D α).val : ℕ) : ZMod N)) D = x := by
    intro x D
    refine Prod.ext rfl (funext fun α => ?_)
    simp [w137588, w961946]
  have hus : ∀ (x : w799124 𝓔 N) (D : w536022 κ m → ZMod N₁),
      ((w137588 x D).1, fun α => (w137588 x D).2 α - (((D α).val : ℕ) : ZMod N)) = x := by
    intro x D
    refine Prod.ext rfl (funext fun α => ?_)
    simp [w137588, w961946]
  have w784841 : ∀ D, Function.Bijective fun p => w643525 p D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr ⟨fun q =>
      (fun α => q.1 α - ((w877402 𝓔 N (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N)) α -
        w877402 𝓔 N q.2 α : ℤ) : ZMod (Q α.2)), (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N))),
      fun p => ?_, fun q => ?_⟩
    · refine Prod.ext (funext fun α => ?_) (hus p.2 D)
      simp only [w643525, hus p.2 D]
      ring
    · refine Prod.ext (funext fun α => ?_) (w905690 q.2 D)
      simp only [w643525, w905690 q.2 D]
      ring
  have hbij : ∀ D, Function.Bijective fun p => act p D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr ⟨fun q =>
      (fun α => q.1 α + (((D α).val : ℕ) : ZMod (Q α.2)), (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N))),
      fun p => ?_, fun q => ?_⟩
    · refine Prod.ext (funext fun α => ?_) (hus p.2 D)
      simp only [act]
      ring
    · refine Prod.ext (funext fun α => ?_) (w905690 q.2 D)
      simp only [act]
      ring
  have hA : Le w643525 hat (v477383.v665726 : w889322 w (w536022 κ m → ZMod N₁)) 0 := by
    refine ⟨w784841, fun A X _ => ?_⟩
    have hg : ∀ p D, w345773 1 (w643525 p D).1 (w643525 p D).2 = w345773 (𝓔 := 𝓔) (N := N) 1 p.1 p.2 := by
      intro p D
      funext α
      simp only [w345773, w643525]
      push_cast
      ring
    have e : hat.Y (fun o => w643525 (A o) (X o)) = hat.Y A := by
      show (w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => w345773 1 (w643525 (A o) (X o)).1 (w643525 (A o) (X o)).2) =
        (w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => w345773 1 (A o).1 (A o).2)
      simp only [hg]
    rw [e, dist_self]
  have hoff : ∀ p : w231710 (κ := κ) Q × w799124 𝓔 N, ∀ D : w536022 κ m → ZMod N₁,
      (∀ α, (p.2.2 α).val + (D α).val < N) → act p D = w643525 p D := by
    intro p D hw
    refine Prod.ext (funext fun α => ?_) rfl
    have w573381 : (p.2.2 α + (((D α).val : ℕ) : ZMod N)).val = (p.2.2 α).val + (D α).val := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) (hw α)),
        Nat.mod_eq_of_lt (hw α)]
    simp only [act, w643525, w137588, w961946, w877402, w573381]
    push_cast
    ring
  set x : ℝ := ((κ * (m + 1) : ℕ) : ℝ) with hx
  set τ : ℝ := ((κ * (m + 1) * N₁ : ℕ) : ℝ) / N with hτ
  set S : ℝ := ∑ α : w536022 κ m, Real.log (Q α.2) with w677583
  have w595136 : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have w735590 : (0 : ℝ) < sc.T := by have := sc.w487912; linarith
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have w719298 : x ≤ 2 * Θ ^ 2 := by
    have hκ := hS.w823281
    have w670618 : (m : ℝ) ≤ r := Nat.cast_le.mpr hS.w340158
    have hr := hS.r_le
    have hΘ := hS.w076532
    have w336326 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    rw [hx]
    push_cast
    nlinarith
  have w551961 : 0 ≤ τ := by positivity
  have w040810 : τ ≤ x * (sc.T ^ 10)⁻¹ := by
    have w957931 : (0 : ℝ) < sc.T ^ 10 := pow_pos w735590 10
    rw [hτ, div_le_iff₀ w595136]
    have e1 : ((κ * (m + 1) * N₁ : ℕ) : ℝ) = x * N₁ := by rw [hx]; push_cast; ring
    rw [e1]
    have h2 : (N₁ : ℝ) ≤ (sc.T ^ 10)⁻¹ * N := by
      rw [inv_mul_eq_div, le_div_iff₀ w957931]; exact hN₁
    calc x * N₁ ≤ x * ((sc.T ^ 10)⁻¹ * N) := mul_le_mul_of_nonneg_left h2 hx0
      _ = x * (sc.T ^ 10)⁻¹ * N := by ring
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have w268958 : S ≤ x * sc.T ^ (1 / 1000 : ℝ) := by
    have hr0 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w735590.le _
    calc S ≤ ∑ _α : w536022 κ m, sc.T ^ (1 / 1000 : ℝ) :=
          Finset.sum_le_sum fun α _ => le_trans (w869645 α.2) (by linarith)
      _ = x * sc.T ^ (1 / 1000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx]
          simp [w536022, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨w254762, hτ1, w482615⟩ := w455050 hE.w350050 hS.w076532 (by simpa using hS.w241964) hx0 w719298 w551961 w040810 hS0 w268958
  have hM : v477383.v974137 hat S 8 (w648824.v670591 sc 1 * √x) := by
    have hσ : (Fintype.card (w536022 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      simpa [w536022, Fintype.card_prod, Fintype.card_fin, hx] using w254762
    have h := w648824.w992261 hE.w350050 hσ (fun α => le_trans (w869645 α.2) (by
      have := Real.rpow_nonneg w735590.le (1 / 1000 : ℝ); linarith)) J (le_refl S)
    have hcard : (Fintype.card (w536022 κ m) : ℝ) = x := by simp [w536022, Fintype.card_prod, Fintype.card_fin, hx]
    rw [hcard] at h
    exact v477383.w892367 w889345 h
  have w725415 : ((Finset.univ.filter fun p : (w231710 (κ := κ) Q × w799124 𝓔 N) × (w536022 κ m → ZMod N₁) =>
      act p.1 p.2 ≠ w643525 p.1 p.2).card : ℝ) ≤
        τ * (Fintype.card (w231710 (κ := κ) Q × w799124 𝓔 N) * Fintype.card (w536022 κ m → ZMod N₁)) := by
    refine le_trans ?_ (w920300.w462147.w093727 𝓔)
    refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_contra hn
    push Not at hn
    exact hp (hoff p.1 p.2 hn)
  have hB := v477383.w629013 hA hbij w551961 hτ1 (by convert w725415) hM
  have hC : Le act (v477383.w062687 1 Prod.fst (v477383.v665726 : w889322 w (w231710 (κ := κ) Q × w799124 𝓔 N)))
      (v477383.w062687 1 id (v477383.v665726 : w889322 w (w536022 κ m → ZMod N₁))) 0 :=
    v477383.w461069 hbij 1 Prod.fst id (fun D B α => B α - (((D α).val : ℕ) : ZMod (Q α.2)))
      (fun D B B' h => funext fun α => by simpa using congrFun h α) (fun _ _ => rfl)
  have hD := v477383.v637389 hB hC
  have hE : Le act (v477383.w062687 1 Prod.fst hat) (v477383.w062687 1 id (v477383.v665726 : w889322 w (w536022 κ m → ZMod N₁)))
      (0 + w648824.v670591 sc 1 * √x + 8 * w001460 τ S + 0) := by
    refine w278227 (fun X => ?_) (fun X => ?_) hD
    · simp only [v477383.add, w889322.w883630, v477383.w062687, v477383.v665726, w903466.w305512]
    · simp only [v477383.add, w889322.w883630, v477383.w062687, v477383.v665726, w903466.w305512]
  have hF := v477383.w522502 hE (Equiv.prodComm (w799124 𝓔 N) (w231710 (κ := κ) Q))
  have hG := v477383.w432844 (w643525 := fun x D => w137588 x D) (fun D => w101127 D) (fun p d => rfl) hF
  refine v477383.w879698 (w278227 (fun X => w829249 _ X) (fun _ => rfl) hG) ?_
  linarith
