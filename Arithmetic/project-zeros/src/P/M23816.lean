module
public import P.M87392
public import P.M01786
public import P.M01095

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w658928

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

private theorem w823515 (w : w883580.w178017) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ m : ℕ}
    (a : ℕ → ℝ → ℝ≥0) (ha : w849085 n a) (E : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ n))
    (hE : w369767 fun o α => E α o) (c : ℝ≥0) :
    (w.core P).v133105 (c • w381257 Finset.univ fun k : Fin κ =>
        w883580.Cone.v896483 (w.sys P h7) n (fun _ : Fin (m + 1) => a) (fun o i => E (k, i) o)) =
      c • w381257 Finset.univ fun α : w536022 κ m => w.v439092 P n a (E α) := by
  classical
  rw [Core.w460046]
  congr 1
  have w413653 := w684230 hE
  obtain ⟨K, hK, hmem, -⟩ := w525773 (w003893 hE) (x := fun α => w255659 (w.sys P h7) n a (E α))
    fun α => ⟨(w883580.Cone.w005909 (w.sys P h7) ha).w252960 _ (w413653 α), (w883580.Cone.w005909 (w.sys P h7) ha).eqv.v062926 (w413653 α)⟩
  simp only [w178017.v439092, h7, ↓reduceDIte]
  rw [← Core.w544622]
  congr 1
  rw [w062227.w010747 hK (w := fun α : w536022 κ m => w255659 (w.sys P h7) n a (E α)) hmem]
  rfl

private theorem w903482 {G e Λ T N : ℝ} (hT : 100 ≤ T) (w743664 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
    (w690640 : N ≤ T) (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) *
      Real.log (2 * (N * (G + 2)) / e)) / e ^ 3 ≤ Λ := by
  set X := G / e with hX
  have hG : 100 ≤ G := hT.trans w743664
  have hGX : G ≤ X := by rw [hX, le_div_iff₀ he]; nlinarith
  have w599529 : 100 ≤ X := hG.trans hGX
  have hinv : 1 / e ≤ X := by rw [hX]; exact div_le_div_of_nonneg_right (by linarith) he.le
  have hNX : N ≤ X := w690640.trans (w743664.trans hGX)
  have w595136 : 0 ≤ N := by linarith
  set S := N * (G + 2) with hS
  have hS0 : 0 ≤ S := by positivity
  have w681511 : S ≤ 2 * X ^ 2 := by
    have : G + 2 ≤ 2 * X := by linarith
    calc S ≤ X * (2 * X) := mul_le_mul hNX this (by linarith) (by linarith)
      _ = 2 * X ^ 2 := by ring
  have w109726 : 2 * S / e ≤ 4 * X ^ 3 := by
    rw [div_eq_mul_one_div]
    calc 2 * S * (1 / e) ≤ (4 * X ^ 2) * X :=
          mul_le_mul (by linarith) hinv (by positivity) (by positivity)
      _ = 4 * X ^ 3 := by ring
  have hL : Real.log (2 * S / e) ≤ 4 * X ^ 3 := by
    rcases (div_nonneg (by linarith : (0:ℝ) ≤ 2 * S) he.le).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; positivity
    · have := Real.log_le_sub_one_of_pos hpos; linarith
  have w790653 : 0 ≤ 2000 * N * S := by positivity
  have w757326 : N * G + 2000 * N * S * Real.log (2 * S / e) ≤ 16001 * X ^ 6 := by
    have h1 : N * G ≤ X * X := mul_le_mul hNX hGX (by linarith) (by linarith)
    have h2 : 2000 * N * S * Real.log (2 * S / e) ≤ 2000 * N * S * (4 * X ^ 3) :=
      mul_le_mul_of_nonneg_left hL w790653
    have h3 : 2000 * N * S * (4 * X ^ 3) ≤ 2000 * X * (2 * X ^ 2) * (4 * X ^ 3) := by
      have : N * S ≤ X * (2 * X ^ 2) := mul_le_mul hNX w681511 hS0 (by linarith)
      nlinarith [pow_pos (show (0:ℝ) < X by linarith) 3]
    have hX1 : 1 ≤ X := by linarith
    have : X * X ≤ X ^ 6 := by
      calc X * X = X ^ 2 := by ring
        _ ≤ X ^ 6 := pow_le_pow_right₀ hX1 (by norm_num)
    nlinarith
  have hA : 8 * S * N ^ 3 ≤ 16 * X ^ 5 := by
    have w360284 : N ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ w595136 hNX 3
    calc 8 * S * N ^ 3 ≤ 8 * (2 * X ^ 2) * X ^ 3 :=
          mul_le_mul (by linarith) w360284 (by positivity) (by positivity)
      _ = 16 * X ^ 5 := by ring
  have w671926 : 0 ≤ 8 * S * N ^ 3 := by positivity
  have w728137 : 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) ≤ 16 * X ^ 5 * (16001 * X ^ 6) :=
    (mul_le_mul_of_nonneg_left w757326 w671926).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  have w166399 : 0 < e ^ 3 := by positivity
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / e ^ 3
      ≤ 16 * X ^ 5 * (16001 * X ^ 6) / e ^ 3 := div_le_div_of_nonneg_right w728137 w166399.le
    _ = 16 * X ^ 5 * (16001 * X ^ 6) * (1 / e) ^ 3 := by field_simp
    _ ≤ 16 * X ^ 5 * (16001 * X ^ 6) * X ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv 3) (by positivity)
    _ = 256016 * X ^ 14 := by ring
    _ ≤ X ^ 6 * X ^ 14 := by
        have : (256016 : ℝ) ≤ X ^ 6 := by
          calc (256016 : ℝ) ≤ 100 ^ 6 := by norm_num
            _ ≤ X ^ 6 := pow_le_pow_left₀ (by norm_num) w599529 6
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = X ^ 20 := by ring
    _ ≤ Λ := hΛ

theorem w911752 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.w514595 sc (Q i) a)
      (B : w131897 → w231710 (κ := κ) Q), w369767 B →
      sc.ω.w953472 (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ sc.n)),
        w098394 sc.τ E (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.w420401 P ((w889322.smul ((5 * m : ℕ) : ℝ≥0)
            (w889322.v361912 fun α : w536022 κ m => (J α.2).tow223076.tow889322)).Y B))
          ((w.core P).v133105 (((5 * m : ℕ) : ℝ≥0) • w381257 Finset.univ fun k : Fin κ =>
            w883580.Cone.v896483 (w.sys P h7) sc.n (fun _ : Fin (m + 1) => a) (fun o i => E (k, i) o))) ≤
          w648824.v670591 sc 3 := by
  classical
  refine ⟨6, ?_⟩
  intro w sc g w556666 Θ hΘ w671688 κ m hm hκ Q _ a J B hB
  have ha : w849085 sc.n a := (J 0).w321324
  have w145841 : ∀ α : w536022 κ m, w369767 fun o => B o α := (w834876.mp hB).1
  set x : w536022 κ m → w.A.M.F := fun α => (J α.2).Y (fun o => B o α) with w099048
  set N : ℕ := Fintype.card (w536022 κ m) + 1 with w902749
  have w271105 : (N : ℝ) ≤ 2 * Θ ^ 2 := by
    have hc : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by
      simp [w536022, Fintype.card_prod, Fintype.card_fin]
    rw [w902749]; push_cast; rw [hc]; nlinarith
  have hT := sc.w487912
  have w743664 := sc.w935568
  have hep := sc.w126749
  have w439291 : sc.e ≤ (sc.T ^ 6)⁻¹ := w556666.w654594.1.1
  have w404670 : 0 < sc.T := by linarith
  have w448086 : sc.T ^ 6 * sc.e ≤ 1 := by
    have := mul_le_mul_of_nonneg_left w439291 (by positivity : (0:ℝ) ≤ sc.T ^ 6)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have w883107 : 2 * Θ ^ 2 ≤ Θ ^ 6 := by
    have h4 : (2 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 4]
    nlinarith [sq_nonneg Θ]
  have w690640 : (N : ℝ) ≤ sc.T := w271105.trans (w883107.trans w671688)
  have hN1 : (1 : ℝ) ≤ N := by rw [w902749]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ Fintype.card (w536022 κ m))]
  have he1 : sc.e ≤ 1 := by
    have : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have w465636 : sc.T ^ 2 * sc.e ≤ 1 := by
    have : sc.T ^ 2 ≤ sc.T ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  obtain ⟨-, w008207⟩ := w.w250156 Finset.univ (N := N) (by rw [Finset.card_univ]; omega) (by omega)
    x (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e) (S := N * (sc.G + 2))
    (fun α _ => (J α.2).mean _ (w145841 α)) (fun α _ => (J α.2).approx _ (w145841 α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) hep he1 hep rfl (w903482 hT w743664 hep he1 hN1 w690640 sc.w659948)
  simp only [one_smul] at w008207
  have w599502 := v052466.w600634 sc.ω (Finset.univ : Finset (w536022 κ m)) (fun _ => sc.e)
    (fun α P => ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 fun o => B o α) →
      dist (w.A.w420401 P (x α)) (w.v439092 P sc.n a E) ≤ sc.e)
    fun α _ => (J α.2).names _ (w145841 α)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at w599502
  have hcard : (Fintype.card (w536022 κ m) : ℝ) = N - 1 := by rw [w902749]; push_cast; ring
  have w531659 : (Fintype.card (w536022 κ m) : ℝ) * sc.e + sc.e ≤ 1 / 8 := by
    rw [hcard]
    have : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right w690640 hep.le
    have h2 : sc.T * sc.e ≤ 1 / 100 := by
      have : sc.T * sc.e * 100 ≤ sc.T * sc.e * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
      nlinarith
    nlinarith
  refine v052466.w953472.mono (ω := sc.ω) (v052466.w953472.v873474 (ω := sc.ω) w599502 w008207) w531659 ?_
  rintro P _ ⟨hn, hm'⟩ h7 E hE
  have w413653 : ∀ α, w369767 (E α) := w684230 hE.1
  rw [w823515 w P h7 sc.n a ha E hE.1]
  show dist (w.A.w420401 P (((5 * m : ℕ) : ℝ≥0) • w381257 Finset.univ fun α => x α)) _ ≤ _
  rw [v746865.w817772, w903466.v039638]
  have hsum : dist (w.A.w420401 P (w381257 Finset.univ fun α => x α))
      (w381257 Finset.univ fun α : w536022 κ m => w.v439092 P sc.n a (E α)) ≤ 21 * N * sc.e := by
    calc _ ≤ dist (w.A.w420401 P (w381257 Finset.univ fun α => x α)) (w381257 Finset.univ fun α => w.A.w420401 P (x α)) +
          dist (w381257 Finset.univ fun α => w.A.w420401 P (x α))
            (w381257 Finset.univ fun α : w536022 κ m => w.v439092 P sc.n a (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * sc.e + sc.e) + ∑ α : w536022 κ m, dist (w.A.w420401 P (x α)) (w.v439092 P sc.n a (E α)) :=
          add_le_add hm' (w121177 _ _ _)
      _ ≤ (20 * N * sc.e + sc.e) + ∑ _α : w536022 κ m, sc.e := by
          gcongr with α
          exact hn α (Finset.mem_univ _) (E α) ⟨w413653 α, hE.2 α⟩
      _ = 21 * N * sc.e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  have hc : (((5 * m : ℕ) : ℝ≥0) : ℝ) ≤ 5 * Θ := by push_cast; linarith
  have w134156 : 210 * Θ ^ 3 ≤ Θ ^ 6 := by
    have : (210 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 3]
    nlinarith [pow_pos (show (0:ℝ) < Θ by linarith) 3]
  have hfin : (((5 * m : ℕ) : ℝ≥0) : ℝ) * dist (w.A.w420401 P (w381257 Finset.univ fun α => x α))
      (w381257 Finset.univ fun α : w536022 κ m => w.v439092 P sc.n a (E α)) ≤ sc.T * sc.e := by
    calc _ ≤ (5 * Θ) * (21 * N * sc.e) := mul_le_mul hc hsum dist_nonneg (by linarith)
      _ ≤ (5 * Θ) * (21 * (2 * Θ ^ 2) * sc.e) := by gcongr
      _ = 210 * Θ ^ 3 * sc.e := by ring
      _ ≤ Θ ^ 6 * sc.e := mul_le_mul_of_nonneg_right w134156 hep.le
      _ ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right w671688 hep.le
  refine hfin.trans ?_
  have w836543 : sc.T * sc.e ≤ sc.T ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ w404670]
    nlinarith
  unfold w648824.v670591
  refine w836543.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))

end w920300.Filter.w658928
