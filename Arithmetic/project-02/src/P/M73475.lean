import P.M69339
import P.M28339
import P.M31113
import P.M17778

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
theorem w244987 : w723718 := by
  intro w605596 w251088 w395051 w735327 E n a B hn ha w170365
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c M0 hι hκ hΦ hΨ hak w646646 w598346 hθ
  have w809222 : 3 ≤ k := ha.trans hak
  have w009612 : Fintype.card Φ ≤ k := hΦ.trans hak
  obtain ⟨H⟩ := w605596 F ι κ Φ Ψ n k c hn w009612
  have w854536 := w439130.w906888.w042895.v999155.w091134 F
  obtain ⟨w647932, w416294, w662928, w423507⟩ := H.ne
  obtain ⟨-, w855981, w566835, w817497, w364789⟩ := H.small
  obtain ⟨-, w902674⟩ := H.place
  have w965683 : 0 ≤ c.θ := by linarith
  have w578897 : (3 : ℝ) ≤ k := by exact_mod_cast w809222
  have w058584 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have w053627 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w963490 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w971061 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have w617974 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w030549 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  set k' : ℕ := w485973 k with hk'
  have w655933 : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by simp [hk', w485973]
  have w632532 : (81000 : ℝ) ≤ k' := by rw [w655933]; nlinarith
  have w660213 : (0 : ℝ) < k' := by linarith
  set J : ℝ := (k' : ℝ) * c.θ with w513829
  have w281186 : 0 < J := mul_pos w660213 (by linarith)
  set t : ℝ := c.θ / J with ht
  have htJ : t * J = c.θ := div_mul_cancel₀ _ w281186.ne'
  have ht' : t = 1 / k' := by rw [ht, w513829]; field_simp
  have w846707 : 0 ≤ t := by rw [ht']; positivity
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hX1 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ (by linarith [Real.log_nonneg w110546])
  have w030011 : ((w965443 B k : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX1) hθ
  have w638418 : B k' ≤ w965443 B k := by
    have h1 : B k' + 1 ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (by exact_mod_cast w660213))
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow (by norm_num) _))
  have w793849 : (B k' : ℝ) ≤ c.θ := le_trans (by exact_mod_cast w638418) w030011
  have w055329 : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J :=
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (w965443 B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast w638418) (le_trans zero_le_one hX1)
      _ ≤ c.θ := hθ
      _ ≤ J := by rw [w513829]; nlinarith
  have w613851 : Fintype.card (Ext ι Φ Ψ) ≤ 5 * a ^ 2 := by
    simp only [Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have w982931 : Fintype.card (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have h5 : 5 * a ^ 2 ≤ k' := by
    have : a ^ 2 ≤ k ^ 4 := (Nat.pow_le_pow_left hak 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    simp only [hk', w485973]; linarith
  have h1s : 1 ≤ 5 * a ^ 2 := by nlinarith
  let N : Φ → Ψ → ℕ := fun f ψ => 10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)
  have w188020 : ∀ f ψ, 1 ≤ N f ψ ∧ 4 * N f ψ ≤ k' ∧ c.E + c.lam f ≤ 10 * k ^ 3 := by
    intro f ψ
    have hE := c.size.2.1
    have hl := (c.lead f).1.2.2.2
    have hm := min_le_right (c.mu f ψ) (k ^ 2)
    simp only [N, hk', w485973]
    generalize min (c.mu f ψ) (k ^ 2) = m at *
    generalize k ^ 2 = K2 at *
    generalize k ^ 3 = w513889 at *
    generalize k ^ 4 = w961996 at *
    omega
  let τ : Ext ι Φ Ψ → ℝ := Sum.elim (fun l => c.w l * t) (Sum.elim (fun j : Fin 4 => if j = 1 then t else 1 / 4)
    (Sum.elim (fun _ => 1 / 4) (fun x : Φ × Ψ × Bool => bif x.2.2 then 1 / 4 else (N x.1 x.2.1 : ℝ) * t)))
  let γ : ℕ → ℝ := fun _ => (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set M' : 𝓞 F := M0 * H.M * Θ * H.U with hM'
  have w596599 : w399445 n F ≤ c.θ := c.size.1
  have w307479 : 4 * w399445 n F ≤ J := by rw [w513829]; nlinarith
  have hq4 : w399445 n F ≤ 1 / 4 * J := by linarith
  have w502904 : t * k' = 1 := by rw [ht']; field_simp
  have w256465 : ∀ x : ℝ, 4 * x ≤ k' → x * t ≤ 1 / 4 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_right hx w846707]
  have w404545 : t ≤ 1 / 4 := by simpa using w256465 1 (by linarith)
  have hτ : ∀ l, w399445 n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    rintro (l | j | x | ⟨f, ψ, _ | _⟩)
    · have hw := c.size.2.2 l
      have hw1 : (1 : ℝ) ≤ c.w l := by exact_mod_cast hw.1
      have hwk : (c.w l : ℝ) ≤ k := by exact_mod_cast hw.2.1
      show w399445 n F ≤ c.w l * t * J ∧ (c.w l : ℝ) * t ≤ 1 / 4
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, w256465 _ (by rw [w655933]; nlinarith)⟩
    · show w399445 n F ≤ (if j = 1 then t else 1 / 4) * J ∧ (if j = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · exact ⟨by rw [htJ]; exact w596599, w404545⟩
      · exact ⟨hq4, le_rfl⟩
    · exact ⟨hq4, le_rfl⟩
    · obtain ⟨h1, h2, -⟩ := w188020 f ψ
      show w399445 n F ≤ (N f ψ : ℝ) * t * J ∧ (N f ψ : ℝ) * t ≤ 1 / 4
      have w860464 : (1 : ℝ) ≤ N f ψ := by exact_mod_cast h1
      have h2' : 4 * (N f ψ : ℝ) ≤ k' := by exact_mod_cast h2
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, w256465 _ h2'⟩
    · exact ⟨hq4, le_rfl⟩
  have w984426 : w370835 H.U ≤ w168457 H.U := (w854536 H.U H.U w416294 w416294).2.1
  have w443195 : ∀ j < 1, (1 : ℕ) ≤ k' ∧ H.U ∣ M' ∧ w370835 H.U ≤ J / 4 ∧ 0 ≤ γ j ∧
      γ j + 1 / (k' : ℝ) ≤ ((1 : ℕ) : ℝ) * (w370835 H.U / J) := by
    intro j _
    refine ⟨Nat.succ_le_of_lt (by exact_mod_cast w660213), dvd_mul_left _ _, ?_, by positivity, ?_⟩
    · rw [w513829, w655933]; nlinarith [mul_le_mul_of_nonneg_right w963490 w965683]
    · have : (10 * (k : ℝ) ^ 3 + 3) * t ≤ w370835 H.U / J := by
        rw [le_div_iff₀ w281186, mul_assoc, htJ]; exact w902674
      simp only [γ, Nat.cast_one, one_mul, ← ht']; push_cast; linarith
  have w759163 : M' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero w646646 w662928) w423507) w416294
  have w173483 : w370835 M' ≤ (k' : ℝ) * J := by
    rw [hM', (w854536 _ _ (mul_ne_zero (mul_ne_zero w646646 w662928) w423507) w416294).2.2.1,
      (w854536 _ _ (mul_ne_zero w646646 w662928) w423507).2.2.1, (w854536 _ _ w646646 w662928).2.2.1]
    have w625586 := (w854536 H.M H.M w662928 w662928).2.1
    rw [w513829, w655933]
    nlinarith [mul_le_mul_of_nonneg_right w963490 w965683, mul_le_mul_of_nonneg_right w053627 w965683,
      mul_le_mul_of_nonneg_right w058584 w965683]
  have w560534 := w170365 F (Ext ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) 1 k' J w613851 w982931 h1s h5 w055329
  obtain ⟨q, hq, w768266, hq'⟩ := w560534 (fun _ => .inr (.inl 0)) (fun _ => H.U) (fun _ => 1) τ γ M' w307479 hτ w443195 w759163 w173483
  have hlq := w723718.w631422 k (B k') c.θ w809222 w030011 q hq.two_le w768266
  have w083048 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have hi1 : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg w965683 w083048.le); rwa [le_div_iff₀ w083048] at this
  have w264240 : c.θ ≤ ((i : ℝ) + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q); rw [div_lt_iff₀ w083048] at this; exact this.le
  have w802658 : 0 < i := Nat.floor_pos.mpr (by rw [le_div_iff₀ w083048, one_mul]; exact hlq.1)
  obtain ⟨Y, e, w979622, w012778, w167856, w526117, w571957, w774199, w657156⟩ :=
    w251088 F ι κ Φ Ψ n k c H q i w809222 w009612 hq.two_le hi1 w264240 w802658
  have w697661 : 200 * (k : ℝ) ^ 4 * c.θ ≤ 1 / 4 * J := by rw [w513829, w655933]; nlinarith
  have hsize : ∀ l, w780992 n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      (B k' : ℝ) * (w168457 (Y l) - e l * Real.log q) ≤ J := by
    intro l
    obtain ⟨hfl, w297755, w032394⟩ := w774199 l
    refine ⟨hfl, ?_, (mul_le_mul_of_nonneg_left w032394 (Nat.cast_nonneg _)).trans hlq.2⟩
    rcases l with l | j | x | ⟨f, ψ, _ | _⟩
    · rw [(w979622 l).2]
      show ((c.w l * i : ℕ) : ℝ) * Real.log q ≤ c.w l * t * J
      rw [mul_assoc (c.w l : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · show _ ≤ (if j = 1 then t else 1 / 4) * J
      split_ifs with hj
      · subst hj; rw [w526117, htJ]; exact hi1
      · exact w297755.trans w697661
    · exact w297755.trans w697661
    · rw [(w571957 f ψ).1]
      show ((N f ψ * i : ℕ) : ℝ) * Real.log q ≤ (N f ψ : ℝ) * t * J
      rw [mul_assoc (N f ψ : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · exact w297755.trans w697661
  have w686387 : ∀ j, w723718.w366165 (w782342 c.ρ c.Λ c.μ c.use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) :=
    w723718.w435151 k _ _ _ _
      (fun i' m => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact_mod_cast hD.2.1 m)
      (fun f m => by exact_mod_cast (c.lead f).1.2.1 m)
      (fun f ψ hψ m => by exact_mod_cast (c.term f ψ hψ).1.2.1 m)
  have w498103 : ∀ j, (w782342 c.ρ c.Λ c.μ c.use j).totalDegree ≤ k + 3 :=
    w723718.w156087 k _ _ _ _
      (fun i' => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact hD.1)
      (fun f => (c.lead f).1.1) (fun f ψ hψ => (c.term f ψ hψ).1.1)
  have w471488 : k + 3 ≤ k' := by simp only [hk', w485973]; nlinarith
  have w813352 : (4 : ℝ) * k ≤ 1000 * (k : ℝ) ^ 4 := by nlinarith
  have w472424 : ∀ j, v665907 k' (B k') J (w782342 c.ρ c.Λ c.μ c.use j) := fun j => by
    refine ⟨(w498103 j).trans w471488, fun m => ?_⟩
    have hb : |(w782342 c.ρ c.Λ c.μ c.use j).coeff m| ≤ (((2 * k + 3) * 2 ^ k : ℕ) : ℤ) :=
      (w686387 j m).trans (by exact_mod_cast Nat.mul_le_mul_right _ (by omega))
    have w159769 := (w723718.w850587 (Nat.succ_le_of_lt (by positivity)) hb).trans
      (w723718.w262137 k w809222)
    have w493342 : 0 ≤ w439130.v023688 ((w782342 c.ρ c.Λ c.μ c.use j).coeff m) := by
      unfold w439130.v023688; exact Real.log_nonneg (le_max_left _ _)
    calc (B k' : ℝ) * w439130.v023688 ((w782342 c.ρ c.Λ c.μ c.use j).coeff m) ≤ c.θ * (4 * k) :=
          mul_le_mul w793849 w159769 w493342 w965683
      _ ≤ J := by rw [w513829, w655933]; nlinarith [mul_le_mul_of_nonneg_left w813352 w965683]
  obtain ⟨p, hp, σ, hpq, w573236, hkp, w225853⟩ := hq' Y e (w782342 c.ρ c.Λ c.μ c.use) hsize
    (fun j => ⟨w472424 j, w657156 j⟩) (fun _ _ => w012778)
  obtain ⟨w168633, w751579⟩ := (w723718.w949705 (K := w080701.w702044 p) hq hpq).exists_right_inv
  let z' : Ext ι Φ Ψ → v608917 p := fun l => w168633 ^ e l * σ (Y l)
  have w619208 : ∀ l, z' l = w168633 ^ e l * σ (Y l) := fun _ => rfl
  have hz' : ∀ l, (q : v608917 p) ^ e l * z' l = σ (Y l) := fun l => by
    rw [w619208, ← mul_assoc, ← mul_pow, w751579, one_pow, one_mul]
  have hK := w225853 z' hz'
  have w429202 : IsUnit w168633 := ⟨⟨w168633, q, by rw [mul_comm]; exact w751579, w751579⟩, rfl⟩
  have hσ' : IsUnit (σ M0 * σ H.M * σ Θ * σ H.U) := by simpa only [hM', map_mul] using w573236
  have w592261 : IsUnit (σ M0) :=
    isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have w856166 : IsUnit (σ H.M) :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have w717674 : IsUnit (σ Θ) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hσ')
  have hkk' : k < k' := by simp only [hk', w485973]; nlinarith
  have w076789 : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by
    have := c.size.2.1; have := (c.lead f).1.2.2.2; linarith
  have w044605 : ∀ f, 10 * k ^ 3 - c.E - c.lam f + c.lam f = 10 * k ^ 3 - c.E := fun f =>
    Nat.sub_add_cancel (Nat.le_sub_of_add_le (by linarith [w076789 f]))
  have w115762 : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤
      (((10 * k ^ 3 : ℕ) : ℝ) - c.E - c.lam f + c.mu f ψ) * t := by
    intro f ψ
    show (N f ψ : ℝ) * t ≤ _
    refine mul_le_mul_of_nonneg_right ?_ w846707
    have hm : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ c.mu f ψ := by exact_mod_cast min_le_left _ _
    show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.sub_sub, Nat.cast_sub (w076789 f), Nat.cast_add]
    linarith
  have w616357 : τ (.inr (.inl 1)) = t := by
    show (if (1 : Fin 4) = 1 then t else 1 / 4) = t
    rw [if_pos rfl]
  refine ⟨p, hp, σ, w168633 ^ i, w429202.pow i, w592261, hkk'.trans hkp, ?_⟩
  intro P hP
  obtain ⟨R, w646782, w147365⟩ := w395051 p n k k' (10 * k ^ 3) c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use τ t P hn
    w471488 w846707 (fun l => rfl) w616357 w115762 hP.1 hP.2
  have h0 := hK _ w646782
  set w476996 : ι → v608917 p := fun l => (w168633 ^ i) ^ c.w l * σ (c.z l) with w808970
  have w386468 : (fun l => z' (.inl l)) = w476996 := funext fun l => by
    show w168633 ^ e (.inl l) * σ (Y (.inl l)) = (w168633 ^ i) ^ c.w l * σ (c.z l)
    rw [(w979622 l).1, (w979622 l).2, ← pow_mul, mul_comm (c.w l) i]
  obtain ⟨hb1, -, w924906, w604278⟩ := w735327 p n k ι κ c.ρ w476996 hn
  obtain ⟨hB1, -, -, -⟩ := w735327 p n k (Ext ι Φ Ψ) κ (fun j => rename Sum.inl (c.ρ j)) z' hn
  have w855606 : ∀ R' : w090445 p n ι, ev (w080701.w702044 p) (fun _ => n) z' (v973109 p n R') =
      ev (w080701.w702044 p) (fun _ : ι => n) w476996 R' := fun R' => by rw [w604278, w386468]
  have hw : ∀ (f : MvPolynomial ι ℤ) (D : ℕ), f.IsWeightedHomogeneous c.w D →
      aeval w476996 f = (w168633 ^ i) ^ D * σ (aeval c.z f) := fun f D hf => by
    rw [w723718.w104209]
    exact w723718.w191217 c.w (w168633 ^ i) (fun l => σ (c.z l)) f D hf
  have w401770 : ∀ j, aeval w476996 (c.ρ j) = 0 := fun j => by
    obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
    rw [hw _ D hD.2.2.1, hz, map_zero, mul_zero]
  have w946843 : ∀ f, ev (w080701.w702044 p) (fun _ : ι => n) w476996 (w899055 p n (c.Λ f)) =
      ((w168633 ^ i) ^ c.lam f * σ (aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) := fun f => by
    rw [hb1, hw _ _ (c.lead f).1.2.2.1]
  have w412822 : ∀ f, ∀ ψ ∈ c.use f, ev (w080701.w702044 p) (fun _ : ι => n) w476996 (w899055 p n (c.μ f ψ)) =
      ((w168633 ^ i) ^ c.mu f ψ * σ (aeval c.z (c.μ f ψ))).coeff 0 ^ p ^ (n - 1) := fun f ψ hψ => by
    rw [hb1, hw _ _ (c.term f ψ hψ).1.2.2.1]
  have hrel : ∀ f, ev (w080701.w702044 p) (fun _ : ι => n) w476996 (w899055 p n (c.Λ f)) *
      ev (w080701.w702044 p) (fun _ : ι => n) w476996 P = ∑ ψ ∈ c.use f,
        ev (w080701.w702044 p) (fun _ : ι => n) w476996 (w899055 p n (c.μ f ψ)) *
          ev (w080701.w702044 p) (fun _ : ι => n) w476996 (R f ψ) := fun f => by
    have := w924906 w401770 _ (w147365 f)
    rw [map_sub, sub_eq_zero, map_mul, map_sum] at this
    simpa only [map_mul] using this
  rw [map_mul, map_sum] at h0
  simp only [map_sum, map_mul, hB1, aeval_X, w855606] at h0
  have w590399 : IsUnit (z' (.inr (.inl 1))) := by rw [w619208, w167856]; exact (w429202.pow _).mul w856166
  have hsum : ∑ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (w080701.w702044 p) (fun _ : ι => n) w476996 (R f ψ) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (pow_ne_zero _ (w439130.w906888.w042895.w682044.v467074 w590399))
    · exact h
  have w220495 : ∀ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (w080701.w702044 p) (fun _ : ι => n) w476996 (R f ψ) = (w168633 ^ ((10 * k ^ 3 - c.E) * i) *
        σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) * ev (w080701.w702044 p) (fun _ : ι => n) w476996 P := by
    intro f
    have hsplit : ∀ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) =
        (w168633 ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * σ (H.y f)).coeff 0 ^ p ^ (n - 1) *
          ev (w080701.w702044 p) (fun _ : ι => n) w476996 (w899055 p n (c.μ f ψ)) := by
      intro ψ hψ
      rw [w412822 f ψ hψ, ← mul_pow, ← WittVector.mul_coeff_zero, w619208, (w571957 f ψ).1, (w571957 f ψ).2 hψ,
        min_eq_left (c.term f ψ hψ).1.2.2.2, add_mul, pow_add, ← pow_mul, map_mul, mul_comm (c.mu f ψ) i]
      congr 2
      ring
    have heq : w168633 ^ ((10 * k ^ 3 - c.E) * i) = w168633 ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * (w168633 ^ i) ^ c.lam f := by
      rw [← pow_mul, ← pow_add, mul_comm i, ← add_mul, w044605 f]
    rw [Finset.sum_congr rfl fun ψ hψ => by rw [hsplit ψ hψ, mul_assoc], ← Finset.mul_sum, ← hrel f, w946843 f,
      ← mul_assoc, ← mul_pow, ← WittVector.mul_coeff_zero, heq, map_mul]
    congr 3
    ring
  rw [Finset.sum_congr rfl fun f _ => w220495 f, ← Finset.sum_mul] at hsum
  have w613992 : ∑ f, (w168633 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) =
      ((w168633 ^ ((10 * k ^ 3 - c.E) * i) * σ Θ).coeff 0) ^ p ^ (n - 1) := by
    rw [hΘ, map_sum, Finset.mul_sum]
    rw [show ((∑ f, w168633 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0) =
      ∑ f, (w168633 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 from
        map_sum (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)) _ _]
    rw [sum_pow_char_pow]
  rw [w613992] at hsum
  rcases mul_eq_zero.mp hsum with h | h
  · exact absurd h (pow_ne_zero _ (w439130.w906888.w042895.w682044.v467074 ((w429202.pow _).mul w717674)))
  · exact h

end w439130.Flat
