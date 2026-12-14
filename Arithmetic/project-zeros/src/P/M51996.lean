module

public import P.M48366
public import P.M08298
public import P.M17583
public import P.M10356
public import P.M83637
public import P.M03106
public import P.M24918

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w348364

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem w880809 {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (J : w.w514595 sc m₁ a) (J' : w.w514595 sc m₂ a)
    {Δ : Type} [Fintype Δ] {c : w131897 → Δ} (hc : Loc c) (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T)
    {X' : w131897 → ZMod m₂} (hX' : w369767 X') (w658256 : Indep X' c) (κ : Δ → ℤ) {X : w131897 → ZMod m₁} (hX : w369767 X)
    {τ₀ : ℝ} (w242663 : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2) (hpr : v780494 (fun o => w136914 X o ≠ κ (c o) + w136914 X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ w851296 w.A.tow058570 c) (J'.Y X' ⊞₂ w851296 w.A.tow058570 c) ≤
      22 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.w282656
  have w163972 : 0 ≤ τ₀ := le_trans (v724198.w814336 _) hpr
  have w190203 : (0 : ℝ) < m₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₁)
  have w363424 : (0 : ℝ) < m₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₂)
  have w892596 : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.A.w420401 P (J.Y X) ⊞₂ w.A.w420401 P (w851296 w.A.tow058570 c))
        (w.A.w420401 P (J'.Y X') ⊞₂ w.A.w420401 P (w851296 w.A.tow058570 c)) ≤
          2 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.w953472 sc.e _ := J.names X hX
    have n₂ : sc.ω.w953472 sc.e _ := J'.names X' hX'
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω n₁ n₂)
      (by linarith [le_trans sc.w174030 (one_div_le_one_div_of_le (by norm_num) sc.w487912)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have w683593 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 w768970) (Nat.cast_nonneg _)).trans sc.w746105
    have w773064 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) w768970 _
    have w125084 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / m₁ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w190203]
      linarith only [w773064, J.hat]
    have w091341 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / m₂ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w363424]
      linarith only [w773064, J'.hat]
    obtain ⟨E', w783851, w237958, w745764, -⟩ := w467527 hX' w658256 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    obtain ⟨E'', w005286⟩ := w104564 (m := (P : ℕ) ^ sc.n) hX
    obtain ⟨E, w730890⟩ : ∃ E : w131897 → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have w904687 : w369767 E := by
      rw [w730890]
      exact (Indep.w381272 w783851 w237958 fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have w515585 : v780494 (fun ω => E ω ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 X) ω) ≤ sc.τ / 10 + τ₀ := by
      have hsum := v724198.w268309 (B := fun ω => E' ω ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 X') ω)
        (C := fun ω => w136914 X ω ≠ κ (c ω) + w136914 X' ω)
        (A := fun ω => E ω ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 X) ω) ?_
      · linarith
      · intro ω hB hC hA
        apply hA
        push_neg at hB hC
        simp only [w398963] at hB ⊢
        rw [w730890]
        beta_reduce
        rw [hC, hB]
        push_cast
        ring
    have w772245 : v780494 (fun ω => E'' ω ≠ E ω) ≤ 2 * τ₀ + 2 * sc.τ := by
      have := w239044.w652197 w005286 (⟨w904687, w515585⟩ : w239044 (sc.τ / 10 + τ₀) E (w136914 X))
      linarith
    have d₁ := h₁ E'' ⟨w005286.1, by linarith [w005286.2]⟩
    have d₂ := h₂ E' ⟨w783851, by linarith⟩
    have w685942 := w.w358116 P J.w321324 J.le_one w005286.1 w904687 w772245 w242663 w683593
    have hcone : w.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) c = w.v439092 P sc.n a E' ⊞₂ w851296 (w.A.res P) c := by
      simp only [w178017.v439092, dif_pos h7]
      rw [← (w.core P).w740514 hc, ← (w.core P).w046540, ← (w.core P).w046540]
      congr 1
      rw [w730890]
      have := w883580.Cone.w465249 (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.w321324
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) w783851 w237958
      simpa only [one_smul] using this
    rw [w405871 P hc]
    have t₁ : dist (w.A.w420401 P (J.Y X) ⊞₂ w851296 (w.A.res P) c) (w.v439092 P sc.n a E'' ⊞₂ w851296 (w.A.res P) c) ≤
        sc.e + 0 := by
      refine le_trans (w933315 _ _ _ _) ?_
      rw [dist_self]
      exact add_le_add d₁ le_rfl
    have t₂ : dist (w.v439092 P sc.n a E'' ⊞₂ w851296 (w.A.res P) c) (w.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) c) ≤
        4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T + 0 := by
      refine le_trans (w933315 _ _ _ _) ?_
      rw [dist_self]
      exact add_le_add w685942 le_rfl
    have t₃ : dist (w.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) c) (w.A.w420401 P (J'.Y X') ⊞₂ w851296 (w.A.res P) c) ≤
        sc.e + 0 := by
      rw [hcone]
      refine le_trans (w933315 _ _ _ _) ?_
      rw [dist_self, dist_comm]
      exact add_le_add d₂ le_rfl
    have t := dist_triangle4 (w.A.w420401 P (J.Y X) ⊞₂ w851296 (w.A.res P) c) (w.v439092 P sc.n a E'' ⊞₂ w851296 (w.A.res P) c)
      (w.v439092 P sc.n a E ⊞₂ w851296 (w.A.res P) c) (w.A.w420401 P (J'.Y X') ⊞₂ w851296 (w.A.res P) c)
    linarith
  have hH : H c ≤ sc.G := by
    have h1 := w340130 hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.w487912]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.w935568]
  have hG : 100 ≤ sc.G := le_trans sc.w487912 sc.w935568
  have he : 0 < sc.e := sc.w126749
  have he1 : sc.e ≤ 1 := le_trans sc.w174030 (by rw [div_le_one (by linarith [sc.w487912])]; linarith [sc.w487912])
  have hF0 : (w851296 w.A.tow058570 c).v463997 = 0 := (w.A.tow058570.w292090 (w437213 hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have w922682 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := w443747 w hc hsq he he1 (by rw [w922682]; exact hH)
  rw [w922682] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.w560566 sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) w892596
  linarith

theorem w671852 (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (w895695 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : w841544 sc) (w173335 : w.w514595 sc Q a) (w488843 : w.w514595 sc Q' a) {W : w131897 → ZMod Q'}
    {B : w131897 → ZMod Q} {X : w131897 → ZMod q} (w282279 : w369767 fun o => (W o, (B o, X o))) :
    dist (w488843.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) ⊞₂ w851296 w.A.tow058570 W)
      (w173335.Y (fun o => B o + ((X o).val : ZMod Q)) ⊞₂ w851296 w.A.tow058570 W) ≤ 2 / sc.T := by
  classical
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w085620 : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q')
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
  have w071167 : q ≤ Q := by
    have : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (Nat.cast_nonneg q) w957931).trans hQ
    exact_mod_cast this
  have w038899 : Q ≤ Q' := by
    have : (Q : ℝ) ≤ Q' := (le_mul_of_one_le_right (Nat.cast_nonneg Q) w957931).trans hQ'
    exact_mod_cast this
  have hp : w369767 (v908891 W (fun o => (B o, X o))) := w282279
  obtain ⟨w527015, w698812, w603770⟩ := w250976.1 hp
  have hp₂ : w369767 (v908891 B X) := w698812
  obtain ⟨w955620, -, w553871⟩ := w250976.1 hp₂
  have w406998 : w369767 fun o => B o + ((X o).val : ZMod Q) := by
    have := (Indep.w381272 w955620 w553871 fun x : ZMod q => Equiv.addRight ((x.val : ℕ) : ZMod Q)).1
    simpa using this
  have w295312 : w369767 fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') := by
    have := (Indep.w381272 w527015 w603770 fun r : ZMod Q × ZMod q =>
      Equiv.addRight (((r.2.val : ℕ) : ZMod Q') + ((r.1.val : ℕ) : ZMod Q'))).1
    simpa [add_assoc] using this
  have hVW : Indep (fun o => B o + ((X o).val : ZMod Q)) W := by
    refine (Indep.mono w603770 (fun ω ω' e => e) ?_).symm
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    simp only [e.1, e.2]
  have hcard : (Fintype.card (ZMod Q') : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _
    calc (Q' : ℝ) = Real.exp (Real.log Q') := (Real.exp_log w085620).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (w895695.trans h1)
  have hpr : v780494 (fun o => w136914 (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) o ≠
      ((W o).val : ℤ) + w136914 (fun o => B o + ((X o).val : ZMod Q)) o) ≤ (q : ℝ) / Q + (Q : ℝ) / Q' := by
    have h₁ := w961856.w112160 w955620 q
    have h₂ := w961856.w112160 w527015 Q
    refine le_trans (v724198.w268309 (B := fun o => Q ≤ (B o).val + q) (C := fun o => Q' ≤ (W o).val + Q) ?_)
      (add_le_add h₁ h₂)
    intro o hB hC hA
    apply hA
    push_neg at hB hC
    have hx := (X o).val_lt
    have e₁ : (((X o).val : ℕ) : ZMod Q).val = (X o).val := ZMod.val_natCast_of_lt (by omega)
    have e₂ : (B o + (((X o).val : ℕ) : ZMod Q)).val = (B o).val + (X o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₁]; omega), e₁]
    have e₃ : (((X o).val : ℕ) : ZMod Q').val = (X o).val := ZMod.val_natCast_of_lt (by omega)
    have e₄ : (((B o).val : ℕ) : ZMod Q').val = (B o).val := ZMod.val_natCast_of_lt (by omega)
    have e₅ : (W o + (((X o).val : ℕ) : ZMod Q')).val = (W o).val + (X o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₃]; omega), e₃]
    have e₆ : (W o + (((X o).val : ℕ) : ZMod Q') + (((B o).val : ℕ) : ZMod Q')).val =
        (W o).val + (X o).val + (B o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₅, e₄]; omega), e₅, e₄]
    simp only [w136914]
    rw [e₆, e₂]
    push_cast
    ring
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / sc.T := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 100 := by rw [hr]; exact one_div_le_one_div_of_le (by norm_num) w879478
  have w287887 : r * sc.T = 1 := by rw [hr]; field_simp
  have w462571 : ∀ k : ℕ, (sc.T ^ k)⁻¹ = r ^ k := fun k => by rw [hr, one_div, inv_pow]
  have w035608 : (q : ℝ) / Q ≤ r ^ 10 := by
    rw [← w462571, div_le_iff₀ w307765]
    calc (q : ℝ) = q * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
      _ ≤ Q * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = (sc.T ^ 10)⁻¹ * Q := mul_comm _ _
  have w843468 : (Q : ℝ) / Q' ≤ r ^ 10 := by
    rw [← w462571, div_le_iff₀ w085620]
    calc (Q : ℝ) = Q * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
      _ ≤ Q' * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hQ' (by positivity)
      _ = (sc.T ^ 10)⁻¹ * Q' := mul_comm _ _
  have w498077 : r ^ 10 ≤ r ^ 8 := pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num)
  have w763419 : r ^ 8 ≤ r ^ 2 / 6 := by
    have w911673 : r ^ 6 ≤ r := pow_le_of_le_one hr0.le (by linarith) (by norm_num)
    have : r ^ 8 = r ^ 6 * r ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos hr0 2]
  have he : sc.e ≤ r := by rw [hr]; exact sc.w174030
  have w251178 : sc.e / sc.T ≤ r ^ 2 := by
    rw [div_eq_mul_one_div, ← hr, sq]
    exact mul_le_mul_of_nonneg_right he hr0.le
  have w925897 : sc.τ ≤ r ^ 8 := by
    have h1 := sc.w840497
    have h2 : (sc.e / sc.T) ^ 4 ≤ (r ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.w126749.le w404670.le) w251178 4
    have h3 : (r ^ 2) ^ 4 = r ^ 8 := by ring
    linarith
  have w151134 : 0 < sc.τ := sc.w282656
  set x := 2 * ((q : ℝ) / Q + (Q : ℝ) / Q') + 2 * sc.τ with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have w418287 : x ≤ 6 * r ^ 8 := by rw [hx]; linarith
  have hx2 : x ≤ r ^ 2 := by linarith
  have hxh : x ≤ 1 / 2 := by nlinarith [pow_pos hr0 2]
  have hsx : √x ≤ r := by
    calc √x ≤ √(r ^ 2) := Real.sqrt_le_sqrt hx2
      _ = r := Real.sqrt_sq hr0.le
  have w254762 : x * sc.T ≤ √x := by
    have w104336 := Real.sqrt_nonneg x
    calc x * sc.T = √x * (√x * sc.T) := by rw [← mul_assoc, Real.mul_self_sqrt hx0]
      _ ≤ √x * (r * sc.T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsx w404670.le) w104336
      _ = √x := by rw [w287887, mul_one]
  have hf := w101608 hx0 (u := 2 * r ^ 2) (by positivity) hxh
    (by nlinarith [pow_pos hr0 8]) w254762
  have w904120 : sc.e ≤ r ^ 20 := by
    have h := hT.2.2
    rw [show (-20 : ℝ) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
      show (20 : ℤ) = ((20 : ℕ) : ℤ) by norm_num, zpow_natCast, w462571] at h
    exact h
  have w441559 : sc.e ≤ r ^ 2 := w904120.trans (pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num))
  have key := w880809 w488843 w173335 w527015.1 hcard w406998 hVW (fun d : ZMod Q' => (d.val : ℤ)) w295312
    (τ₀ := (q : ℝ) / Q + (Q : ℝ) / Q') (by rw [← hx]; linarith) hpr
  rw [← hx] at key
  have w791868 : 2 / sc.T = 2 * r := by rw [hr]; ring
  rw [w791868]
  nlinarith [pow_pos hr0 2]

end w920300.w648824.w348364

