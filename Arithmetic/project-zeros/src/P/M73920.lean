module

public import P.M09698
public import P.M14048
public import P.M63372
public import P.M89178

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

private theorem w315718 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} (h : y.Y = y'.Y) : y = y' := by
  obtain ⟨Y, e, m, f⟩ := y
  obtain ⟨Y', e', m', f'⟩ := y'
  dsimp only at h
  subst h
  rfl

private theorem w105647 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} {e : ℝ}
    (h : v477383.w623087 y y' e) (c : ℝ≥0) : v477383.w623087 (w889322.smul c y) (w889322.smul c y') (c * e) := by
  intro X hX
  show dist (c • y.Y X) (c • y'.Y X) ≤ c * e
  rw [w903466.v039638]
  exact mul_le_mul_of_nonneg_left (h X hX) c.2

private theorem w154147 {w : w883580.w178017} {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {y y' : w889322 w Γ} {e : ℝ}
    (h : v477383.w623087 y y' e) (c : ℝ≥0) (φ : Γ → Θ) : v477383.w623087 (v477383.w062687 c φ y) (v477383.w062687 c φ y') e := by
  intro X hX
  show dist (y.Y X ⊞₂ c • w851296 w.A.tow058570 fun o => φ (X o))
    (y'.Y X ⊞₂ c • w851296 w.A.tow058570 fun o => φ (X o)) ≤ e
  refine (w903466.w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h X hX

private theorem w306788 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) {ρ : ℝ≥0} (hρ : ρ ≠ 0)
    (y : Fin k → w889322 w Γ) :
    v477383.w482450 hν pt t R (fun v => w889322.smul ρ (y v)) = w889322.smul ρ (v477383.w482450 hν pt (t * ρ) R y) := by
  apply w315718
  funext X
  have hd : v477383.w143472 hν t R (fun v => w889322.smul ρ (y v)) X = v477383.w143472 hν (t * ρ) R y X := by
    simp only [v477383.w143472, w889322.smul, smul_smul]
  show ((k : ℝ≥0) * t)⁻¹ • ((v477383.w143472 hν t R (fun v => w889322.smul ρ (y v)) X).v565840.v892529
      ((pt.1 : ℚ), (pt.2 : ℚ))).w219048
    = ρ • (((k : ℝ≥0) * (t * ρ))⁻¹ • ((v477383.w143472 hν (t * ρ) R y X).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048)
  rw [hd, smul_smul]
  congr 1
  rw [show (k : ℝ≥0) * (t * ρ) = ρ * ((k : ℝ≥0) * t) by ring, mul_inv ρ, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]

theorem w692109 : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (R : ℕ), 1 ≤ ϖ → (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (z : v617641 → w889322 w Γ) (ρ : ℝ≥0) (δ : ℝ),
      (∀ v, Le act (z v) (w889322.w780036 ρ) δ) → 0 ≤ δ → sc.T ≤ ϖ →
      ∀ o : ℝ, 0 ≤ o → o * sc.T ≤ 1 →
      (∀ v, v477383.w790130 (w889322.smul (w364621 v) (z v)) (R / ϖ) o) →
      (∃ R₀ : ℕ, ∀ v, v477383.w790130 (w889322.smul (w364621 v) (w889322.w780036 (w := w) (Γ := Δ) ρ)) (R₀ / ϖ) o) →
      Le act (v477383.w145985 (5 * ρ) (w966174 ϖ R z)) (w889322.w780036 (5 * ρ)) (C * δ + w648824.v670591 sc 5) := by
  refine ⟨12, 1, ?_⟩
  intro w sc g w556666 Θ hΘ w671688 ϖ R w783453 w235926 w751564 Γ Δ _ _ act z ρ δ hz hδ w070453 o ho w939206 w484762 w736285
  obtain ⟨R₀, hF⟩ := w736285
  have w845218 : (0 : ℝ≥0) < ϖ := lt_of_lt_of_le one_pos w783453
  have w167635 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  have h1 : ∀ i : Fin 3, Le act (w889322.smul (w364621 (w071925 i)) (z (w071925 i)))
      (w889322.smul (w364621 (w071925 i)) (w889322.w780036 (w := w) (Γ := Δ) ρ)) (4 * δ) := by
    intro i
    refine v477383.w879698 (v477383.w196144 (hz (w071925 i)) (w364621 (w071925 i))) ?_
    have : (w364621 (w071925 i) : ℝ) ≤ 4 := by
      cases h : w071925 i <;> simp [w364621]
      norm_num
    nlinarith
  have h2 := v477383.w322387 w999859 (pt := (1, 0)) ⟨by decide, fun v => by simp⟩ (by norm_num) w845218 (R := R) (R' := R₀) h1
    (fun i => w484762 (w071925 i)) (fun i => hF (w071925 i))
  have h3 : Le act (w966174 ϖ R z) (w889322.smul 3 (v477383.w482450 w999859 (1, 0) ϖ R₀
      fun i => w889322.smul (w364621 (w071925 i)) (w889322.w780036 (w := w) (Γ := Δ) ρ)))
      (3 * (4 * δ + 20 * o + 100 / ϖ)) := by
    rw [w966174]
    convert v477383.w196144 h2 3 using 1
    push_cast
    ring
  have h4 : v477383.w623087 (w889322.smul 3 (v477383.w482450 w999859 (1, 0) ϖ R₀
      fun i => w889322.smul (w364621 (w071925 i)) (w889322.w780036 (w := w) (Γ := Δ) ρ)))
      (w889322.w780036 (w := w) (Γ := Δ) (10 * ρ)) (400 * o + 4000 / ϖ) := by
    rcases eq_zero_or_pos ρ with hρ | hρ
    · subst hρ
      have w337609 : (fun i : Fin 3 => w889322.smul (w364621 (w071925 i)) (w889322.w780036 (w := w) (Γ := Δ) 0))
          = fun _ => (v477383.v665726 : w889322 w Δ) := by
        funext i
        apply w315718
        funext X
        show w364621 (w071925 i) • (0 : ℝ≥0) • w851296 w.A.tow058570 X = (0 : w.A.M.F)
        rw [w903466.v720974, w903466.v171606]
      have f670928 : w889322.w780036 (w := w) (Γ := Δ) (10 * 0) = w889322.smul 3 (v477383.v665726 : w889322 w Δ) := by
        apply w315718
        funext X
        show (10 * 0 : ℝ≥0) • w851296 w.A.tow058570 X = (3 : ℝ≥0) • (0 : w.A.M.F)
        rw [mul_zero, w903466.v720974, w903466.v171606]
      rw [w337609, f670928]
      have w333658 : v477383.w790130 (v477383.v665726 : w889322 w Δ) (R₀ / ϖ) o := by
        intro X hX
        obtain ⟨u, hu, -⟩ := hF (w071925 0) X hX
        refine ⟨(0 : ℝ≥0) • u, (hu.smul 0).mono (by simp; positivity), ?_⟩
        show dist ((0 : ℝ≥0) • u) (0 : w.A.M.F) ≤ o
        rw [w903466.v720974, dist_self]
        exact ho
      have hc := v477383.w914079 w999859 w167635 (by norm_num) w845218 (R := R₀) (v477383.v665726 : w889322 w Δ) w333658
      refine w920300.v193216.w467935.w649958 (w105647 hc 3) ?_
      have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
      have e1 : (22 : ℝ) / ϖ = 22 * (1 / ϖ) := by ring
      have e2 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
      rw [e1, e2]
      push_cast
      nlinarith
    · have w401770 : ρ ≠ 0 := hρ.ne'
      have hρr : (0 : ℝ) < ρ := hρ
      set n : Fin 3 → ℕ := ![4, 3, 3] with hn
      have el : (fun i : Fin 3 => w889322.smul (w364621 (w071925 i)) (w889322.w780036 (w := w) (Γ := Δ) ρ))
          = fun i => w889322.smul ρ (v477383.w062687 (n i : ℝ≥0) id (v477383.v665726 : w889322 w Δ)) := by
        funext i
        apply w315718
        funext X
        show w364621 (w071925 i) • ρ • w851296 w.A.tow058570 X
          = ρ • ((0 : w.A.M.F) ⊞₂ (n i : ℝ≥0) • w851296 w.A.tow058570 fun o => id (X o))
        rw [w903466.w305512, smul_smul, smul_smul]
        congr 1
        fin_cases i <;> simp [n, w364621, w071925, mul_comm]
      rw [el, w306788 w999859 (1, 0) ϖ R₀ w401770]
      have ht : (0 : ℝ≥0) < ϖ * ρ := mul_pos w845218 hρ
      have w735639 : (0 : ℝ) < ϖ := w845218
      have hz : v477383.w790130 (v477383.v665726 : w889322 w Δ) (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro X hX
        obtain ⟨u, hu, -⟩ := hF (w071925 0) X hX
        refine ⟨(0 : ℝ≥0) • u, (hu.smul 0).mono (by simp; positivity), ?_⟩
        show dist ((0 : ℝ≥0) • u) (0 : w.A.M.F) ≤ o / ρ
        rw [w903466.v720974, dist_self]
        positivity
      have w191572 : ∀ v, v477383.w790130 (v477383.w062687 (n v : ℝ≥0) id (v477383.v665726 : w889322 w Δ))
          (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro v X hX
        obtain ⟨u, hu, hd⟩ := hF (w071925 v) X hX
        have w445233 : (v477383.w062687 (n v : ℝ≥0) id (v477383.v665726 : w889322 w Δ)).Y X
            = ρ⁻¹ • (w889322.smul (w364621 (w071925 v)) (w889322.w780036 (w := w) (Γ := Δ) ρ)).Y X := by
          have := congrArg (fun y : w889322 w Δ => y.Y X) (congrFun el v)
          rw [this]
          show _ = ρ⁻¹ • ρ • _
          rw [smul_smul, inv_mul_cancel₀ w401770, one_smul]
        refine ⟨ρ⁻¹ • u, ?_, ?_⟩
        · have := hu.smul ρ⁻¹
          convert this using 1
          push_cast
          field_simp
        · rw [w445233, w903466.v039638]
          push_cast
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hd (by positivity)
      have w203289 : v477383.w790130 (w889322.w780036 (w := w) (Γ := Δ) 1) (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro X hX
        obtain ⟨u, hu, hd⟩ := hF (w071925 0) X hX
        have w445233 : (w889322.w780036 (w := w) (Γ := Δ) 1).Y X
            = (4 * ρ)⁻¹ • (w889322.smul (w364621 (w071925 0)) (w889322.w780036 (w := w) (Γ := Δ) ρ)).Y X := by
          show (1 : ℝ≥0) • w851296 w.A.tow058570 X = (4 * ρ)⁻¹ • w364621 (w071925 0) • ρ • w851296 w.A.tow058570 X
          rw [smul_smul, smul_smul]
          congr 1
          simp only [w071925, w364621, Matrix.cons_val_zero]
          field_simp
        refine ⟨(4 * ρ)⁻¹ • u, ?_, ?_⟩
        · refine (hu.smul (4 * ρ)⁻¹).mono ?_
          have h1 : (0 : ℝ) ≤ R₀ / ϖ := by positivity
          rw [show (R₀ : ℝ) / ((ϖ * ρ : ℝ≥0) : ℝ) = (ρ : ℝ)⁻¹ * (R₀ / ϖ) by push_cast; field_simp]
          refine mul_le_mul_of_nonneg_right ?_ h1
          push_cast
          rw [inv_le_inv₀ (by positivity) hρr]
          linarith
        · rw [w445233, w903466.v039638]
          push_cast
          have : ((4 : ℝ) * ρ)⁻¹ * dist u _ ≤ ((4 : ℝ) * ρ)⁻¹ * o :=
            mul_le_mul_of_nonneg_left hd (by positivity)
          refine this.trans ?_
          rw [div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_right ?_ ho
          rw [inv_le_inv₀ (by positivity) hρr]; linarith
      have hB := v173046.w614230 w999859 w167635 (by norm_num) ht n (fun _ => (v477383.v665726 : w889322 w Δ))
        (fun _ => hz) w191572 w203289
      have hC := v477383.w914079 w999859 w167635 (by norm_num) ht (R := R₀) (v477383.v665726 : w889322 w Δ) hz
      have hD := w154147 hC (((∑ v, n v : ℕ) : ℝ≥0) / 3) id
      have hE := w920300.v193216.w467935.w503970 hB hD
      have hG := w105647 (w105647 hE ρ) 3
      have w368920 : w889322.smul 3 (w889322.smul ρ (v477383.w062687 (((∑ v, n v : ℕ) : ℝ≥0) / 3) id (v477383.v665726 : w889322 w Δ)))
          = w889322.w780036 (w := w) (Γ := Δ) (10 * ρ) := by
        apply w315718
        funext X
        show (3 : ℝ≥0) • ρ • ((0 : w.A.M.F) ⊞₂ (((∑ v, n v : ℕ) : ℝ≥0) / 3) • w851296 w.A.tow058570 fun o => id (X o))
          = (10 * ρ) • w851296 w.A.tow058570 X
        rw [w903466.w305512, smul_smul, smul_smul]
        congr 1
        simp [n, Fin.sum_univ_three]
        ring
      rw [w368920] at hG
      refine w920300.v193216.w467935.w649958 hG ?_
      have hs : (∑ v, (n v : ℝ)) = 10 := by
        simp [n, Fin.sum_univ_three]; norm_num
      rw [hs]
      have w221971 : (ρ : ℝ) * (10 * (1 + 10) * (o / ρ) + 100 * (1 + 10) / ((ϖ : ℝ) * ρ)
          + (2 * (o / ρ) + 22 / ((ϖ : ℝ) * ρ))) = 112 * o + 1122 * (1 / ϖ) := by
        field_simp
        ring
      have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
      have e2 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
      push_cast
      rw [w221971, e2]
      nlinarith
  have h5 := v477383.w958393 h3 h4
  have w911673 := v477383.w920738 h5 (5 * ρ)
  have h7 : v477383.w623087 (v477383.w145985 (5 * ρ) (w889322.w780036 (w := w) (Γ := Δ) (10 * ρ)))
      (w889322.w780036 (w := w) (Γ := Δ) (5 * ρ)) 0 := by
    rcases eq_zero_or_pos ρ with hρ | hρ
    · subst hρ
      have key := w920300.Filter.w241133.w317564 (w889322.w780036 (w := w) (Γ := Δ) 0) 0
      have w986238 : w889322.w780036 (w := w) (Γ := Δ) (10 * 0) =
          v477383.add (w889322.smul 0 (w889322.w780036 (w := w) (Γ := Δ) 0)) (w889322.w780036 0) := by
        apply w315718
        funext X
        show (10 * 0 : ℝ≥0) • w851296 w.A.tow058570 X = (0 : ℝ≥0) • (0 : ℝ≥0) • w851296 w.A.tow058570 X ⊞₂ (0 : ℝ≥0) • w851296 w.A.tow058570 X
        simp
      have w779527 : w889322.w780036 (w := w) (Γ := Δ) (5 * 0) = w889322.smul 0 (w889322.w780036 (w := w) (Γ := Δ) 0) := by
        apply w315718
        funext X
        show (5 * 0 : ℝ≥0) • w851296 w.A.tow058570 X = (0 : ℝ≥0) • (0 : ℝ≥0) • w851296 w.A.tow058570 X
        simp
      rw [w986238, w779527, mul_zero]
      exact key
    · have key := w920300.v193216.w467935.w134492 (w := w) (5 * ρ) (10 * ρ) (by positivity)
        (by rw [show (10 : ℝ≥0) * ρ = 5 * ρ + 5 * ρ by ring]; exact le_add_of_nonneg_left (by positivity))
        (v477383.v665726 : w889322 w Δ)
      have w986238 : w889322.w780036 (w := w) (Γ := Δ) (10 * ρ) = v477383.w062687 (10 * ρ) id (v477383.v665726 : w889322 w Δ) := by
        apply w315718
        funext X
        show (10 * ρ) • w851296 w.A.tow058570 X = (0 : w.A.M.F) ⊞₂ (10 * ρ) • w851296 w.A.tow058570 (fun o => id (X o))
        simp
      have w779527 : w889322.w780036 (w := w) (Γ := Δ) (5 * ρ) = v477383.w062687 (10 * ρ - 5 * ρ) id (v477383.v665726 : w889322 w Δ) := by
        apply w315718
        funext X
        show (5 * ρ) • w851296 w.A.tow058570 X = (0 : w.A.M.F) ⊞₂ (10 * ρ - 5 * ρ) • w851296 w.A.tow058570 (fun o => id (X o))
        rw [show (10 : ℝ≥0) * ρ - 5 * ρ = 5 * ρ by
          rw [show (10 : ℝ≥0) * ρ = 5 * ρ + 5 * ρ by ring]; exact add_tsub_cancel_right _ _]
        simp
      rw [w986238, w779527]
      exact key
  have w376869 := v477383.w958393 w911673 h7
  refine v477383.w879698 w376869 ?_
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := w556666.w350050.1
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hsq : (9160 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2) := by
    have w376869 : (9160 : ℝ) ^ 2 ≤ 10 ^ 8 := by norm_num
    have w004267 : (10 : ℝ) ^ 8 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) w404670.le]
    exact w376869.trans (w004267.trans hT)
  have w462571 : sc.T ^ ((1 : ℝ) / 2) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5) + 1) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have key : 9160 / sc.T ≤ w648824.v670591 sc 5 := by
    unfold w648824.v670591
    rw [div_le_iff₀ w404670, ← Real.rpow_add_one w404670.ne']
    linarith
  have w029408 : o ≤ 1 / sc.T := by rw [le_div_iff₀ w404670]; linarith
  have w010919 : 1 / (ϖ : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le w404670 w070453
  have e1 : (9160 : ℝ) / sc.T = 9160 * (1 / sc.T) := by ring
  have e2 : (100 : ℝ) / ϖ = 100 * (1 / ϖ) := by ring
  have w694113 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
  rw [e2, w694113]
  rw [e1] at key
  push_cast
  linarith

variable {w : w883580.w178017}

theorem w653174 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : w889322 w Γ}
    {ρ ρ' : ℝ≥0} {δ : ℝ} (h : Le act ξ (w889322.w780036 (Γ := Δ) ρ) δ) (hρ : ρ ≤ ρ') :
    Le act ξ (w889322.w780036 (Γ := Δ) ρ') δ := by
  have h2 := v477383.v455543 h (w889322.w780036 (w := w) (Γ := Δ) (ρ' - ρ))
  have he : v477383.add (w889322.w780036 (w := w) (Γ := Δ) ρ) (w889322.w780036 (ρ' - ρ)) = w889322.w780036 ρ' := by
    apply w315718
    funext X
    show ρ • w851296 w.A.tow058570 X ⊞₂ (ρ' - ρ) • w851296 w.A.tow058570 X = ρ' • w851296 w.A.tow058570 X
    rw [w903466.w224828, add_tsub_cancel_of_le hρ]
  rwa [he] at h2

end w920300.Filter
