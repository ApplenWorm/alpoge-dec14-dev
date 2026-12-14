module
public import P.M84051
public import P.M77016
import P.M26028
import P.M07097
import P.M19127
import P.M88122

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
open w903466

variable {M : w322504.{0} ℚ} {a c : ℕ}

def v715385 (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, w904492.w327685 (z v) (ρ v)) :
    w904492.v999155 M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  w560302 v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h

variable (ha : 0 < a) (hac : a < c)

private theorem w641940 (hM : M.v296260 = 1) {z : M.F} {ρ : ℕ} (h : w904492.w327685 z ρ) : w903466.w225675 z ≤ ρ :=
  have m := w438137.2 h
  (sq_le_sq₀ (w603083 z) ρ.cast_nonneg).1 <|
    (w560912.w757145 m.2.1 m.2.2).trans (mul_le_of_le_one_right (sq_nonneg _) hM.le)

theorem w973784 (z : Fin 4 → M.F) (ρ h) : (fun v => (v715385 ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v i
  fin_cases v <;> fin_cases i <;> rfl

theorem w390966 (z : Fin 4 → M.F) (ρ h) : (v715385 ha hac z ρ h).w932892 (1, -1) := by
  have hc : (0 : ℚ) < c + a := by positivity
  refine ⟨by simp, fun v => ?_⟩
  fin_cases v <;> (simp [w904492.v999155.v957874, v715385]; try linarith)

theorem w656411 (hM : M.v296260 = 1) {z₀ z₁ w174531 y : M.F} (ρ) (h : ∀ v, w904492.w327685 (![z₀, z₁, w174531, y] v) (ρ v)) :
    w903466.w225675 ((v715385 ha hac _ ρ h).v892529 (1, -1)) ≤
      w903466.w225675 (v754111 hM (w447294 ℚ) ![z₀, z₁, w174531] (0, 1)) + w903466.w225675 y := by
  have h0 : ∀ v, w904492.w327685 (![z₀, z₁, w174531, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, w904492.w327685.v665726.mono (Nat.zero_le _)]
  set E := v715385 ha hac _ ρ h
  set E₀ := v715385 ha hac _ ρ h0
  have hp : ((1 : ℚ), (-1 : ℚ)) ≠ 0 := by simp
  have w994276 : dist (E.v565840.v892529 (1, -1)) (E₀.v565840.v892529 (1, -1)) ≤ w903466.w225675 y := by
    refine (w904492.w477901 E E₀ rfl (1, -1) hp).trans_eq ?_
    simp [Fin.sum_univ_four, E, E₀, v715385, w903466.w225675]
  obtain ⟨D, hg, hz, -⟩ := w662444 (w692289 (K := ℚ)) (z := ![z₀, z₁, w174531])
    (ρ := fun v => ρ (Fin.castSucc v)) fun v => by
      fin_cases v
      exacts [h 0, h 1, h 2]
  have drop : E₀.v565840.v892529 (1, -1) = D.v565840.v892529 (1, -1) := by
    have := w904492.w519466 D E₀ Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa [w560912.w352774] using this
    · rw [hg]
      fin_cases v
      exacts [⟨1, by ext i; fin_cases i <;> simp [E₀, v715385, w904492.w004295, w447294]⟩,
        ⟨-1, by ext i; fin_cases i <;> simp [E₀, v715385, w904492.w004295, w447294]⟩,
        ⟨1, by ext i; fin_cases i <;> simp [E₀, v715385, w904492.w004295, w447294]⟩]
    · rw [hz]
      fin_cases v <;> simp [E₀, v715385, w560912.w352774]
    · fin_cases w
      exacts [(hw ⟨0, rfl⟩).elim, (hw ⟨1, rfl⟩).elim, (hw ⟨2, rfl⟩).elim, rfl]
  have w699208 : ∀ v, ∃ r, w904492.w327685 (![z₀, z₁, w174531] v) r := fun v => ⟨_, hz ▸ D.int v⟩
  have w511571 : ∀ {s : ℚ × ℚ}, s ≠ 0 → v754111 hM (w447294 ℚ) ![z₀, z₁, w174531] s = D.v565840.v892529 s := fun hs => by
    rw [← hz]
    exact w372711 hM D (w447294 ℚ) (fun v => ⟨1, by rw [hg, one_smul]⟩) hs
  have w118672 := w344588 hM w692289 w699208 hp (s' := (0, 1)) (by simp)
  rw [w511571 hp] at w118672
  rw [← w904492.v999155.w775319 _ (w390966 ha hac _ ρ h), ← w118672, ← drop]
  linarith [dist_triangle (E.v565840.v892529 (1, -1)) (E₀.v565840.v892529 (1, -1)) 0,
    show w903466.w225675 (E.v565840.v892529 (1, -1)) = dist (E.v565840.v892529 (1, -1)) 0 from rfl,
    show w903466.w225675 (E₀.v565840.v892529 (1, -1)) = dist (E₀.v565840.v892529 (1, -1)) 0 from rfl]

theorem w195135 (z : Fin 4 → M.F) (ρ h) :
    w904492.w327685 ((v715385 ha hac z ρ h).v892529 (1, -1)) (∑ v, ρ v) := by
  rw [← w904492.v999155.w775319 _ (w390966 ha hac z ρ h)]
  exact w904492.v999155.w093978 _ (by simp)

theorem w913724 {A : v746865} {d : v622112 A} {C : ℝ} (w108786 : d.w246758 C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ w174531 y : A.M.F} {ρ₀ ρ₁ : ℕ} (w150613 : 1 ≤ ρ₀) (w784983 : 1 ≤ ρ₁)
    (fin : ∀ v, A.w152852 (![z₀, z₁, w174531, y] v)) (int : ∀ v, w904492.w327685 (![z₀, z₁, w174531, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : v746865.v001272 A) : ∃ h' : A.M.F, A.w152852 h' ∧ w904492.w327685 h' (3 * ρ₀ + ρ₁) ∧
      w903466.w225675 h'.w219048 ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.w664959 ν y + A.w464261 a y z₀ + A.w464261 b y z₁ + A.w464261 c y w174531 + d.w731718 y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (w903466.w225675 y.w219048 * (w903466.w225675 (v754111 A.mass (w447294 ℚ) ![z₀, z₁, w174531] (0, 1)) + w903466.w225675 y) +
          9 * ρ₁ ^ 2) + (d.w664959 ν z₀ + d.w664959 ν z₁ + d.w664959 ν w174531) - d.w664959 ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hsum, hcop⟩ := h
  have hac : a < c := by omega
  set E := v715385 ha hac _ _ int
  set h' := E.v892529 (1, -1)
  have w181890 : E.w492462 = 3 * ρ₀ + ρ₁ := by
    simp [w904492.v999155.w492462, E, v715385, Fin.sum_univ_four]
    ring
  have w501155 : w904492.w327685 h' (3 * ρ₀ + ρ₁) := by
    have := w195135 ha hac _ _ int
    simp only [Fin.sum_univ_four] at this
    convert this using 1
    simp
    ring
  have w023825 : w903466.w225675 h' ≤ w903466.w225675 (v754111 A.mass (w447294 ℚ) ![z₀, z₁, w174531] (0, 1)) + w903466.w225675 y :=
    w656411 ha hac A.mass _ int
  have w119545 : w903466.w225675 h'.w219048 ≤ w903466.w225675 h' := w560912.w257955 (L := A.M.Sub Unit) A.mass _
  refine ⟨h', v746865.w893040 E fin _, w501155, w119545.trans (w641940 A.mass w501155), fun hν => ?_⟩
  have key : -d.w664959 ν y + A.w464261 a y z₀ + A.w464261 b y z₁ + A.w464261 c y w174531 + d.w731718 y z₀ ρ₁ ρ₀ (c / a) ≤
      Real.log c * w903466.w225675 y.w219048 * w903466.w225675 h'.w219048 + 9 * ρ₁ ^ 2 * Real.log c +
        (d.w664959 ν z₀ + d.w664959 ν z₁ + d.w664959 ν w174531) - d.w664959 ν h' + C * E.w492462 ^ 3 * Real.log (2 * E.w492462) :=
    w108786 a b c E ρ₀ ρ₁ ν ha hab hsum hcop w150613 w784983 fin rfl (w973784 ha hac _ _ _) hν
  rw [w181890] at key
  have w609506 : Real.log c * w903466.w225675 y.w219048 * w903466.w225675 h'.w219048 ≤
      Real.log c *
        (w903466.w225675 y.w219048 * (w903466.w225675 (v754111 A.mass (w447294 ℚ) ![z₀, z₁, w174531] (0, 1)) + w903466.w225675 y)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w119545.trans w023825) (w603083 _))
      (Real.log_natCast_nonneg c)
  linarith

end w357961.w075803
