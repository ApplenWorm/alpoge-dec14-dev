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

private theorem w641940 (hM : M.v296260 = 1) {z : M.F} {ρ : ℕ} (h : w904492.w327685 z ρ) : w903466.w225675 z ≤ ρ := by
  obtain ⟨-, low, high⟩ := w438137.2 h
  have sq := w560912.w757145 low high
  rw [show w357961.v296260 (M.Sub Unit) = 1 from hM, mul_one] at sq
  exact (pow_le_pow_iff_left₀ (w603083 z) (Nat.cast_nonneg ρ) two_ne_zero).1 sq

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

theorem w973784 (z : Fin 4 → M.F) (ρ h) : (fun v => (v715385 ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v
  fin_cases v <;> rfl

theorem w390966 (z : Fin 4 → M.F) (ρ h) : (v715385 ha hac z ρ h).w932892 (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (0 : ℚ) < c + a := by positivity
  fin_cases v <;> simp [w904492.v999155.v957874, v715385, this.ne']

theorem w656411 (hM : M.v296260 = 1) {z₀ z₁ w174531 y : M.F} (ρ) (h : ∀ v, w904492.w327685 (![z₀, z₁, w174531, y] v) (ρ v)) :
    w903466.w225675 ((v715385 ha hac _ ρ h).v892529 (1, -1)) ≤
      w903466.w225675 (v754111 hM (w447294 ℚ) ![z₀, z₁, w174531] (0, 1)) + w903466.w225675 y := by
  have p0 : ((1, -1) : ℚ × ℚ) ≠ 0 := by simp
  have w724603 : ∀ v : Fin 3, w904492.w327685 (![z₀, z₁, w174531] v) (ρ v.castSucc) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2]
  have w472858 : ∀ v, w904492.w327685 (![z₀, z₁, w174531, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, w904492.w327685.v665726.mono (Nat.zero_le _)]
  obtain ⟨D, hg, hz, -⟩ := w662444 (w692289 (K := ℚ)) w724603
  have drop : (v715385 ha hac _ ρ w472858).v565840.v892529 (1, -1) = D.v565840.v892529 (1, -1) := by
    have e := w904492.w519466 D (v715385 ha hac _ ρ w472858) Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa using e
    · refine ⟨![1, -1, 1] v, funext fun j => ?_⟩
      rw [hg]
      fin_cases v <;> fin_cases j <;> simp [v715385, w447294, w904492.w004295]
    · rw [hz]
      fin_cases v <;> simp [v715385]
    · fin_cases w
      exacts [absurd ⟨0, rfl⟩ hw, absurd ⟨1, rfl⟩ hw, absurd ⟨2, rfl⟩ hw, rfl]
  have three : w903466.w225675 (D.v565840.v892529 (1, -1)) = w903466.w225675 (v754111 hM (w447294 ℚ) ![z₀, z₁, w174531] (0, 1)) := by
    have e : v754111 hM (w447294 ℚ) D.z (1, -1) = D.v565840.v892529 (1, -1) := w372711 hM D _ (fun v => ⟨1, by rw [hg, one_smul]⟩) p0
    rw [← e, hz]
    exact w344588 hM w692289 (fun v => ⟨_, w724603 v⟩) p0 (by simp)
  have w994276 := w904492.w477901 (v715385 ha hac _ ρ h) (v715385 ha hac _ ρ w472858) rfl (1, -1) p0
  rw [drop, w904492.v999155.w775319 _ (w390966 ha hac _ ρ h)] at w994276
  have sum : ∑ v, dist (![z₀, z₁, w174531, y] v) (![z₀, z₁, w174531, 0] v) = w903466.w225675 y := by
    simp [Fin.sum_univ_four, w903466.w225675]
  rw [← three, add_comm, ← sum]
  exact (dist_triangle _ _ _).trans (add_le_add_left w994276 _)

theorem w195135 (z : Fin 4 → M.F) (ρ h) :
    w904492.w327685 ((v715385 ha hac z ρ h).v892529 (1, -1)) (∑ v, ρ v) :=
  w904492.v999155.w775319 _ (w390966 ha hac z ρ h) ▸ (v715385 ha hac z ρ h).w093978 (by simp)

theorem w913724 {A : v746865} {d : v622112 A} {C : ℝ} (w108786 : d.w246758 C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ w174531 y : A.M.F} {ρ₀ ρ₁ : ℕ} (w150613 : 1 ≤ ρ₀) (w784983 : 1 ≤ ρ₁)
    (fin : ∀ v, A.w152852 (![z₀, z₁, w174531, y] v)) (int : ∀ v, w904492.w327685 (![z₀, z₁, w174531, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : v746865.v001272 A) : ∃ h' : A.M.F, A.w152852 h' ∧ w904492.w327685 h' (3 * ρ₀ + ρ₁) ∧
      w903466.w225675 h'.w219048 ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.w664959 ν y + A.w464261 a y z₀ + A.w464261 b y z₁ + A.w464261 c y w174531 + d.w731718 y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (w903466.w225675 y.w219048 * (w903466.w225675 (v754111 A.mass (w447294 ℚ) ![z₀, z₁, w174531] (0, 1)) + w903466.w225675 y) +
          9 * ρ₁ ^ 2) + (d.w664959 ν z₀ + d.w664959 ν z₁ + d.w664959 ν w174531) - d.w664959 ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hc, w073250⟩ := h
  have hac : a < c := by omega
  have range : ∑ v, ![ρ₀, ρ₀, ρ₀, ρ₁] v = 3 * ρ₀ + ρ₁ := by simp [Fin.sum_univ_four]; ring
  have w501155 := range ▸ w195135 ha hac _ _ int
  have w219048 := w560912.w257955 (L := A.M.Sub Unit) A.mass ((v715385 ha hac _ _ int).v892529 (1, -1))
  refine ⟨_, v746865.w893040 _ fin _, w501155, w219048.trans (w641940 A.mass w501155), fun hν => ?_⟩
  have ub := w108786 a b c (v715385 ha hac _ _ int) ρ₀ ρ₁ ν ha hab hc w073250 w150613 w784983 fin rfl (w973784 ha hac _ _ int) hν
  rw [show (v715385 ha hac _ _ int).w492462 = 3 * ρ₀ + ρ₁ from range] at ub
  have norm := mul_le_mul_of_nonneg_left (w219048.trans (w656411 ha hac A.mass _ int))
    (mul_nonneg (Real.log_natCast_nonneg c) (w603083 y.w219048))
  refine ub.trans ?_
  change _ * w903466.w225675 y.w219048 * _ + _ + (d.w664959 ν z₀ + d.w664959 ν z₁ + d.w664959 ν w174531) - _ + _ ≤ _
  linarith

end w357961.w075803
