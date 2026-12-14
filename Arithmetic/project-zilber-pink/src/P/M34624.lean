module

public import P.M76655
public import P.M31533

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492

variable {A : v746865} (P : Nat.Primes)

theorem w680274 {k : ℕ} (hk : 1 ≤ k) (D : w904492.v999155 A.M k) (w120109 : w904492.v999155 A.M (k + 1)) (w385141 : ZMod P → w904492.v999155 A.M (k + 1))
    (hgi : ∀ w : Fin k, w120109.g w.castSucc = D.g w) (hzi : ∀ w : Fin k, w120109.z w.castSucc = D.z w)
    (w384496 : ∀ w : Fin k, w120109.R w.castSucc = D.R w)
    (w247319 : ∀ v (w : Fin k), (w385141 v).g w.castSucc = D.g w) (w525928 : ∀ v (w : Fin k), (w385141 v).z w.castSucc = D.z w)
    (w666257 : ∀ v (w : Fin k), (w385141 v).R w.castSucc = D.R w)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ) (w663229 : θ ≤ 1)
    (w502249 : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ w284486 F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.w420401 P T₀ ⊞₂ A.w420401 P w284486 = 0)
    (hF : ∀ v, A.w420401 P F₁ ⊞₂ A.w420401 P (F₂ v) = A.w420401 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : w327685 y R) (hx : ∀ v, w327685 (x v) R)
    (w353677 : w120109.g (Fin.last k) = w004295 OnePoint.infty) (w110577 : w120109.z (Fin.last k) = y)
    (w486861 : w120109.R (Fin.last k) = R)
    (hgl : ∀ v, (w385141 v).g (Fin.last k) = w320320 (u v)) (w147078 : ∀ v, (w385141 v).z (Fin.last k) = x v)
    (w428503 : ∀ v, (w385141 v).R (Fin.last k) = R)
    {δ : ℝ} (w590547 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ)
    {w237649 D₁ m₁ m₂ err : ℝ} (w032394 : 0 ≤ err)
    (hz : ∀ w, (k : ℝ) ^ 2 * w225675 (D.z w) ^ 2 ≤ (k : ℝ) ^ 2 * w237649 + err)
    (hh : (k : ℝ) ^ 2 * w237649 - 2 * k * D₁ - err ≤ w225675 (D.v565840.v892529 (0, 1)) ^ 2)
    (hinf : 2 * k * (hi * m₁ + D₁) - err ≤ w225675 (w120109.v565840.v892529 (0, 1)) ^ 2 - w225675 (D.v565840.v892529 (0, 1)) ^ 2)
    (w573381 : ∀ v, 2 * k * lo * m₂ - err ≤ w225675 ((w385141 v).v565840.v892529 (0, 1)) ^ 2 - w225675 (D.v565840.v892529 (0, 1)) ^ 2)
    (hb : -(k * hi * (m₁ + m₂)) - err ≤ hi * ∑ w, w530770 (D.z w) w284486)
    (w286368 : w225675 y ^ 2 ≤ err) (hxn : ∀ v, w225675 (x v) ^ 2 ≤ err) (hδ : δ * w225675 (D.v565840.v892529 (0, 1)) ≤ err)
    (v : ZMod P) :
    v166931 P D.v565840 v q ≤ (1 + 1 / θ) * (5 * (1 + (hi / lo : ℝ)) * err) := by
  have hp : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have w888618 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have w168975 : (0 : ℝ) < hi := lt_of_lt_of_le w888618 (by exact_mod_cast hlh)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have w053627 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  set r := w225675 (D.v565840.v892529 (0, 1)) with w125413
  have w374197 : 0 ≤ w237649 + err / (k : ℝ) ^ 2 := by
    have h0 := hz ⟨0, hk⟩
    have : 0 ≤ (k : ℝ) ^ 2 * w237649 + err := le_trans (by positivity) h0
    have : 0 ≤ ((k : ℝ) ^ 2 * w237649 + err) / (k : ℝ) ^ 2 := div_nonneg this w053627.le
    calc (0 : ℝ) ≤ ((k : ℝ) ^ 2 * w237649 + err) / (k : ℝ) ^ 2 := this
      _ = w237649 + err / (k : ℝ) ^ 2 := by field_simp
  have hζ : ∀ w, w225675 (D.z w) ≤ Real.sqrt (w237649 + err / (k : ℝ) ^ 2) := by
    intro w
    have h1 : w225675 (D.z w) ^ 2 ≤ w237649 + err / (k : ℝ) ^ 2 := by
      have h2 := hz w
      calc w225675 (D.z w) ^ 2 = ((k : ℝ) ^ 2 * w225675 (D.z w) ^ 2) / (k : ℝ) ^ 2 := by field_simp
        _ ≤ ((k : ℝ) ^ 2 * w237649 + err) / (k : ℝ) ^ 2 := by gcongr
        _ = w237649 + err / (k : ℝ) ^ 2 := by field_simp
    have h3 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (w903466.w603083 _)] at h3
  have w375690 := w027771 D hζ hp
  rw [Real.sq_sqrt w374197] at w375690
  have w245804 : D.v565840.v201174 ≤ k * D₁ + err := by
    have : (k : ℝ) ^ 2 * (w237649 + err / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * w237649 + err := by field_simp
    rw [this] at w375690
    nlinarith [hh]
  have hci := w886880 D w120109 hgi hzi w384496 hp
  rw [w353677, w110577, w486861] at hci
  have h₁ : (k : ℝ) * hi * m₁ - 5 * err / 2 ≤ D.v565840.w625229 (w004295 OnePoint.infty) y R - D.v565840.v201174 := by
    nlinarith [hci, hinf, w286368, w245804]
  have h₂ : ∀ w, (k : ℝ) * lo * m₂ - 3 * err / 2 ≤ D.v565840.w625229 (w320320 (u w)) (x w) R := by
    intro w
    have w144612 := w886880 D (w385141 w) (w247319 w) (w525928 w) (w666257 w) hp
    rw [hgl w, w147078 w, w428503 w] at w144612
    nlinarith [w144612, w573381 w, hxn w]
  have hb' : -((k : ℝ) * (m₁ + m₂) + err / hi) ≤ ∑ w, w530770 (D.z w) w284486 := by
    have : -((k : ℝ) * (m₁ + m₂) + err / hi) = (-(k * hi * (m₁ + m₂)) - err) / hi := by
      field_simp
      ring
    rw [this, div_le_iff₀ w168975]
    linarith [hb]
  have key := w282706 P D hlo hlh hθ w663229 w502249 F₂ u hu hT hF hq x hy hx w590547 hxd h₁ h₂ hb' le_rfl v
  have w425588 : 0 ≤ 1 + 1 / θ := by positivity
  have hq' : (0 : ℝ) ≤ (hi / lo : ℝ) := by positivity
  have ho : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) - ((k : ℝ) * hi * m₁ - 5 * err / 2) -
      (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 3 * err / 2) + (1 + (hi / lo : ℝ)) * δ * r ≤
      5 * (1 + (hi / lo : ℝ)) * err := by
    have e1 : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) = k * hi * (m₁ + m₂) + err := by
      field_simp
    have e2 : (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 3 * err / 2) = k * hi * m₂ - (hi / lo : ℝ) * (3 * err / 2) := by
      field_simp
    rw [e1, e2]
    have : (1 + (hi / lo : ℝ)) * δ * r ≤ (1 + (hi / lo : ℝ)) * err := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this, hq', w032394]
  calc v166931 P D.v565840 v q ≤ (1 + 1 / θ) * max _ 0 := key
    _ ≤ (1 + 1 / θ) * (5 * (1 + (hi / lo : ℝ)) * err) := by
      apply mul_le_mul_of_nonneg_left _ w425588
      exact max_le ho (by positivity)

end w883580
