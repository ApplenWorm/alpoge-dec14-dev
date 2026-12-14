module
public import P.M34624

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w920300.v307400
open w883580 w357961 w903466 w904492

variable {A : v746865} (P : Nat.Primes)

theorem w826600 {k : ℕ} (D : w904492.v999155 A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (w502249 : (hi / lo : ℝ) ≤ 19 / 10) {T₀ w284486 F₁ : A.M.F} (F₂ : Fin 2 → A.M.F)
    (hT : A.w420401 P T₀ ⊞₂ A.w420401 P w284486 = 0)
    (hF : ∀ v, A.w420401 P F₁ ⊞₂ A.w420401 P (F₂ v) = A.w420401 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : Fin 2 → A.M.F) (hy : w327685 y R) (hx : ∀ v, w327685 (x v) R) {δ : ℝ} (w590547 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.v565840.w625229 (w004295 OnePoint.infty) y R - D.v565840.v201174)
    (h₂ : ∀ v : Fin 2, α₂ ≤ D.v565840.w625229 (w320320 ((v : ℕ) : ℤ)) (x v) R) (hb : -b ≤ ∑ w, w530770 (D.z w) w284486)
    (hr : w225675 (D.v565840.v892529 (0, 1)) ≤ r) :
    ∑ v : ZMod P, v166931 P D.v565840 v q ≤
      20 * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with w615772
  have w888618 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have w336326 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) w888618.le
  have w199864 : κ * lo = hi := by rw [w615772]; field_simp
  have hr0 : 0 ≤ r := le_trans (w903466.w603083 _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : Fin 2, ∑ w, v166931 P D.v565840 w q ≤ κ * v166931 P D.v565840 ((((v' : ℕ) : ℤ)) : ZMod P) q + o' := by
    intro v'
    set p : w637941 P × w637941 P := (w392221 P ((((v' : ℕ) : ℤ)) : ZMod P), 1) with w008784
    have hp : p ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    set H := w520393 P D.v565840 p with hH
    have hp' : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have w691000 : w225675 H ≤ r := by
      have w451795 := w426737 P D.v565840 hp hp'
      have h1 : w225675 H ^ 2 = w225675 (D.v565840.v892529 (0, 1)) ^ 2 := by
        rw [w560912.w748461, w560912.w748461, hH, w451795]
      have ha := w903466.w603083 H
      have hb' := w903466.w603083 (D.v565840.v892529 (0, 1))
      nlinarith
    have hI := w061832 P D.v565840 hy q hp
    have w743437 := w396432 P D.v565840 ((v' : ℕ) : ℤ) (hx v') hq
    have hpos := w330547 P D hp w284486
    have w223934 := w903466.w828581 H (A.w420401 P T₀) (A.w420401 P w284486)
    rw [hT, w903466.w087532] at w223934
    have w547775 := w903466.w828581 H (A.w420401 P F₁) (A.w420401 P (F₂ v'))
    rw [hF v'] at w547775
    have hy1 : |w530770 H (A.w420401 P y) - w530770 H (A.w420401 P (hi • F₁))| ≤ w225675 H * dist (A.w420401 P y) (A.w420401 P (hi • F₁)) :=
      w903466.w366186 _ _ _
    have hx1 : |w530770 H (A.w420401 P (x v')) - w530770 H (A.w420401 P (lo • F₂ v'))| ≤
        w225675 H * dist (A.w420401 P (x v')) (A.w420401 P (lo • F₂ v')) := w903466.w366186 _ _ _
    have hdy : dist (A.w420401 P y) (A.w420401 P (hi • F₁)) ≤ δ := le_trans (w357961.w080701.w586893 P _ _) w590547
    have hdx : dist (A.w420401 P (x v')) (A.w420401 P (lo • F₂ v')) ≤ δ :=
      le_trans (w357961.w080701.w586893 P _ _) (hxd v')
    rw [v746865.w817772, w903466.w659468] at hy1
    rw [v746865.w817772] at hdy
    rw [v746865.w817772, w903466.w659468] at hx1
    rw [v746865.w817772] at hdx
    have hny : w225675 H * dist (A.w420401 P y) (hi • A.w420401 P F₁) ≤ r * δ :=
      mul_le_mul w691000 hdy dist_nonneg hr0
    have hnx : w225675 H * dist (A.w420401 P (x v')) (lo • A.w420401 P (F₂ v')) ≤ r * δ :=
      mul_le_mul w691000 hdx dist_nonneg hr0
    have hy2 := (abs_le.1 hy1).2
    have hx2 := (abs_le.1 hx1).2
    have hc : (lo : ℝ) * w530770 H (A.w420401 P (F₂ v')) ≥ α₂ - v166931 P D.v565840 ((((v' : ℕ) : ℤ)) : ZMod P) q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * w530770 H (A.w420401 P (F₂ v')) ≥
        κ * (α₂ - v166931 P D.v565840 ((((v' : ℕ) : ℤ)) : ZMod P) q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc w336326
      rw [← w199864]; nlinarith [this]
    have hbt : w530770 H (A.w420401 P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * w530770 H (A.w420401 P F₁) ≤ (hi : ℝ) * (b - w530770 H (A.w420401 P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, w743437, hy2, hny, hc', ha]
  have w450000 : ∑ w, v166931 P D.v565840 w q ≤ κ * v166931 P D.v565840 0 q + o' := by simpa using key 0
  have w456038 : ∑ w, v166931 P D.v565840 w q ≤ κ * v166931 P D.v565840 1 q + o' := by simpa using key 1
  have w254759 : (0 : ZMod P) ≠ 1 := by
    haveI : Fact (1 < (P : ℕ)) := ⟨P.2.one_lt⟩
    exact zero_ne_one
  have w182475 : v166931 P D.v565840 0 q + v166931 P D.v565840 1 q ≤ ∑ w, v166931 P D.v565840 w q := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({0, 1} : Finset (ZMod P)))
      (fun w _ _ => w914768 P D.v565840 w q)
    rwa [Finset.sum_pair w254759] at this
  have hm0 := w914768 P D.v565840 0 q
  have hm1 := w914768 P D.v565840 1 q
  have hmax : o' ≤ max o' 0 := le_max_left _ _
  rcases le_total (v166931 P D.v565840 0 q) (v166931 P D.v565840 1 q) with h | h
  · have := mul_le_mul_of_nonneg_right w502249 hm0
    linarith
  · have := mul_le_mul_of_nonneg_right w502249 hm1
    linarith

theorem w176474 {k : ℕ} (hk : 1 ≤ k) (D : w904492.v999155 A.M k) (w120109 : w904492.v999155 A.M (k + 1))
    (w385141 : Fin 2 → w904492.v999155 A.M (k + 1))
    (hgi : ∀ w : Fin k, w120109.g w.castSucc = D.g w) (hzi : ∀ w : Fin k, w120109.z w.castSucc = D.z w)
    (w384496 : ∀ w : Fin k, w120109.R w.castSucc = D.R w)
    (w247319 : ∀ v (w : Fin k), (w385141 v).g w.castSucc = D.g w) (w525928 : ∀ v (w : Fin k), (w385141 v).z w.castSucc = D.z w)
    (w666257 : ∀ v (w : Fin k), (w385141 v).R w.castSucc = D.R w)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) (w502249 : (hi / lo : ℝ) ≤ 19 / 10)
    {T₀ w284486 F₁ : A.M.F} (F₂ : Fin 2 → A.M.F) (hT : A.w420401 P T₀ ⊞₂ A.w420401 P w284486 = 0)
    (hF : ∀ v, A.w420401 P F₁ ⊞₂ A.w420401 P (F₂ v) = A.w420401 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : Fin 2 → A.M.F) (hy : w327685 y R) (hx : ∀ v, w327685 (x v) R)
    (w353677 : w120109.g (Fin.last k) = w004295 OnePoint.infty) (w110577 : w120109.z (Fin.last k) = y)
    (w486861 : w120109.R (Fin.last k) = R)
    (hgl : ∀ v : Fin 2, (w385141 v).g (Fin.last k) = w320320 ((v : ℕ) : ℤ)) (w147078 : ∀ v, (w385141 v).z (Fin.last k) = x v)
    (w428503 : ∀ v, (w385141 v).R (Fin.last k) = R)
    {δ : ℝ} (w590547 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ)
    {w237649 D₁ m₁ m₂ err : ℝ} (w032394 : 0 ≤ err)
    (hz : ∀ w, (k : ℝ) ^ 2 * w225675 (D.z w) ^ 2 ≤ (k : ℝ) ^ 2 * w237649 + err)
    (hh : w225675 (D.v565840.v892529 (0, 1)) ^ 2 ≤ (k : ℝ) ^ 2 * w237649 - 2 * k * D₁ + err)
    (hinf : (k : ℝ) ^ 2 * w237649 + 2 * k * hi * m₁ - err ≤ w225675 (w120109.v565840.v892529 (0, 1)) ^ 2)
    (w573381 : ∀ v, (k : ℝ) ^ 2 * w237649 - 2 * k * D₁ + 2 * k * lo * m₂ - err ≤ w225675 ((w385141 v).v565840.v892529 (0, 1)) ^ 2)
    (hb : -(k * hi * (m₁ + m₂)) - err ≤ hi * ∑ w, w530770 (D.z w) w284486)
    (w286368 : w225675 y ^ 2 ≤ err) (hxn : ∀ v, w225675 (x v) ^ 2 ≤ err) (hδ : δ * w225675 (D.v565840.v892529 (0, 1)) ≤ err) :
    ∑ v : ZMod P, v166931 P D.v565840 v q ≤ 300 * err := by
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
  have w245804 : D.v565840.v201174 ≤ ((k : ℝ) ^ 2 * w237649 + err - r ^ 2) / 2 := by
    have : (k : ℝ) ^ 2 * (w237649 + err / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * w237649 + err := by field_simp
    rw [this] at w375690
    exact w375690
  have hci := w886880 D w120109 hgi hzi w384496 hp
  rw [w353677, w110577, w486861] at hci
  have h₁ : (k : ℝ) * hi * m₁ - 2 * err ≤ D.v565840.w625229 (w004295 OnePoint.infty) y R - D.v565840.v201174 := by
    nlinarith [hci, hinf, w286368, w245804]
  have h₂ : ∀ w : Fin 2, (k : ℝ) * lo * m₂ - 2 * err ≤ D.v565840.w625229 (w320320 ((w : ℕ) : ℤ)) (x w) R := by
    intro w
    have w144612 := w886880 D (w385141 w) (w247319 w) (w525928 w) (w666257 w) hp
    rw [hgl w, w147078 w, w428503 w] at w144612
    nlinarith [w144612, w573381 w, hxn w, hh]
  have hb' : -((k : ℝ) * (m₁ + m₂) + err / hi) ≤ ∑ w, w530770 (D.z w) w284486 := by
    have : -((k : ℝ) * (m₁ + m₂) + err / hi) = (-(k * hi * (m₁ + m₂)) - err) / hi := by
      field_simp
      ring
    rw [this, div_le_iff₀ w168975]
    linarith [hb]
  have key := w826600 P D hlo hlh w502249 F₂ hT hF hq x hy hx w590547 hxd h₁ h₂ hb' le_rfl
  have hq' : (0 : ℝ) ≤ (hi / lo : ℝ) := by positivity
  have ho : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) - ((k : ℝ) * hi * m₁ - 2 * err) -
      (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 2 * err) + (1 + (hi / lo : ℝ)) * δ * r ≤ 15 * err := by
    have e1 : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) = k * hi * (m₁ + m₂) + err := by
      field_simp
    have e2 : (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 2 * err) = k * hi * m₂ - (hi / lo : ℝ) * (2 * err) := by
      field_simp
    rw [e1, e2]
    have : (1 + (hi / lo : ℝ)) * δ * r ≤ (1 + (hi / lo : ℝ)) * err := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this, hq', w032394, mul_le_mul_of_nonneg_right w502249 w032394]
  calc ∑ v : ZMod P, v166931 P D.v565840 v q ≤ 20 * max _ 0 := key
    _ ≤ 20 * (15 * err) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact max_le ho (by positivity)
    _ = 300 * err := by ring

end w920300.v307400
