import P.M97119
import P.M68802
import P.M71186

noncomputable section
namespace w439130.V.w121505
open NumberField Module TopologicalSpace w439130.V.w618655 w439130.V.w052580 w439130.v875870 w439130.v875870.w507369 w667230
open w351061 (w719260)

private theorem w228978 {X T Y d : ℕ} {L : ℝ} (hd : 1 ≤ d) (hL : 0 ≤ L) (h : X + T ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + ((d * T : ℕ) : ℝ) ≤ (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : (d : ℝ) * (1 + Real.log d) ^ X + L ≤ d * (1 + Real.log d) ^ Y + L := by
    have := pow_le_pow_right₀ hc (show X ≤ Y by omega)
    gcongr
  have h2 : (d : ℝ) ≤ d * (1 + Real.log d) ^ Y + L :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_right (Nat.cast_nonneg d) (one_le_pow₀ hc)) hL
  have h3 : (X : ℝ) + T ≤ Y := by exact_mod_cast h
  generalize (d : ℝ) * (1 + Real.log d) ^ Y + L = M at h1 h2
  have hM : 0 ≤ M := (Nat.cast_nonneg d).trans h2
  rw [Nat.cast_mul, mul_comm (d : ℝ) T]
  calc _ ≤ X * M + T * M := by gcongr
    _ = (X + T) * M := by ring
    _ ≤ _ := by gcongr

private theorem w564298 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))

theorem w656288 {X Z T : ℕ → ℕ → ℕ} (h : w662566 (fun g j _ => X g j + Z g j) fun g j d L =>
    X g j * (d * (1 + Real.log d) ^ X g j + L) + d + (d * T g j : ℕ)) :
    w662566 (fun g j _ => X g j + (Z g j + T g j + 1)) fun g j d L =>
      (X g j + (Z g j + T g j + 1) : ℕ) * (d * (1 + Real.log d) ^ (X g j + (Z g j + T g j + 1)) + L) := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  refine (h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp ?_ fun hb c T' D hh hc hD =>
    (hb c T' D hh hc hD).trans (add_le_add le_rfl ?_)
  · rintro ⟨H, hH, ⟨hd, hc⟩, hz⟩
    have : X g j + Z g j ≤ X g j + (Z g j + T g j + 1) := by omega
    exact ⟨H, hH, ⟨hd.trans this, hc.trans (Nat.pow_le_pow_right two_pos this)⟩, hz⟩
  · refine le_trans (le_of_eq ?_) (w228978 (X := X g j) (T := T g j + 1) Module.finrank_pos (w564298 F) (by omega))
    push_cast
    ring

theorem w981014 (hL : w110534) (w552858 : w572412) (w886819 : w725322) (w241891 : w945519)
    (w990074 : w893318) (w819823 : w179014) (w133031 : w558349) (w577424 : w128115)
    (w472908 : w064737) {G₀ c : ℕ → ℕ} (w381350 : w096485 G₀)
    (h : w253412 (fun g _ => c g) fun g d L => c g * (d * (1 + Real.log d) ^ c g + L)) : w389178 := by
  intro k _ _ V K A p D hK hA hD ε hε
  obtain ⟨g, hg⟩ := w066109.v983619 hL w552858 w886819 w241891 w990074 w819823 w133031 w577424 w472908 w381350 h k V K A p D hK hA
    hD ε hε
  obtain ⟨Z, w512847, w051239⟩ := hg {c g}
  refine ⟨c g, Z, w512847, fun w988597 w053395 w627752 w194647 w403622 w970660 => ?_⟩
  obtain ⟨C, hC⟩ := w051239 w988597 w053395 w627752 w194647 w403622 w970660
  refine ⟨c g * finrank ℚ k + max C 0, fun F _ _ _ P hP T j => (hC F P hP (Finset.mem_singleton_self _) T j).trans ?_⟩
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have h₁ : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have h₂ : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hu : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ c g := one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have w262360 := div_nonneg (w564298 F) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
  generalize (1 + Real.log (finrank ℚ F)) ^ c g = u at hu ⊢
  have he : (c g : ℝ) * (finrank ℚ F * u + Real.log |(discr F : ℝ)|) / finrank k F =
      c g * finrank ℚ k * (u + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    rw [hd]
    field_simp
  have w906346 := (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (le_add_of_le_of_nonneg hu w262360))
  rw [he, add_mul]
  linarith

private theorem w654958 {α : Type*} {l n : α → ℝ} (hl : l.support.Finite)
    (hn : ∀ w, 0 ≤ n w) (p q : α → Prop) (hpq : ∀ w, q w ↔ ¬ p w) :
    ∃ T₁ T : Finset α, (∀ w ∈ T₁, p w) ∧
      ∑ᶠ w, l w - ∑ᶠ (w : α) (_ : q w), min (l w) (n w) ≤
        ∑ w ∈ T, (l w - n w) + ∑ w ∈ T₁, n w := by
  classical
  set s := hl.toFinset with hs
  refine ⟨s.filter p, s.filter (fun w => p w ∨ n w < l w),
    fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  have h₁ : ∑ᶠ w, l w = ∑ w ∈ s, l w :=
    finsum_eq_sum_of_support_subset l hl.coe_toFinset.superset
  have h₂ : ∑ᶠ (w : α) (_ : q w), min (l w) (n w) =
      ∑ w ∈ s, if q w then min (l w) (n w) else 0 := by
    rw [← finsum_eq_sum_of_support_subset]
    · exact finsum_congr fun w => finsum_eq_if
    · intro w hw
      rw [hs, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      apply hw
      simp [h0, min_eq_left (hn w)]
  rw [h₁, h₂, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hp : p w
  · have hq : ¬ q w := fun h => (hpq w).1 h hp
    simp only [hp, hq, true_or, ite_true, ite_false]
    linarith
  · have hq : q w := (hpq w).2 hp
    by_cases hlt : n w < l w
    · simp only [hp, hq, hlt, or_true, ite_true, ite_false, min_eq_right hlt.le]
      linarith
    · simp only [hp, hq, hlt, or_false, ite_true, ite_false, min_eq_left (not_lt.1 hlt)]
      linarith

private theorem w266498 {d B : ℕ} {C C' ℓ : ℝ} (hd : 0 < d) (hℓ : 0 ≤ ℓ) :
    C * ((1 + Real.log d) ^ B + ℓ) + max C' 0 ≤ (max C 0 + max C' 0) * 2 ^ B * Real.log (2 * d) ^ B * (1 + ℓ) := by
  have h0 := Real.log_natCast_nonneg d
  have h1 : 1 + Real.log d ≤ 2 * Real.log (2 * d) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith [Real.log_two_gt_d9]
  have h2 := pow_le_pow_left₀ (by linarith) h1 B
  have h3 : 1 ≤ (1 + Real.log d) ^ B := one_le_pow₀ (by linarith)
  rw [mul_assoc _ ((2 : ℝ) ^ B), ← mul_pow, mul_assoc]
  generalize (2 * Real.log (2 * d)) ^ B = u at h2
  generalize (1 + Real.log d) ^ B = t at h2 h3
  have h4 : t + ℓ ≤ u * (1 + ℓ) := by nlinarith
  have h5 : C * (t + ℓ) ≤ max C 0 * (u * (1 + ℓ)) := mul_le_mul (le_max_left _ _) h4 (by linarith) (le_max_right _ _)
  have w911673 : max C' 0 ≤ max C' 0 * (u * (1 + ℓ)) := le_mul_of_one_le_right (le_max_right _ _) (by linarith)
  rw [add_mul]
  linarith

theorem w011215 (hW : w629347) (hU : w064737) (hS : w666764) (h : w389178) :
    w794759 := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨B, Z₀, w901225, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) ε hε
  obtain ⟨Z, w512847, w521983, w733793⟩ := w063221 hU D Z₀ w901225
  refine ⟨B, Z, w512847, fun S w988597 w627752 w053395 w194647 w970660 w403622 => ?_⟩
  obtain ⟨C₀, hC₀⟩ := H w988597 w053395 (fun _ => w627752) w194647 w403622 (fun _ => w970660)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨(max C₀ 0 + max C 0) * 2 ^ B, fun F _ _ _ P hP => ?_⟩
  have hfin := hW k V D w627752 w970660 F P fun hx => hP (w733793 hx)
  obtain ⟨T₁, T, hT₁, hle⟩ :=
    w654958 (n := fun w : w877358 F => w.w370835) hfin w735406
      (fun w => ∃ v ∈ S, w.v367619 v) (fun w => ∀ v ∈ S, ¬ w.v367619 v) fun w => by simp
  have hT := hC₀ F P (fun hx => hP (w521983 hx)) T fun _ => 0
  simp only [Finset.sum_coe_sort T (fun w => w627752 F P w - w.w370835)] at hT
  have hd : (0 : ℝ) ≤ finrank k F := Nat.cast_nonneg _
  have hsub := div_le_div_of_nonneg_right hle hd
  rw [sub_div, add_div] at hsub
  have w922764 : (∑ w ∈ T₁, w.w370835) / finrank k F ≤ max C 0 :=
    div_le_of_le_mul₀ hd (le_max_right _ _) ((hC F T₁ hT₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd))
  have w032394 := w266498 (B := B) (C := C₀) (C' := C) (Module.finrank_pos (R := ℚ) (M := F))
    (div_nonneg (w564298 F) (Nat.cast_nonneg (finrank ℚ F)))
  change w988597.v319926 P + (∑ᶠ w, w627752 F P w) / finrank k F ≤
    (∑ᶠ (w : w877358 F) (_ : ∀ v ∈ S, ¬ w.v367619 v), min (w627752 F P w) w.w370835) / finrank k F + ε * w053395.v319926 P + _
  linarith

end w439130.V.w121505
