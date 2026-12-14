import P.M60366
import P.M78892

noncomputable section

namespace w439130.w893729.w133511

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain w285463

theorem w639407 {F : Type} [Field F] {C : w285463 F} {O : ValuationSubring F} {ν : ℕ}
    (h : w459834 C O ν) : w111095 C O ν := by
  obtain ⟨𝒳, _, t, i, h⟩ := h
  refine ⟨ν, 𝒳, ‹_›, t, i, fun _ => 1, h, fun _ => one_pos, fun y => ?_, fun k _ o T hT => ?_⟩
  · obtain ⟨U, θ, h1, h2⟩ := h.2.2.2.1 y
    exact ⟨U, θ, h1, h2, fun _ _ => Or.inl rfl⟩
  · have := (Set.encard_le_encard (s := (T : Set _)) fun p hp => hT p hp).trans (h.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    simpa using this

theorem w318052 {F : Type} [Field F] {C : w285463 F} {O : ValuationSubring F} {s : ℝ}
    (h : w111095 C O s) : 0 ≤ s := by
  obtain ⟨_, 𝒳, _, t, i, m, -, -, -, h⟩ := h
  simpa using h F (Spec.map (CommRingCat.ofHom O.subtype)) ∅ (by simp)

theorem w152516 {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ w159855 g s ∧ w159855 g s ≤ 3 * s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold w159855
  split_ifs with h
  · exact ⟨by linarith, le_rfl⟩
  · have h0 : 0 < 12 * s := by linarith
    rw [sub_nonneg, div_le_iff₀ h0, sub_le_comm, le_div_iff₀ h0]
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (2 * g - 2 - 6 * s)]⟩

theorem w845604 : w927942 := fun F _ _ C l hg => by
  have : (2 : ℝ) ≤ C.w236986 := by exact_mod_cast hg
  have b : ∀ x ∈ insert (2 * C.w236986 - 2 : ℝ)
      (w159855 C.w236986 '' {s | w111095 C (l.valuation F).valuationSubring s}), 0 ≤ x := by
    rintro _ (rfl | ⟨s, hs, rfl⟩)
    exacts [by linarith, (w152516 hg (w318052 hs)).1]
  have h1 : w514118 C l ≤ (2 * C.w236986 - 2 : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    exact csInf_le ⟨0, b⟩ (Or.inl rfl)
  have h2 : ∀ s, w111095 C (l.valuation F).valuationSubring s → w514118 C l ≤ w159855 C.w236986 s := fun s hs =>
    csInf_le ⟨0, b⟩ (Or.inr ⟨s, hs, rfl⟩)
  refine ⟨Real.sInf_nonneg b, ?_, h2⟩
  obtain t | ⟨ν, hν, t⟩ := w184962 C l
  · rwa [w353121, t, ENat.mul_top (by simp), min_eq_left le_top, ENat.toNat_coe]
  · rw [show w353121 C l = min (2 * C.w236986 - 2) (3 * ν) by
      rw [w353121, t, ← ENat.toNat_coe (min _ _), Nat.mono_cast.map_min, Nat.cast_mul, Nat.cast_ofNat], Nat.cast_min]
    exact le_min h1 ((h2 ν (w639407 hν)).trans (by exact_mod_cast (w152516 hg ν.cast_nonneg).2))

theorem w617520 (f : w002254) (h : w101177) : w102330 := fun g d ε hg hε => by
  obtain ⟨A, hA⟩ := h g d 2 (ε / 2) hg le_rfl (half_pos hε)
  refine ⟨A, fun F _ _ C hd e => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  choose r hr hr' using fun l : HeightOneSpectrum (𝓞 F) => Real.lt_sInf_add_pos (Set.insert_nonempty
    (2 * C.w236986 - 2 : ℝ) (w159855 C.w236986 '' {s | w111095 C (l.valuation F).valuationSubring s})) (half_pos hε)
  have h1 := hA F C f1.toFinset r hd e (fun l hl => (f2 l).1 (by simpa using hl)) fun l _ =>
    e ▸ (hr l).imp Eq.ge fun ⟨s, hs, t⟩ => ⟨s, hs, t.le⟩
  have h2 : ∑ l ∈ f1.toFinset, (r l + ε / 2) * Real.log (Ideal.absNorm l.asIdeal) ≤
      ∑ l ∈ f1.toFinset, (w514118 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (by linarith [show r l < w514118 C l + ε / 2 from hr' l]) (Real.log_natCast_nonneg _)
  have h3 : 0 ≤ ε * Real.log |(discr F : ℝ)| :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [← finsum_mem_eq_finite_toFinset_sum (fun l => (w514118 C l + ε) * Real.log (Ideal.absNorm l.asIdeal)) f1] at h2
  push_cast at h1
  change _ ≤ _ + ∑ᶠ l ∈ {l | v259673 C l ≠ 0}, _ + _
  linarith

end w439130.w893729.w133511
