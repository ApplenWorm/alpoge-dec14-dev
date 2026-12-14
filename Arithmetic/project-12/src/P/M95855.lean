module
public import P.M15746
public import P.M49596
public import P.M64121

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

private lemma w595697 {P : ℚ[X]} {e H : ℕ} (h : w196375 P e H) :
    ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = P ∧ q.natDegree ≤ e ∧ ∀ i, |q.coeff i| ≤ (H : ℤ) := by
  have hl : P ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩
  obtain ⟨q, hq⟩ := (mem_lifts P).mp hl
  refine ⟨q, hq, ?_, fun i => ?_⟩
  · rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int q, hq]
    exact h.1
  · obtain ⟨z, hz, w904699⟩ := h.2 i
    have w751579 : (q.coeff i : ℚ) = P.coeff i := by
      rw [← hq, coeff_map]
      rfl
    have : q.coeff i = z := by exact_mod_cast w751579.trans w904699.symm
    rw [this]
    exact hz

def w036827 (e H : ℕ) : ℕ :=
  e * H * H + 2 ^ (e * e) * (e * e + 1) * ((e + 1) * H * ((e + 1) * H + 1) ^ e)

theorem w370028 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    w036827 e H ≤ w036827 e' H' := by
  unfold w036827
  have h1 : 1 ≤ (e' + 1) * H' + 1 := Nat.le_add_left _ _
  gcongr

theorem w813727 : Primrec₂ w036827 := by
  have w462571 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hmul := Primrec.nat_mul
  have w081924 := Primrec.nat_add
  have he : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have hH : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hee : Primrec fun p : ℕ × ℕ => p.1 * p.1 := hmul.comp he he
  have w992238 : Primrec fun p : ℕ × ℕ => (p.1 + 1) * p.2 :=
    hmul.comp (w081924.comp he (Primrec.const 1)) hH
  have hc : Primrec fun p : ℕ × ℕ => (p.1 + 1) * p.2 * ((p.1 + 1) * p.2 + 1) ^ p.1 :=
    hmul.comp w992238 (w462571.comp (w081924.comp w992238 (Primrec.const 1)) he)
  have hm : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 * p.1) * (p.1 * p.1 + 1) :=
    hmul.comp (w462571.comp (Primrec.const 2) hee) (w081924.comp hee (Primrec.const 1))
  exact w081924.comp (hmul.comp (hmul.comp he hH) hH) (hmul.comp hm hc)

theorem w711244 {p g : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree) (hg : g.Separable)
    (w854758 : ∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) (hps : w196375 p e H)
    (hgs : w196375 g e H) :
    ∃ (κ : ℕ) (G : ℚ[X]), 0 < κ ∧ (Polynomial.C (κ : ℚ) * g).comp p = derivative p * G ∧ G.Separable ∧
      (∃ N : ℕ, (Polynomial.C (κ : ℚ) * g).comp p ∣ G ^ N) ∧
      w196375 (Polynomial.C (κ : ℚ) * g) e (w036827 e H) ∧
      w196375 G (e * e) (w036827 e H) := by
  obtain ⟨G₀, hG₀, hsep, N, hdvd⟩ := w210770 p g hp1 hg w854758
  have hp' : derivative p ≠ 0 := by
    intro h
    have := congrArg natDegree (eq_C_of_derivative_eq_zero h)
    rw [natDegree_C] at this
    omega
  have hF0 : g.comp p ≠ 0 := by
    rw [hG₀]
    exact mul_ne_zero hp' hsep.ne_zero
  obtain ⟨f, hf, hfd, hfH⟩ := w595697 (hgs.comp hps)
  obtain ⟨d, hd, -, w702439⟩ := w595697 hps.v367928
  have w579870 : d ≠ 0 := by
    rintro rfl
    exact hp' (by rw [← hd, Polynomial.map_zero])
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact hF0 (by rw [← hf, Polynomial.map_zero])
  set κ := d.content.natAbs with hκ
  have w827205 : (κ : ℤ) = d.content := Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have w336326 : 0 < κ := Int.natAbs_pos.mpr (content_eq_zero_iff.not.mpr w579870)
  have w450747 : (κ : ℚ) ≠ 0 := by exact_mod_cast w336326.ne'
  have hdm : d.map (Int.castRingHom ℚ) = C (κ : ℚ) * d.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart d, ← w827205]
    simp [Polynomial.map_mul]
  obtain ⟨A, hA⟩ : d.primPart ∣ f := by
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (isPrimitive_primPart d), hf]
    refine ⟨C (κ : ℚ) * G₀, ?_⟩
    rw [hG₀, ← hd, hdm]
    ring
  set G := A.map (Int.castRingHom ℚ) with hG
  have w453590 : derivative p * G = C (κ : ℚ) * g.comp p := by
    rw [← hd, hdm, ← hf, hA, Polynomial.map_mul]
    ring
  have w747909 : G = C (κ : ℚ) * G₀ := by
    apply mul_left_cancel₀ hp'
    rw [w453590, hG₀]
    ring
  have w215941 : κ ≤ e * H := by
    have w713276 : d.coeff d.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr w579870
    have h1 := Int.natAbs_le_of_dvd_ne_zero (content_dvd_coeff d.natDegree) w713276
    have h2 : ((d.coeff d.natDegree).natAbs : ℤ) ≤ ((e * H : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact w702439 _
    have h3 : (d.coeff d.natDegree).natAbs ≤ e * H := by exact_mod_cast h2
    exact h1.trans h3
  refine ⟨κ, G, w336326, ?_, ?_, ⟨N + 1, ?_⟩, ?_, ?_⟩
  · rw [mul_comp, C_comp, w453590]
  · rw [w747909]
    exact Separable.unit_mul (isUnit_C.mpr (Ne.isUnit w450747)) hsep
  · rw [mul_comp, C_comp, pow_succ']
    refine mul_dvd_mul (by rw [w747909]; exact dvd_mul_right _ _) (hdvd.trans (pow_dvd_pow_of_dvd ?_ N))
    rw [w747909]
    exact dvd_mul_left _ _
  · have hC := hgs.v338785 (κ : ℤ)
    simp only [Int.cast_natCast, Int.natAbs_natCast] at hC
    refine hC.mono le_rfl ?_
    unfold w036827
    exact (Nat.mul_le_mul_right H w215941).trans (Nat.le_add_right _ _)
  · refine ⟨natDegree_map_le.trans ((natDegree_le_of_dvd (Dvd.intro_left _ hA.symm) w029106).trans hfd),
      fun i => ⟨A.coeff i, ?_, by rw [hG, coeff_map]; rfl⟩⟩
    refine (w824009 w029106 (by rw [hA, mul_comm]) hfd hfH i).trans ?_
    unfold w036827
    exact_mod_cast Nat.le_add_left _ _

end w387988
