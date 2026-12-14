module
public import P.M80520
public import P.M15746

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

def w429007 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H ^ 3

theorem w213507 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    w429007 e H ≤ w429007 e' H' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he) (by omega)) (Nat.pow_le_pow_left hH 3)

private theorem w254066 : Primrec fun e : ℕ => 2 ^ e := by
  have h := Primrec.nat_iterate (f := fun e : ℕ => e) (g := fun _ : ℕ => 1) (h := fun _ x : ℕ => 2 * x)
    Primrec.id (Primrec.const 1) (Primrec.nat_mul.comp₂ (Primrec₂.const 2) Primrec₂.right)
  refine h.of_eq fun e => ?_
  induction e with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem w594104 : Primrec₂ w429007 := by
  have hH : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have h := Primrec.nat_mul.comp (Primrec.nat_mul.comp (w254066.comp Primrec.fst)
    (Primrec.succ.comp Primrec.fst)) (Primrec.nat_mul.comp (Primrec.nat_mul.comp hH hH) hH)
  exact h.of_eq fun p => by simp only [w429007, Nat.succ_eq_add_one]; ring

private theorem w595697 {P : ℚ[X]} {e H : ℕ} (h : w196375 P e H) :
    ∃ A : ℤ[X], A.map (Int.castRingHom ℚ) = P ∧ ∀ i, |A.coeff i| ≤ (H : ℤ) := by
  obtain ⟨A, hA⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts (f := Int.castRingHom ℚ) P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨A, hA, fun i => ?_⟩
  obtain ⟨z, w787437, hz⟩ := h.2 i
  have hc := congrArg (fun p => p.coeff i) hA
  simp only [coeff_map, eq_intCast] at hc
  have : A.coeff i = z := by exact_mod_cast hc.trans hz.symm
  rw [this]
  exact w787437

theorem w551153 {f q G : ℚ[X]} {e H : ℕ} (w736210 : G ≠ 0) (hf : w367886 f e H) (hG : w367886 G e H)
    (h : f * q = G) : w367886 q e (w429007 e H) := by
  obtain ⟨a, ha0, w934672, hfz⟩ := hf
  obtain ⟨b, w055743, w657158, w137131⟩ := hG
  obtain ⟨F, hF, hFH⟩ := w595697 hfz
  obtain ⟨B, hB, w689696⟩ := w595697 w137131
  set φ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast w055743.ne'
  have w029106 : f ≠ 0 := by rintro rfl; exact w736210 (by simp [← h])
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.2 ha') w029106 (by rw [← hF, Polynomial.map_zero])
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.2 hb') w736210 (by rw [← hB, Polynomial.map_zero])
  set κ := F.content
  set F₀ := F.primPart
  have w336326 : κ ≠ 0 := fun h0 => hF0 (content_eq_zero_iff.1 h0)
  have w893652 : 0 ≤ κ := Int.nonneg_of_normalize_eq_self normalize_content
  have w931637 : F₀.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 (primPart_ne_zero F)
  have e1 : F.map φ = C (κ : ℚ) * F₀.map φ := by
    conv_lhs => rw [eq_C_content_mul_primPart F]
    simp [φ]
    rfl
  have w741467 : f = C ((κ : ℚ) / a) * F₀.map φ := by
    have hc : C (a : ℚ) * f = C (κ : ℚ) * F₀.map φ := by rw [← hF, e1]
    calc f = C ((a : ℚ)⁻¹) * (C (a : ℚ) * f) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha', C_1, one_mul]
      _ = _ := by rw [hc, ← mul_assoc, ← C_mul, div_eq_inv_mul]
  have w157548 : B.map φ = F₀.map φ * (C ((κ : ℚ) * b / a) * q) := by
    rw [hB, ← h, w741467, show (κ : ℚ) * b / a = κ / a * b by ring, C_mul]
    ring
  obtain ⟨R, hR⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast F₀ B (isPrimitive_primPart F)).2
    ⟨_, w157548⟩
  have hR' : R.map φ = C ((κ : ℚ) * b / a) * q :=
    mul_left_cancel₀ w931637 (by rw [← Polynomial.map_mul, ← hR, w157548])
  have w221876 : R ≠ 0 := by rintro rfl; exact hB0 (by rw [hR, mul_zero])
  have w327331 : B.natDegree ≤ e := by
    have := w137131.1
    rwa [← hB, natDegree_map_eq_of_injective hφ] at this
  have w914978 : R.natDegree ≤ e := by
    have := natDegree_mul (primPart_ne_zero F) w221876
    rw [← hR] at this
    omega
  have w869427 : κ.natAbs ≤ H := by
    have hd : κ.natAbs ∣ F.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have hl : (F.leadingCoeff.natAbs : ℤ) ≤ H := by
      rw [← Int.abs_eq_natAbs]
      exact hFH _
    have w308160 : 0 < F.leadingCoeff.natAbs := Int.natAbs_pos.2 (leadingCoeff_ne_zero.2 hF0)
    exact (Nat.le_of_dvd w308160 hd).trans (by exact_mod_cast hl)
  have w450747 : ((κ.natAbs : ℕ) : ℚ) = κ := by
    rw [Nat.cast_natAbs, abs_of_nonneg w893652]
  have key : C (((κ.natAbs * b : ℕ)) : ℚ) * q = C (a : ℚ) * R.map φ := by
    rw [hR', ← mul_assoc, ← C_mul]
    congr 2
    push_cast
    rw [w450747]
    field_simp
  have w119855 : 1 ≤ H := by omega
  have hM1 : 1 ≤ 2 ^ e * (e + 1) * H := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hQ : w429007 e H = 2 ^ e * (e + 1) * H * H * H := by
    simp only [w429007]
    ring
  refine ⟨κ.natAbs * b, Nat.mul_pos (Int.natAbs_pos.2 w336326) w055743, ?_, ?_, fun i => ?_⟩
  · rw [hQ]
    have h1 : κ.natAbs * b ≤ H * H := Nat.mul_le_mul w869427 w657158
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul hM1 (le_refl H)) (le_refl H)
    rw [one_mul] at h2
    exact h1.trans h2
  · rw [key]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_map_eq_of_injective hφ R).le.trans w914978)
  · refine ⟨a * R.coeff i, ?_, ?_⟩
    · have w384496 := w824009 (A := R) (B := F₀) hB0 (by rw [hR, mul_comm]) w327331 w689696 i
      rw [abs_mul, Nat.abs_cast]
      have w534046 : (a : ℤ) * ((2 ^ e * (e + 1) * H : ℕ) : ℤ) ≤ (w429007 e H : ℤ) := by
        have hn : a * (2 ^ e * (e + 1) * H) ≤ w429007 e H := by
          rw [hQ]
          calc a * (2 ^ e * (e + 1) * H) ≤ H * (2 ^ e * (e + 1) * H) := Nat.mul_le_mul_right _ w934672
            _ = 2 ^ e * (e + 1) * H * H * 1 := by ring
            _ ≤ 2 ^ e * (e + 1) * H * H * H := Nat.mul_le_mul_left _ w119855
        exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_left w384496 (by positivity)).trans w534046
    · rw [key, coeff_C_mul, coeff_map]
      simp [φ]

end w387988
