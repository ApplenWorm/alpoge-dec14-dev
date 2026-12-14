module
public import P.M58719

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm

private lemma w734536 (a b d : ℝ) (w437290 : 0 ≤ a * d) (c : ℂ) :
    σ (w225595 a b d) c = c := by
  unfold w225595
  split_ifs with h
  · simp [σ]
  · have hpos : 0 < a * d := lt_of_le_of_ne w437290 (Ne.symm h)
    simp [σ, Matrix.det_fin_two, hpos]

private lemma w472021 (g : SL(2, ℤ)) (c : ℂ) : σ (g : GL (Fin 2) ℝ) c = c := by
  simp [σ]

private lemma w364943 (M h l : ℕ) (g : SL(2, ℤ)) (G H : ℍ → ℂ) :
    w529830 M h l g (G + H) = w529830 M h l g G + w529830 M h l g H := by
  unfold w529830
  simp only [SlashAction.add_slash, Finset.sum_add_distrib]
  split_ifs <;> abel

private lemma w229874 (M h l : ℕ) (g : SL(2, ℤ)) : w529830 M h l g 0 = 0 := by
  unfold w529830
  simp [SlashAction.zero_slash]

private lemma w044428 (M h l : ℕ) (g : SL(2, ℤ)) (c : ℂ) (G : ℍ → ℂ) :
    w529830 M h l g (c • G) = c • w529830 M h l g G := by
  unfold w529830
  have h1 : ∀ j : ℕ, σ (w225595 1 ((h * j : ℕ) : ℝ) l) c = c := fun j ↦
    w734536 _ _ _ (by positivity) c
  have h2 : σ ((g : GL (Fin 2) ℝ) * w225595 l 0 1) c = c := by
    rw [σ_mul, w734536 _ _ _ (by positivity), w472021]
  simp only [ModularForm.smul_slash, h1, h2, Finset.smul_sum, smul_add]
  split_ifs <;> simp

private lemma w040788 {ι : Type*} (M h l : ℕ) (g : SL(2, ℤ)) (s : Finset ι)
    (G : ι → ℍ → ℂ) :
    w529830 M h l g (∑ i ∈ s, G i) = ∑ i ∈ s, w529830 M h l g (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w229874]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, w364943, ih]

private lemma w649506 {M h l : ℕ} {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) :
    w529830 M h l g F = w529830 M h l 1 F := by
  unfold w529830
  congr 1
  split_ifs
  · rfl
  · rw [SlashAction.slash_mul, ← ModularForm.SL_slash, hF g hg]
    simp

private lemma w941743 {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    ∀ γ ∈ Gamma0 M, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := by
  intro γ hγ
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ ⟨γ, hγ, rfl⟩

private lemma w831564 {N : ℕ} (f : CuspForm (Gamma0 N) 2) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (qExpansion 1 f).coeff m * Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  exact ModularForm.hasSum_qExpansion f one_pos h1 τ

private lemma w680187 (w720662 : w029130) {M h l : ℕ} {e : ℤ} (a : ℕ → ℤ)
    (f : CuspForm (Gamma0 M) 2) (hf : w669086 f a) (hl : l.Prime) (hlh : ¬ l ∣ h)
    (hrec : ∀ n, a (l * n) = e * a n - if l ∣ n ∧ ¬ l ∣ M then l * a (n / l) else 0) :
    w529830 M h l 1 f = (e : ℂ) • (f : ℍ → ℂ) := by
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  have hsum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
    intro τ
    simpa [hf'] using w831564 f τ
  funext τ
  refine (w720662.1 M h l f (fun n ↦ (a n : ℂ)) hl hlh hsum τ).unique ?_
  convert (hsum τ).mul_left (e : ℂ) using 1
  funext n
  rw [hrec n]
  split_ifs <;> push_cast <;> ring

private lemma w647202 (g : SL(2, ℤ)) (i j : Fin 2) :
    (g : GL (Fin 2) ℝ) i j = (g i j : ℝ) := by
  simp

private lemma w126244 (g : SL(2, ℤ)) (k : ℕ) :
    ((g ^ k : SL(2, ℤ)) : GL (Fin 2) ℝ) = (g : GL (Fin 2) ℝ) ^ k :=
  map_pow (Matrix.SpecialLinearGroup.mapGL ℝ) g k

private lemma w495252 (n k : ℕ) : w851535 n ^ k = w851535 (n * k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w851535]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [w851535, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma w256964 (M : ℕ) :
    ∃ γ ∈ Gamma0 M, (γ : GL (Fin 2) ℝ) = upperRightHom (1 : ℝ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  rw [Subgroup.mem_strictPeriods_iff] at h1
  exact Subgroup.mem_map.1 h1

private lemma w327382 {M h r : ℕ} (hh : h ≠ 0) (hM : M = h ^ 2 * r) (N : ℕ) :
    ∃ γ ∈ Gamma0 M, (γ : GL (Fin 2) ℝ) * upperRightHom ((h : ℝ)⁻¹) ^ N =
      upperRightHom ((h : ℝ)⁻¹) ^ N * ((w851535 M : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
  have w557112 : Matrix.det !![1 + (N : ℤ) * h * r, -((N : ℤ) ^ 2 * r); (M : ℤ), 1 - N * h * r] =
      1 := by
    simp [Matrix.det_fin_two, hM]
    ring
  obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ),
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![1 + (N : ℤ) * h * r, -((N : ℤ) ^ 2 * r); (M : ℤ),
        1 - N * h * r] := ⟨⟨_, w557112⟩, rfl⟩
  refine ⟨γ, Gamma0_mem.2 (by simp [hγ]), ?_⟩
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, w647202, upperRightHom_apply]
  fin_cases i <;> fin_cases j <;> simp [w851535, hM, hγ] <;> field_simp <;> ring

private lemma w570960 {M : ℕ} {F : ℍ → ℂ} (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) (X : GL (Fin 2) ℝ) :
    F ∣[(2 : ℤ)] ((γ : GL (Fin 2) ℝ) * X) = F ∣[(2 : ℤ)] X := by
  rw [SlashAction.slash_mul, ← ModularForm.SL_slash, hF γ hγ]

private lemma w410684 {M h : ℕ} (hh : h ≠ 0) (hM : h ^ 2 ∣ M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) (N K : ℕ) :
    F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N * (w851535 (M / h) : GL (Fin 2) ℝ) ^ K) =
      F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (N % h) *
        (w851535 (M / h) : GL (Fin 2) ℝ) ^ (K % h)) := by
  obtain ⟨r, hr⟩ := hM
  have w800729 : (w851535 (M / h) : GL (Fin 2) ℝ) ^ h =
      ((w851535 M : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
    rw [← w126244, w495252]
    congr 2
    rw [hr, pow_two, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]
    ring_nf
  have w633118 : upperRightHom ((h : ℝ)⁻¹) ^ h = upperRightHom (1 : ℝ) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hh)]
  obtain ⟨w077605, w441976, w312298⟩ := w256964 M
  have hN : ∀ N q K : ℕ, F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (N + h * q) *
      (w851535 (M / h) : GL (Fin 2) ℝ) ^ K) = F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N *
      (w851535 (M / h) : GL (Fin 2) ℝ) ^ K) := by
    intro N q K
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show N + h * (q + 1) = h + (N + h * q) by ring, pow_add, mul_assoc, w633118, ← w312298,
        w570960 hF w441976, ih]
  have hK : ∀ N K q : ℕ, F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N *
      (w851535 (M / h) : GL (Fin 2) ℝ) ^ (K + h * q)) = F ∣[(2 : ℤ)]
      (upperRightHom ((h : ℝ)⁻¹) ^ N * (w851535 (M / h) : GL (Fin 2) ℝ) ^ K) := by
    intro N K q
    induction q with
    | zero => simp
    | succ q ih =>
      obtain ⟨γ, hγ, w458507⟩ := w327382 hh hr N
      rw [show K + h * (q + 1) = h + (K + h * q) by ring, pow_add, ← mul_assoc, w800729, ← w458507,
        mul_assoc, w570960 hF hγ, ih]
  conv_lhs => rw [← Nat.mod_add_div N h, ← Nat.mod_add_div K h]
  rw [hN, hK]

private lemma w779654 {M h : ℕ} (hh : h ≠ 0) (hM : h ^ 2 ∣ M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) {N N' K K' : ℕ} (hN : (N : ZMod h) = N')
    (hK : (K : ZMod h) = K') :
    F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N * (w851535 (M / h) : GL (Fin 2) ℝ) ^ K) =
      F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N' *
        (w851535 (M / h) : GL (Fin 2) ℝ) ^ K') := by
  rw [w410684 hh hM hF N K, w410684 hh hM hF N' K',
    (ZMod.natCast_eq_natCast_iff' N N' h).1 hN, (ZMod.natCast_eq_natCast_iff' K K' h).1 hK]

private lemma w270342 (h N : ℕ) :
    upperRightHom ((h : ℝ)⁻¹) ^ N = upperRightHom ((N : ℝ) / h) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, div_eq_mul_inv]

private lemma w842356 (h M N K : ℕ) (c : ℂ) :
    σ (upperRightHom ((h : ℝ)⁻¹) ^ N * (w851535 (M / h) : GL (Fin 2) ℝ) ^ K) c = c := by
  rw [← AddChar.map_nsmul_eq_pow, ← w126244, σ_mul, w472021]
  simp [σ, Matrix.det_fin_two]

theorem w145702 : w635350 := by
  intro w720662 w265442 w105017 w819823 a M h l _ e t hM w331345 w378092 hl hlh hrec n
  obtain ⟨f, hf⟩ := w378092
  have hh : h ≠ 0 := NeZero.ne h
  have w004599 : h ^ 2 ∣ M := (pow_dvd_pow h (by norm_num)).trans w331345
  have hcop : Nat.Coprime l h := (Nat.Prime.coprime_iff_not_dvd hl).2 hlh
  set w573261 : (ZMod h)ˣ := ZMod.unitOfCoprime l hcop
  have w534823 : (w573261 : ZMod h) = (l : ZMod h) := ZMod.coe_unitOfCoprime l hcop
  set l' : ℕ := ((w573261⁻¹ : (ZMod h)ˣ) : ZMod h).val
  have w156098 : (l' : ZMod h) = ((w573261⁻¹ : (ZMod h)ˣ) : ZMod h) := ZMod.natCast_zmod_val _
  have hll' : l * l' ≡ 1 [MOD h] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [w156098, ← w534823, Units.mul_inv]
  obtain ⟨g, hg, w137398⟩ := w265442 M h l l' hM w331345 hl hlh hll'
  have hF := w941743 f
  have w022294 : w529830 M h l g f = (e : ℂ) • (f : ℍ → ℂ) :=
    (w649506 hg hF).trans (w680187 w720662 a f hf hl hlh hrec)
  have w424931 : ∀ j k : ZMod h, w529830 M h l g ((f : ℍ → ℂ) ∣[(2 : ℤ)]
      (upperRightHom ((h : ℝ)⁻¹) ^ j.val * (w851535 (M / h) : GL (Fin 2) ℝ) ^ k.val)) =
      (e : ℂ) • ((f : ℍ → ℂ) ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (j * w573261).val *
        (w851535 (M / h) : GL (Fin 2) ℝ) ^ (k * ((w573261⁻¹ : (ZMod h)ˣ) : ZMod h)).val)) := by
    intro j k
    rw [w137398 f hF, w022294, ModularForm.smul_slash, w842356]
    congr 1
    refine w779654 hh w004599 hF ?_ ?_
    · push_cast
      simp [w534823]
    · push_cast
      simp [w156098]
  have htp : w142257 a M h t = ∑ x : (ZMod h)ˣ, ∑ k : ZMod h, ∑ j : ZMod h,
      (((h : ℂ)⁻¹ * ZMod.stdAddChar (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k))) *
        ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(j * (x : ZMod h))))) •
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ j.val *
        (w851535 (M / h) : GL (Fin 2) ℝ) ^ k.val)) := by
    unfold w142257
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [w105017 M h f a x hM hf]
    simp only [ModularForm.SL_smul_slash, SlashAction.sum_slash, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [ModularForm.SL_slash, w126244, SlashAction.slash_mul, w270342]
  have hT : w529830 M h l g (w142257 a M h t) = (e : ℂ) • w142257 a M h t := by
    rw [htp]
    simp only [w040788, w044428, w424931, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.mulLeft w573261⁻¹) _ _ fun x ↦ ?_
    refine Fintype.sum_equiv (Units.mulRight w573261⁻¹) _ _ fun k ↦ ?_
    refine Fintype.sum_equiv (Units.mulRight w573261) _ _ fun j ↦ ?_
    simp only [Equiv.coe_mulLeft, Units.mulRight_apply]
    congr 1
    have e1 : -(t * (((w573261⁻¹ * x)⁻¹ : (ZMod h)ˣ) : ZMod h) * (k * ((w573261⁻¹ : (ZMod h)ˣ) : ZMod h))) =
        -(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k) := by
      rw [mul_inv_rev, inv_inv, Units.val_mul]
      linear_combination (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k)) * w573261.mul_inv
    have e2 : -(j * (w573261 : ZMod h) * ((w573261⁻¹ * x : (ZMod h)ˣ) : ZMod h)) = -(j * (x : ZMod h)) := by
      rw [Units.val_mul]
      linear_combination (-(j * (x : ZMod h))) * w573261.mul_inv
    rw [e1, e2]
    ring
  obtain ⟨G, hG⟩ := (w819823 a M h hM w331345 ⟨f, hf⟩).2 t
  have w073541 : ∀ γ ∈ Gamma0 M, w142257 a M h t ∣[(2 : ℤ)] γ = w142257 a M h t := by
    rw [← hG]
    exact w941743 G
  have w857782 : w529830 M h l 1 (w142257 a M h t) = (e : ℂ) • w142257 a M h t :=
    (w649506 hg w073541).symm.trans hT
  have w139424 : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (qExpansion 1 (w142257 a M h t)).coeff m *
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (w142257 a M h t τ) := by
    intro τ
    have := w831564 G τ
    rwa [hG] at this
  have h1 := w720662.1 M h l _ (fun m ↦ (qExpansion 1 (w142257 a M h t)).coeff m) hl hlh w139424
  have h2 : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ ((e : ℂ) * (qExpansion 1 (w142257 a M h t)).coeff m) *
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (w529830 M h l 1 (w142257 a M h t) τ) := by
    intro τ
    rw [w857782]
    simpa [mul_assoc] using (w139424 τ).mul_left (e : ℂ)
  have hcd := congrFun (w720662.2 _ _ _ h1 h2) n
  linear_combination hcd

end w387988
