module

public import P.M15497

@[expose] public section

namespace w387988

open UpperHalfPlane CongruenceSubgroup Complex
open scoped MatrixGroups ModularForm

private lemma w767161 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : w669086 f a)
    (τ : ℍ) : HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hs := ModularForm.hasSum_qExpansion (f := f) one_pos h1 τ
  convert hs using 3 with n
  exact (hf n).symm

private noncomputable def w997835 (p : ℕ) (hp : 0 < p) (τ : ℍ) (j : ℕ) : ℍ :=
  UpperHalfPlane.mk ((τ + j) / p) (by
    have : (((τ : ℂ) + j) / p).im = τ.im / p := by simp [Complex.div_natCast_im]
    rw [this]; exact div_pos τ.im_pos (by exact_mod_cast hp))

private noncomputable def w185586 (p : ℕ) (hp : 0 < p) (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk (p * τ) (by
    have : ((p : ℂ) * τ).im = p * τ.im := by simp
    rw [this]; exact mul_pos (by exact_mod_cast hp) τ.im_pos)

private lemma w631107 (p : ℕ) (hp : 0 < p) (τ : ℍ) (j n : ℕ) :
    Function.Periodic.qParam 1 (w997835 p hp τ j) ^ n =
      Function.Periodic.qParam p τ ^ n * (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j := by
  simp only [Function.Periodic.qParam, w997835, coe_mk, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma w690178 (p : ℕ) (hp : 0 < p) (τ : ℍ) (m : ℕ) :
    Function.Periodic.qParam p τ ^ (p * m) = Function.Periodic.qParam 1 τ ^ m := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma w082414 (p : ℕ) (hp : 0 < p) (τ : ℍ) (k : ℕ) :
    Function.Periodic.qParam 1 (w185586 p hp τ) ^ k = Function.Periodic.qParam 1 τ ^ (p * k) := by
  simp only [Function.Periodic.qParam, w185586, coe_mk, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma w585852 (p : ℕ) (hp : 0 < p) (n : ℕ) :
    ∑ j ∈ Finset.range p, (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j =
      if p ∣ n then (p : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne'
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).mpr h]
    simp
  · have h1 : cexp (2 * Real.pi * Complex.I / p) ^ n ≠ 1 :=
      fun h' ↦ h ((hζ.pow_eq_one_iff_dvd n).mp h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm n p, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

private lemma w045863 (p : ℕ) (hp : 0 < p) :
    Function.Injective (fun m : ℕ ↦ p * m) :=
  fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp h

private lemma w873881 (p : ℕ) (F : ℕ → ℂ) (x : ℕ)
    (hx : x ∉ Set.range (fun m : ℕ ↦ p * m)) :
    (if p ∣ x then F x else 0) = 0 := by
  rw [ite_eq_right_iff]
  rintro ⟨c, rfl⟩
  exact absurd ⟨c, rfl⟩ hx

private lemma w544700 {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : w669086 f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (p : ℂ) * a (p * m) * Function.Periodic.qParam 1 τ ^ m)
      (∑ j ∈ Finset.range p, f (w997835 p hp τ j)) := by
  have hj : ∀ j ∈ Finset.range p, HasSum (fun n : ℕ ↦ (a n : ℂ) *
      (Function.Periodic.qParam p τ ^ n * (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j))
      (f (w997835 p hp τ j)) := fun j _ ↦ by
    simpa [w631107] using w767161 f a hf (w997835 p hp τ j)
  have hF : HasSum (fun n : ℕ ↦ if p ∣ n then (p : ℂ) * a n * Function.Periodic.qParam p τ ^ n
      else 0) (∑ j ∈ Finset.range p, f (w997835 p hp τ j)) := by
    convert hasSum_sum hj using 1
    funext n
    rw [← Finset.mul_sum, ← Finset.mul_sum, w585852 p hp n]
    split_ifs <;> ring
  rw [← (w045863 p hp).hasSum_iff (w873881 p _)] at hF
  convert hF using 1
  funext m
  simp [w690178 p hp]

private lemma w466311 {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : w669086 f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ if p ∣ m then (a (m / p) : ℂ) * Function.Periodic.qParam 1 τ ^ m else 0)
      (f (w185586 p hp τ)) := by
  rw [← (w045863 p hp).hasSum_iff (w873881 p _)]
  convert w767161 f a hf (w185586 p hp τ) using 1
  funext k
  simp [w082414, Nat.mul_div_cancel_left k hp]

private lemma w871394 {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : w669086 f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (τ : ℍ) :
    ∑ j ∈ Finset.range p, f (w997835 p hp τ j) =
      p * (e * f τ - p * f (w185586 p hp τ)) := by
  have h2 := (((w767161 f a hf τ).mul_left (e : ℂ)).sub
    ((w466311 hp f a hf τ).mul_left (p : ℂ))).mul_left (p : ℂ)
  refine (w544700 hp f a hf τ).unique ?_
  convert h2 using 1
  funext m
  rw [hrec m]
  split_ifs <;> push_cast <;> ring

private lemma w412405 (N : ℕ) (τ : ℍ) :
    denom (w851535 N) τ = (N : ℂ) * τ + 1 := by
  rw [ModularGroup.denom_apply]
  simp [w851535]

private lemma w549066 (N : ℕ) : w851535 N ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [w851535]

private lemma w104464 {p K : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 (p * K)) 2) (τ : ℍ)
    (j r : ℕ) (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma0 (p * K))
    (w841431 : !![1, (j : ℤ); 0, (p : ℤ) ^ 1] * (w851535 (p * K) : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (r : ℤ); 0, (p : ℤ) ^ 1]) :
    f (w997835 p hp (w851535 (p * K) • τ) j) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (w997835 p hp τ r) := by
  have w614099 := congrFun (congrFun w841431 0) 0
  have w704676 := congrFun (congrFun w841431 0) 1
  have w931234 := congrFun (congrFun w841431 1) 0
  have w341140 := congrFun (congrFun w841431 1) 1
  simp [w851535, Matrix.mul_apply, Fin.sum_univ_two] at w614099 w704676 w931234 w341140
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc : (((p * K : ℕ) : ℂ) * τ + 1) ≠ 0 := by
    rw [← w412405]; exact denom_ne_zero _ _
  have hden : ((δ 1 0 : ℤ) : ℂ) * ((τ + r) / p) + ((δ 1 1 : ℤ) : ℂ) =
      ((p * K : ℕ) : ℂ) * τ + 1 := by
    field_simp
    have w807052 : ((δ 1 0 : ℤ) : ℂ) = p * (p * K) := by exact_mod_cast w931234.symm
    have w960997 : (p : ℂ) = (δ 1 0 : ℤ) * r + (δ 1 1 : ℤ) * p := by exact_mod_cast w341140
    push_cast
    linear_combination τ * w807052 - w960997
  have w626715 : ((δ 0 0 : ℤ) : ℂ) = 1 + j * (p * K) := by exact_mod_cast w614099.symm
  have w799080 : (j : ℂ) = (δ 0 0 : ℤ) * r + (δ 0 1 : ℤ) * p := by exact_mod_cast w704676
  have w573381 : ((w851535 (p * K) • τ : ℍ) : ℂ) = τ / (((p * K : ℕ) : ℂ) * τ + 1) := by
    rw [coe_specialLinearGroup_apply]
    simp [w851535]
  have w167635 : δ • w997835 p hp τ r = w997835 p hp (w851535 (p * K) • τ) j := by
    ext
    rw [coe_specialLinearGroup_apply]
    simp only [w997835, coe_mk, w573381]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    rw [hden]
    push_cast at hc ⊢
    field_simp
    have w009678 : (τ : ℂ) * p * K + 1 ≠ 0 := by convert hc using 1; ring
    rw [div_add' _ _ _ w009678, div_left_inj' w009678]
    linear_combination τ * w626715 - w799080
  rw [← w167635, SlashInvariantForm.slash_action_eqn_SL'' f hδ, ModularGroup.denom_apply]
  simp only [w997835, coe_mk]
  rw [hden]
  norm_cast

private lemma w331984 {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (hU : w944073) (τ : ℍ) :
    ∑ j ∈ Finset.range p, f (w997835 p hp.pos (w851535 (p * K) • τ) j) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * ∑ j ∈ Finset.range p, f (w997835 p hp.pos τ j) := by
  obtain ⟨ρ, δ, hδ⟩ :=
    hU (p * K) p 1 hp (dvd_mul_right p K) (w851535 (p * K)) (w549066 _)
  have w348522 : ∀ i, δ i ∈ Gamma0 (p * K) := fun i ↦ by
    simpa using mul_mem (Gamma1_in_Gamma0 _ (hδ i).1) (w549066 (p * K))
  have hr : Finset.range p = Finset.range (p ^ 1) := by rw [pow_one]
  rw [Finset.mul_sum, hr, Finset.sum_range, Finset.sum_range,
    ← Equiv.sum_comp ρ (fun i ↦ (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (w997835 p hp.pos τ i))]
  exact Finset.sum_congr rfl fun i _ ↦ w104464 hp.pos f τ i (ρ i) (δ i) (w348522 i) (hδ i).2

private lemma w429938 {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (a : ℕ → ℤ) (hf : w669086 f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (hU : w944073)
    (τ : ℍ) :
    f (w185586 p hp.pos (w851535 (p * K) • τ)) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (w185586 p hp.pos τ) := by
  have w926895 := w871394 hp.pos f a hf e hrec (w851535 (p * K) • τ)
  have E2 := w871394 hp.pos f a hf e hrec τ
  have w209888 := w331984 hp f hU τ
  have w608183 : f (w851535 (p * K) • τ) = (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f τ := by
    rw [SlashInvariantForm.slash_action_eqn_SL'' f (w549066 _), w412405]
    norm_cast
  have hp2 : (p : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  apply mul_left_cancel₀ hp2
  linear_combination w926895 - w209888 - (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * E2 + (p : ℂ) * e * w608183

private lemma w747841 {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (a : ℕ → ℤ) (hf : w669086 f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (hU : w944073) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] w851535 K = f := by
  funext σ
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd := denom_ne_zero (w851535 K) σ
  rw [w412405] at hd
  have h1 : w185586 p hp.pos (w851535 (p * K) • w997835 p hp.pos σ 0) = w851535 K • σ := by
    ext
    simp only [w185586, w997835, coe_mk, coe_specialLinearGroup_apply]
    simp [w851535]
    field_simp
  have h2 : w185586 p hp.pos (w997835 p hp.pos σ 0) = σ := by
    ext
    simp only [w185586, w997835, coe_mk]
    field_simp
    simp
  have h3 : ((p * K : ℕ) : ℂ) * (w997835 p hp.pos σ 0 : ℂ) + 1 = (K : ℂ) * σ + 1 := by
    simp only [w997835, coe_mk]
    push_cast
    field_simp
    simp
  have h := w429938 hp f a hf e hrec hU (w997835 p hp.pos σ 0)
  rw [h1, h2, h3] at h
  rw [ModularForm.SL_slash_apply, h, w412405, zpow_neg, zpow_two]
  field_simp

theorem w982250 : w071217 := by
  intro w855251 w265442 hU a M p e hp hL hrec w729626
  obtain ⟨K, rfl⟩ := w729626
  obtain ⟨hM1, ⟨f, hf⟩, w159613⟩ := hL
  have hK : 1 ≤ K := Nat.pos_of_ne_zero (by rintro rfl; simp at hM1)
  apply w159613 p hp (dvd_mul_right p K)
  rw [Nat.mul_div_cancel_left K hp.pos]
  refine w855251 (p * K) K f a hM1 hK hf ?_
  let S : Subgroup SL(2, ℤ) :=
    { carrier := {γ | (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f}
      one_mem' := SlashAction.slash_one _ _
      mul_mem' := fun {x y} hx hy ↦ by
        rw [Set.mem_ofPred_eq, SlashAction.slash_mul, hx, hy]
      inv_mem' := fun {x} hx ↦ by
        rw [Set.mem_ofPred_eq]
        conv_lhs => rw [← hx, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have h0 : Gamma0 (p * K) ≤ S := fun γ hγ ↦ by
    show (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have w573381 : w851535 K ∈ S := w747841 hp f a hf e hrec hU
  have hle := sup_le h0 ((Subgroup.zpowers_le (H := S)).mpr w573381)
  rw [w265442 K p hp] at hle
  exact fun γ hγ ↦ hle hγ

end w387988
