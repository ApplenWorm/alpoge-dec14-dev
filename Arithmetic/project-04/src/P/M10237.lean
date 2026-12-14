import Mathlib
import P.M05895

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w047935

open MvPowerSeries w733392.w556726 w733392.w556726.Z w733392.w556726.w649762 w733392.w556726.w123888

noncomputable section

theorem w466651 {m : ℕ} (u : Fin m → Fin 4 → ℂ) (hli : LinearIndependent ℂ u) (t : Fin m → ℂ) :
    ∃ d : Fin 4 → ℂ, ∀ k, ∑ i, u k i * d i = t k := by
  set U : Matrix (Fin m) (Fin 4) ℂ := Matrix.of u with hU
  have hrank : U.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row]
    have : Set.range U.row = Set.range u := rfl
    rw [this, finrank_span_eq_card hli, Fintype.card_fin]
  have htop : LinearMap.range U.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  obtain ⟨d, hd⟩ := LinearMap.range_eq_top.mp htop t
  refine ⟨d, fun k => ?_⟩
  have := congrFun hd k
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, U] using this

variable {l : ℂ} (Λ : v885827 l) {m : ℕ}

theorem w819363 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) (k : Fin m) (c : ℂ) :
    coeff (Finsupp.single k 1) (w389865 Λ u w (w139685 i - MvPolynomial.C c)) =
      u k i * PeriodPair.derivWeierstrassP (Λ.w683382 i) (w i) := by
  rw [w807811, map_sub, w813909, show (MvPolynomial.C c : w704041) = algebraMap ℂ w704041 c from rfl,
    Derivation.map_algebraMap, sub_zero, map_smul, map_mul, w491099, MvPolynomial.aeval_X, w125841]
  simp only [v885827.v325544, smul_eq_mul, map_ofNat]
  ring

theorem w274645 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4) :
    constantCoeff (w389865 Λ u w (w139685 i - MvPolynomial.C (Λ.v617636 i (w i)))) = 0 := by
  rw [w661993, map_sub, w139685, MvPolynomial.aeval_X, w832023, MvPolynomial.aeval_C]
  simp

theorem w427892 (hinj : w364085) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ v799669 J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.w683382 i).lattice) :
    ∀ r ∈ w542968 m, ∃ c : Fin 4 → ℂ,
      r - ∑ i ∈ J, c i • w389865 Λ u w (w139685 i - MvPolynomial.C (Λ.v617636 i (w i))) ∈ w542968 m ^ 2 := by
  intro r hr
  obtain ⟨d, hd⟩ := w466651 u hli (fun k => coeff (Finsupp.single k 1) r)
  refine ⟨fun i => d i / PeriodPair.derivWeierstrassP (Λ.w683382 i) (w i), w404200 _ ?_ ?_⟩
  · have hz : ∀ (c : ℂ) (i : Fin 4),
        constantCoeff (c • w389865 Λ u w (w139685 i - MvPolynomial.C (Λ.v617636 i (w i)))) = 0 := fun c i => by
      rw [smul_eq_C_mul, map_mul, w274645, mul_zero]
    rw [map_sub, map_sum]
    simp only [hz, Finset.sum_const_zero, sub_zero]
    exact hr
  · intro k
    rw [map_sub, map_sum]
    simp only [coeff_smul, w819363]
    have h1 : ∑ i ∈ J, d i / PeriodPair.derivWeierstrassP (Λ.w683382 i) (w i) *
        (u k i * PeriodPair.derivWeierstrassP (Λ.w683382 i) (w i)) = ∑ i ∈ J, u k i * d i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := w688123 hinj _ _ (hw i hi)
      field_simp
    have h2 : ∑ i ∈ J, u k i * d i = ∑ i, u k i * d i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [hu k i hi, zero_mul]
    rw [h1, h2, hd k, sub_self]

theorem w447750 (hinj : w364085) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ v799669 J) (hli : LinearIndependent ℂ u) (w : Fin 4 → ℂ)
    (hw : ∀ i ∈ J, 2 * w i ∉ (Λ.w683382 i).lattice) :
    ∀ (n : ℕ) (f : MvPowerSeries (Fin m) ℂ), ∃ q ∈ w131897 J (2 * n), f - w389865 Λ u w q ∈ w542968 m ^ n :=
  w148142 (w389865 Λ u w) (w232743 Λ u w) (w131897 J) (w155726 J) (w544498 J) (w510422 J) J
    (fun i => w139685 i - MvPolynomial.C (Λ.v617636 i (w i)))
    (fun i hi => Submodule.sub_mem _ (w899631 J i hi) (w378496 J 2 _))
    (fun i _ => RingHom.mem_ker.mpr (w274645 Λ u w i))
    (w427892 Λ hinj J u hu hli w hw)

theorem w755126 (hinj : w364085) (J : Finset (Fin 4)) (u : Fin m → Fin 4 → ℂ)
    (hu : ∀ j, u j ∈ v799669 J) (hli : LinearIndependent ℂ u) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) (w299032 : ∀ γ ∈ Γ, γ ∈ v799669 J)
    (hdist : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ w736387 Λ J → γ = γ')
    (h2 : ∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.w683382 i).lattice) (n : ℕ)
    (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) :
    ∃ q ∈ w131897 J (2 * n + 3 * n * Γ.card), ∀ γ ∈ Γ, t γ - w389865 Λ u (p1 + γ) q ∈ w542968 m ^ n := by
  classical
  have hsep : ∀ γ γ' : Fin 4 → ℂ, ∃ g ∈ w131897 J 3, γ ∈ Γ → γ' ∈ Γ → γ ≠ γ' →
      w389865 Λ u (p1 + γ') g ∈ w542968 m ∧ constantCoeff (w389865 Λ u (p1 + γ) g) = 1 := by
    intro γ γ'
    by_cases hc : γ ∈ Γ ∧ γ' ∈ Γ ∧ γ ≠ γ'
    · obtain ⟨i, hi, hxy⟩ := w107941 Λ hinj J p1 γ γ' (w299032 γ hc.1) (w299032 γ' hc.2.1)
        (fun i hi => w045451 _ _ (h2 γ hc.1 i hi))
        (fun i hi => w045451 _ _ (h2 γ' hc.2.1 i hi)) (hdist γ hc.1 γ' hc.2.1) hc.2.2
      have key : ∃ V ∈ w131897 J 3, MvPolynomial.aeval (Λ.v034202 (p1 + γ)) V ≠
          MvPolynomial.aeval (Λ.v034202 (p1 + γ')) V := by
        rcases hxy with h | h
        · refine ⟨w139685 i, w544498 J (by norm_num) (w899631 J i hi), ?_⟩
          rw [w139685, MvPolynomial.aeval_X, MvPolynomial.aeval_X, w832023, w832023]
          exact h
        · refine ⟨w491099 i, w384416 J i hi, ?_⟩
          rw [w491099, MvPolynomial.aeval_X, MvPolynomial.aeval_X, w125841, w125841]
          exact h
      obtain ⟨V, hV, w713276⟩ := key
      set a := MvPolynomial.aeval (Λ.v034202 (p1 + γ)) V with ha
      set b := MvPolynomial.aeval (Λ.v034202 (p1 + γ')) V with hb
      refine ⟨MvPolynomial.C (a - b)⁻¹ * (V - MvPolynomial.C b), ?_, fun _ _ _ => ⟨?_, ?_⟩⟩
      · have := w510422 J 0 3 (MvPolynomial.C (a - b)⁻¹) (V - MvPolynomial.C b) (w378496 J 0 _)
          (Submodule.sub_mem _ hV (w378496 J 3 b))
        simpa using this
      · show _ ∈ RingHom.ker constantCoeff
        rw [RingHom.mem_ker, w661993, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.aeval_C, ← hb]
        simp
      · rw [w661993, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← ha]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr w713276)
    · exact ⟨1, w544498 J (Nat.zero_le 3) (w155726 J), fun h1 h2' h3 => absurd ⟨h1, h2', h3⟩ hc⟩
  choose G w723505 hG using hsep
  set e : (Fin 4 → ℂ) → w704041 := fun γ => ∏ γ' ∈ Γ.erase γ, G γ γ' ^ n with he
  have w497870 : ∀ γ, e γ ∈ w131897 J (3 * n * Γ.card) := by
    intro γ
    have := w825907 J (3 * n) (Γ.erase γ) _ (fun γ' _ => w935238 J 3 _ (w723505 γ γ') n)
    exact w544498 J (Nat.mul_le_mul_left _ (Finset.card_erase_le)) this
  have w347582 : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → w389865 Λ u (p1 + γ') (e γ) ∈ w542968 m ^ n := by
    intro γ hγ γ' hγ' w713276
    have hmem : γ' ∈ Γ.erase γ := Finset.mem_erase.mpr ⟨w713276.symm, hγ'⟩
    rw [he]
    simp only
    rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
    refine Ideal.mul_mem_right _ _ ?_
    rw [map_pow]
    exact Ideal.pow_mem_pow (hG γ γ' hγ hγ' w713276).1 n
  have w938587 : ∀ γ ∈ Γ, IsUnit (w389865 Λ u (p1 + γ) (e γ)) := by
    intro γ hγ
    refine isUnit_iff_constantCoeff.mpr ?_
    rw [he]
    simp only
    rw [map_prod, map_prod, Finset.prod_eq_one]
    · exact isUnit_one
    · intro γ' hγ'
      rw [map_pow, map_pow, (hG γ γ' hγ (Finset.mem_of_mem_erase hγ')
        (Finset.ne_of_mem_erase hγ').symm).2, one_pow]
  have hloc : ∀ γ, ∃ q ∈ w131897 J (2 * n), γ ∈ Γ →
      t γ - w389865 Λ u (p1 + γ) q * w389865 Λ u (p1 + γ) (e γ) ∈ w542968 m ^ n := by
    intro γ
    by_cases hγ : γ ∈ Γ
    · have hU := w938587 γ hγ
      obtain ⟨q, hq, hqm⟩ := w447750 Λ hinj J u hu hli (p1 + γ) (fun i hi => h2 γ hγ i hi) n
        (t γ * ↑hU.unit⁻¹)
      refine ⟨q, hq, fun _ => ?_⟩
      have : t γ - w389865 Λ u (p1 + γ) q * w389865 Λ u (p1 + γ) (e γ) =
          (t γ * ↑hU.unit⁻¹ - w389865 Λ u (p1 + γ) q) * w389865 Λ u (p1 + γ) (e γ) := by
        rw [sub_mul, mul_assoc, IsUnit.val_inv_mul, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ hqm
    · exact ⟨0, Submodule.zero_mem _, fun h => absurd h hγ⟩
  choose Q w544475 hQ using hloc
  refine ⟨∑ w331914 ∈ Γ, Q w331914 * e w331914, Submodule.sum_mem _ fun w331914 _ =>
    w510422 J _ _ _ _ (w544475 w331914) (w497870 w331914), fun γ hγ => ?_⟩
  rw [map_sum, ← Finset.add_sum_erase _ _ hγ, map_mul]
  rw [show ∀ x y z : MvPowerSeries (Fin m) ℂ, x - (y + z) = (x - y) - z from fun x y z => by ring]
  refine Ideal.sub_mem _ (hQ γ hγ) (Ideal.sum_mem _ fun w331914 w528902 => ?_)
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (w347582 w331914 (Finset.mem_of_mem_erase w528902) γ hγ
    (Finset.ne_of_mem_erase w528902))

end

end w733392.w556726.w047935
