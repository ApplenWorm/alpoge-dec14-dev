module
public import P.M46644

@[expose] public section

namespace w387988.w875162.w457474

open w351061 Real Module Matrix Complex
open scoped Classical

namespace w306619

noncomputable def w778996 (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℂ := (v 0 : ℂ) * Λ.ω₁ + (v 1 : ℂ) * Λ.ω₂

def w677071 {p : ℕ} (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) : Fin 2 → ℤ := fun i => ((a i).val : ℤ) - p * m i

theorem w965747 {p : ℕ} [Fact p.Prime] (ν : Fin 2 → ZMod p) {t : ZMod p} (ht : t ≠ 0) :
    w859511 (t • ν) = w859511 ν := by
  ext a
  simp only [w859511, Set.mem_ofPred_eq, Matrix.smul_vecMul]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have h2 : t • (ν ᵥ* a) = t • (s • ν) := by rw [hs, smul_comm]
    exact smul_right_injective _ ht h2
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [hs, smul_comm]⟩

theorem w762367 {p : ℕ} :
    (fun i => ((Pi.single 0 1 : Fin 2 → ℤ) i : ZMod p)) = w022217 p := by
  funext i; fin_cases i <;> simp [w022217]

theorem w787145 {p : ℕ} [Fact p.Prime] {ν : Fin 2 → ZMod p} (hp : 10 ^ 8 ≤ p)
    (w968821 : ∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 →
      w859511 ν = w859511 (fun i => (μ i : ZMod p)) → p < max (μ 0).natAbs (μ 1).natAbs ^ 4)
    {v : Fin 2 → ℤ} (w573381 : (fun i => (v i : ZMod p)) ∈ w241638 (w022217 p) ν)
    (w713276 : v ≠ Pi.single 0 1) : (100 : ℝ) ≤ ‖v‖ := by
  set μ : Fin 2 → ℤ := v - Pi.single 0 1 with hμ
  have hμ0 : μ ≠ 0 := sub_ne_zero.mpr w713276
  obtain ⟨t, ht⟩ := (Finset.mem_filter.mp w573381).2
  have hcast : (fun i => (μ i : ZMod p)) = t • ν := by
    have h1 := congrFun ht
    funext i
    have h2 := congrFun (w762367 (p := p)) i
    simp only [hμ, Pi.sub_apply, Int.cast_sub, Pi.add_apply, Pi.smul_apply] at h1 h2 ⊢
    rw [h1 i, h2]; ring
  have hM : 101 ≤ max (μ 0).natAbs (μ 1).natAbs := by
    by_cases h0 : (fun i => (μ i : ZMod p)) = 0
    · obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra h; push Not at h; exact hμ0 (funext h)
      have hdvd : (p : ℤ) ∣ μ i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h0 i)
      have hle : p ≤ (μ i).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natCast_dvd.mp hdvd)
      fin_cases i <;> simp at hle <;> omega
    · have htne : t ≠ 0 := by rintro rfl; exact h0 (by rw [hcast, zero_smul])
      have hb : w859511 ν = w859511 (fun i => (μ i : ZMod p)) := by rw [hcast, w965747 ν htne]
      have hlt := w968821 μ h0 hb
      by_contra hle
      push Not at hle
      have : max (μ 0).natAbs (μ 1).natAbs ^ 4 ≤ 100 ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
  have key : ∀ i, 101 ≤ (μ i).natAbs → (100 : ℝ) ≤ ‖v‖ := by
    intro i hi
    have w731994 : v i = μ i + (Pi.single 0 1 : Fin 2 → ℤ) i := by simp [hμ]
    have hs : |(Pi.single 0 1 : Fin 2 → ℤ) i| ≤ 1 := by fin_cases i <;> simp
    have hai : (101 : ℤ) ≤ |μ i| := by rw [← Int.natCast_natAbs]; exact_mod_cast hi
    have w715732 : (100 : ℤ) ≤ |v i| := by
      rw [w731994]
      have := abs_sub_abs_le_abs_sub (μ i) (-(Pi.single 0 1 : Fin 2 → ℤ) i)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    calc (100 : ℝ) ≤ |((v i : ℤ) : ℝ)| := by exact_mod_cast w715732
      _ = ‖v i‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖v‖ := norm_le_pi_norm v i
  rcases le_max_iff.mp hM with h | h
  · exact key 0 h
  · exact key 1 h

theorem w791400 {p : ℕ} [NeZero p] (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    (fun i => (w677071 a m i : ZMod p)) = a := by
  funext i; simp [w677071]

theorem w496042 {p : ℕ} [NeZero p] (a : Fin 2 → ZMod p) :
    Function.Injective (w677071 a) := by
  intro m m' h
  funext i
  have h1 := congrFun h i
  simp only [w677071, sub_right_inj] at h1
  exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne p) h1

theorem w402600 {p : ℕ} [NeZero p] (Λ : PeriodPair) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    w030968 Λ a - w778996 Λ m = w778996 Λ (w677071 a m) / p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [w030968, w778996, w677071]
  push_cast
  field_simp
  ring

theorem w178937 (Λ : PeriodPair) {v : Fin 2 → ℤ} (h : w778996 Λ v = 0) : v = 0 := by
  have := LinearIndependent.pair_iff.mp Λ.indep (v 0) (v 1) (by
    simp only [Complex.real_smul]; push_cast; exact h)
  funext i; fin_cases i
  · exact_mod_cast this.1
  · exact_mod_cast this.2

theorem w687177 (Λ : PeriodPair) : Summable fun v : Fin 2 → ℤ => ‖w778996 Λ v‖⁻¹ ^ 4 := by
  let e : (Fin 2 → ℤ) ≃ Λ.lattice := (finTwoArrowEquiv ℤ).trans Λ.latticeEquivProd.symm.toEquiv
  have he : ∀ v, ((e v : Λ.lattice) : ℂ) = w778996 Λ v := fun v => by
    simp [e, w778996, PeriodPair.latticeEquiv_symm_apply]
  have hs := ZLattice.summable_norm_pow_inv Λ.lattice 4 (by simp)
  have := (e.summable_iff (f := fun z : Λ.lattice => ‖(z : ℂ)‖⁻¹ ^ 4)).mpr hs
  simpa [Function.comp_def, he] using this

theorem w099689 (w511009 : w984954) (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    HasSum (fun m : Fin 2 → ℤ => 6 / (z - w778996 Λ m) ^ 4) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) := by
  let e : (Fin 2 → ℤ) ≃ Λ.lattice := (finTwoArrowEquiv ℤ).trans Λ.latticeEquivProd.symm.toEquiv
  have he : ∀ v, ((e v : Λ.lattice) : ℂ) = w778996 Λ v := fun v => by
    simp [e, w778996, PeriodPair.latticeEquiv_symm_apply]
  have := (e.hasSum_iff (f := fun ω : Λ.lattice => 6 / (z - ω) ^ 4)).mpr (w511009 Λ z hz)
  simpa [Function.comp_def, he] using this

theorem w836896 {p : ℕ} [Fact p.Prime] :
    w677071 (w022217 p) 0 = Pi.single 0 1 := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  funext i; fin_cases i <;> simp [w677071, w022217, ZMod.val_one]

end w306619

open w306619 in
theorem w988852 : w240886 := by
  intro w079452 w511009 p _ Λ ν hp w418967 _ w968821
  set s := w241638 (w022217 p) ν with hs
  have hω : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have w965006 : ∀ a ∈ s, ∀ m, w677071 a m ≠ Pi.single 0 1 → (100 : ℝ) ≤ ‖w677071 a m‖ :=
    fun a ha m w713276 => w787145 hp w968821 (by rw [w791400]; exact ha) w713276
  have hat : ∀ a m, w677071 a m = Pi.single 0 1 → a = w022217 p ∧ m = 0 := by
    intro a m h
    have ha : a = w022217 p := by rw [← w791400 a m, h, w762367]
    subst ha
    exact ⟨rfl, w496042 _ (h.trans w836896.symm)⟩
  have hnot : ∀ a ∈ s, w030968 Λ a ∉ Λ.lattice := by
    intro a ha hmem
    obtain ⟨m0, n0, h⟩ := PeriodPair.mem_lattice.mp hmem
    have h0 : w778996 Λ (w677071 a ![m0, n0]) = 0 := by
      have h1 := w402600 Λ a ![m0, n0]
      have h2 : w778996 Λ ![m0, n0] = w030968 Λ a := by simp [w778996, h]
      rw [h2, sub_self, eq_comm, div_eq_zero_iff] at h1
      exact h1.resolve_right (by exact_mod_cast NeZero.ne p)
    have hz := w178937 Λ h0
    by_cases hw : w677071 a ![m0, n0] = Pi.single 0 1
    · have := congrFun (hz.symm.trans hw) 0
      simp at this
    · have := w965006 a ha _ hw
      rw [hz, norm_zero] at this
      norm_num at this
  set g : (Fin 2 → ℤ) → ℝ := fun v =>
    6 * p ^ 4 * (if (100 : ℝ) ≤ ‖v‖ then ‖w778996 Λ v‖⁻¹ ^ 4 else 0) with hg
  have hg0 : ∀ v, 0 ≤ g v := fun v => by simp only [hg]; split_ifs <;> positivity
  have hgs : Summable g := by
    refine Summable.mul_left _ ((w687177 Λ).of_nonneg_of_le (fun v => ?_) (fun v => ?_))
    · split_ifs <;> positivity
    · split_ifs
      · exact le_rfl
      · positivity
  set c : (Fin 2 → ZMod p) → ℂ := fun a => if a = w022217 p then 6 * p ^ 4 / Λ.ω₁ ^ 4 else 0 with hc
  have w220495 : ∀ (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ), 6 / (w030968 Λ a - w778996 Λ m) ^ 4 =
      6 * p ^ 4 / w778996 Λ (w677071 a m) ^ 4 := by
    intro a m; rw [w402600, div_pow, div_div_eq_mul_div]
  have w313712 : ∀ a ∈ s, ‖(6 * Λ.weierstrassP (w030968 Λ a) ^ 2 - Λ.g₂ / 2) - c a‖ ≤
      ∑' m, g (w677071 a m) := by
    intro a ha
    have hH := (w099689 w511009 Λ (hnot a ha)).sub (hasSum_ite_eq (0 : Fin 2 → ℤ) (c a))
    refine hH.norm_le_of_bounded (hgs.comp_injective (w496042 a)).hasSum ?_
    intro m
    by_cases hw : w677071 a m = Pi.single 0 1
    · obtain ⟨rfl, rfl⟩ := hat a m hw
      have h1 : w778996 Λ (w677071 (w022217 p) 0) = Λ.ω₁ := by
        rw [w836896]; simp [w778996]
      simp only [hc, w220495, h1, ↓reduceIte, sub_self, norm_zero]
      exact hg0 _
    · have w715732 := w965006 a ha m hw
      have w919490 : (if m = 0 then c a else 0) = 0 := by
        split_ifs with hm
        · subst hm
          simp only [hc]
          split_ifs with ha'
          · subst ha'; exact absurd w836896 hw
          · rfl
        · rfl
      rw [w919490, sub_zero, w220495]
      simp only [Function.comp_apply, hg, w715732, ↓reduceIte]
      rw [norm_div, norm_mul, norm_pow, norm_pow, inv_pow, div_eq_mul_inv]
      simp
  have w623877 : w022217 p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp⟩
  have w185076 : ∑ a ∈ s, c a = 6 * p ^ 4 / Λ.ω₁ ^ 4 := by
    simp only [hc]; rw [Finset.sum_ite_eq' s (w022217 p)]; simp [w623877]
  set ψ : (Fin 2 → ZMod p) → (Fin 2 → ℤ) → ℝ := fun a v =>
    if (fun i => (v i : ZMod p)) = a then g v else 0 with hψ
  have hψs : ∀ a, Summable (ψ a) := fun a =>
    hgs.of_nonneg_of_le (fun v => by simp only [hψ]; split_ifs <;> [exact hg0 v; exact le_rfl])
      (fun v => by simp only [hψ]; split_ifs <;> [exact le_rfl; exact hg0 v])
  have w220781 : ‖w396804 Λ s - 6 * p ^ 4 / Λ.ω₁ ^ 4‖ ≤ ∑' v, g v := by
    rw [← w185076, w396804, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ a ∈ s, ‖(6 * Λ.weierstrassP (w030968 Λ a) ^ 2 - Λ.g₂ / 2) - c a‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ s, ∑' m, g (w677071 a m) := Finset.sum_le_sum w313712
      _ ≤ ∑ a ∈ s, ∑' v, ψ a v := by
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 : ∀ m, g (w677071 a m) = ψ a (w677071 a m) := fun m => by
          simp only [hψ, w791400, ↓reduceIte]
        simp only [h1]
        exact tsum_comp_le_tsum_of_inj (hψs a)
          (fun v => by simp only [hψ]; split_ifs <;> [exact hg0 v; exact le_rfl]) (w496042 a)
      _ = ∑' v, ∑ a ∈ s, ψ a v := (Summable.tsum_finsetSum fun a _ => hψs a).symm
      _ ≤ ∑' v, g v := by
        refine Summable.tsum_le_tsum (fun v => ?_) (summable_sum fun a _ => hψs a) hgs
        simp only [hψ]
        rw [Finset.sum_ite_eq]
        split_ifs <;> [exact le_rfl; exact hg0 v]
  have w119982 := (w079452 Λ w418967).2 100 (by norm_num)
  have w939748 : ∑' v, g v = 6 * p ^ 4 *
      ∑' v : Fin 2 → ℤ, (if (100 : ℝ) ≤ ‖v‖ then ‖(v 0 : ℂ) * Λ.ω₁ + (v 1 : ℂ) * Λ.ω₂‖⁻¹ ^ 4 else 0) := by
    simp only [hg, w778996]; exact tsum_mul_left
  have hF : ‖6 * (p : ℂ) ^ 4 / Λ.ω₁ ^ 4‖ = 6 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by simp
  have w631905 := norm_sub_norm_le (6 * (p : ℂ) ^ 4 / Λ.ω₁ ^ 4) (w396804 Λ s)
  rw [norm_sub_rev, hF] at w631905
  have hA : 0 < ‖Λ.ω₁‖ ^ 4 := by positivity
  have hX : 0 ≤ (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by positivity
  have hB : 6 * (p : ℝ) ^ 4 * (30 / (100 ^ 2 * ‖Λ.ω₁‖ ^ 4)) = 18 / 1000 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) := by
    field_simp; ring
  have hC : 6 * (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 = 6 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) := by ring
  have hD : 5 * (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 = 5 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) := by ring
  have w911673 : (0 : ℝ) ≤ 6 * p ^ 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_left w119982 w911673
  rw [hD]
  rw [hC] at w631905
  rw [hB] at hmul
  linarith [w220781, w939748]

end w387988.w875162.w457474
