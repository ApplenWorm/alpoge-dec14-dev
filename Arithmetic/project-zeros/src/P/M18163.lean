module

public import P.M51632
public import P.M56586
public import P.M29016
public import P.M24581
public import P.M15532

@[expose] public section

namespace w920300.w930170.w695588

open NumberField IsDedekindDomain Filter Topology

theorem w453067 {z : ℂ} (hz : ‖z‖ = 1) (w795422 : 1 ≤ z.re) : z = 1 := by
  have h1 : z.re = 1 := le_antisymm ((Complex.re_le_norm z).trans hz.le) w795422
  have h2 : z.im = 0 := by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply, h1] at h
    have : z.im * z.im = 0 := by linarith
    exact mul_self_eq_zero.mp this
  exact Complex.ext (by simp [h1]) (by simp [h2])

theorem w060309 {G : Type*} [Group G] [Finite G] (ψ : G →* ℂˣ) (g : G) :
    ‖(ψ g : ℂ)‖ = 1 := by
  have h : (ψ g : ℂ) ^ orderOf g = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h (orderOf_pos g).ne'

variable {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]

theorem w061557 (φ : Gal(M/F) → ℂ) {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ g, ‖φ g‖ ≤ C)
    (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) : ‖w008144 φ v j‖ ≤ C := by
  unfold w008144
  by_cases hfin : (w856676 (L := M) v j).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin]
    rcases Nat.eq_zero_or_pos hfin.toFinset.card with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero, norm_zero]
      exact hC
    · rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hpos)]
      calc ‖∑ x ∈ hfin.toFinset, φ x.2‖ ≤ ∑ x ∈ hfin.toFinset, ‖φ x.2‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ hfin.toFinset, C := Finset.sum_le_sum fun x _ => hφ x.2
        _ = C * hfin.toFinset.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [Set.Infinite.ncard hfin, Nat.cast_zero, div_zero, norm_zero]
    exact hC

variable [IsGalois F M]

theorem w436338 (ψ : Gal(M/F) →* ℂˣ) (c : w043154 F) (hc : w838591 ψ c) (hP : c.v137734)
    (v : HeightOneSpectrum (𝓞 F)) (w573381 : IsCoprime v.asIdeal c.modulus) (j : ℕ) (hj : 1 ≤ j) :
    ∀ x ∈ w856676 (L := M) v j, ψ x.2 = 1 := by
  have hloc := v335278.w845956 ψ c hc v j hj
  rw [hP v.asIdeal v.ne_bot w573381, one_pow] at hloc
  simp only [w008144] at hloc
  have hn : (w856676 (L := M) v j).ncard ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, div_zero] at hloc
    exact zero_ne_one hloc
  have hfin : (w856676 (L := M) v j).Finite := Set.finite_of_ncard_ne_zero hn
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin] at hloc
  have hcard : (hfin.toFinset.card : ℂ) ≠ 0 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact_mod_cast hn
  have hsum : ∑ x ∈ hfin.toFinset, (ψ x.2 : ℂ) = ∑ x ∈ hfin.toFinset, (1 : ℂ) := by
    rw [Finset.sum_const, nsmul_one]
    exact (div_eq_one_iff_eq hcard).mp hloc
  have w795422 : ∑ x ∈ hfin.toFinset, (ψ x.2 : ℂ).re = ∑ x ∈ hfin.toFinset, (1 : ℝ) := by
    have h := congrArg Complex.re hsum
    simpa [Complex.re_sum] using h
  have hle : ∀ x ∈ hfin.toFinset, (ψ x.2 : ℂ).re ≤ 1 := fun x _ =>
    (Complex.re_le_norm _).trans (w060309 ψ x.2).le
  intro x hx
  have h1 := (Finset.sum_eq_sum_iff_of_le hle).mp w795422 x (hfin.mem_toFinset.mpr hx)
  exact Units.val_eq_one.mp (w453067 (w060309 ψ x.2) h1.ge)

open scoped Classical in
noncomputable def w316019 (H : Subgroup Gal(M/F)) (g : Gal(M/F)) : ℂ :=
  (if g ∈ H then (H.index : ℂ) else 0) - H.index

theorem w551880 (H : Subgroup Gal(M/F)) (g : Gal(M/F)) : ‖w316019 H g‖ ≤ H.index := by
  unfold w316019
  split_ifs <;> simp

theorem w935080 (c : w043154 F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ IsCoprime v.asIdeal c.modulus}.Finite := by
  refine (Ideal.finite_factors c.w980209).subset fun v w573381 => ?_
  simp only [Set.mem_setOf_eq] at w573381 ⊢
  rw [Ideal.isCoprime_iff_sup_eq] at w573381
  rw [Ideal.dvd_iff_le]
  exact le_sup_right.trans (v.isMaximal.eq_of_le w573381 le_sup_left).symm.le

theorem w411799 (v : HeightOneSpectrum (𝓞 F)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isMaximal.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

theorem w594887 (ψ : Gal(M/F) →* ℂˣ) (c : w043154 F) (hc : w838591 ψ c)
    (hP : c.v137734) (v : HeightOneSpectrum (𝓞 F)) (w573381 : IsCoprime v.asIdeal c.modulus)
    (j : ℕ) (hj : 1 ≤ j) : w008144 (w316019 ψ.ker) v j = 0 := by
  unfold w008144
  rw [finsum_mem_eq_zero_of_forall_eq_zero fun x hx => by
    simp [w316019, MonoidHom.mem_ker.mpr (w436338 ψ c hc hP v w573381 j hj x hx)], zero_div]

theorem w630942 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(((j : ℂ) + 1) * s))‖ ≤ (1 / 2 : ℝ) ^ j := by
  have hN : (2:ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast w411799 v
  have w128625 : (0:ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by linarith
  have ha : (j:ℝ) ≤ ((j:ℝ) + 1) * s.re := by nlinarith
  have ha0 : 0 ≤ ((j:ℝ) + 1) * s.re := by nlinarith
  rw [show (Ideal.absNorm v.asIdeal : ℂ) = ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos w128625]
  have w795422 : (-(((j : ℂ) + 1) * s)).re = -(((j:ℝ) + 1) * s.re) := by simp
  rw [w795422, Real.rpow_neg w128625.le]
  calc ((Ideal.absNorm v.asIdeal : ℝ) ^ (((j:ℝ) + 1) * s.re))⁻¹ ≤ ((2:ℝ) ^ (j:ℝ))⁻¹ := by
        apply inv_anti₀ (by positivity)
        calc (2:ℝ) ^ (j:ℝ) ≤ (2:ℝ) ^ (((j:ℝ) + 1) * s.re) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) hN ha0
    _ = (1 / 2 : ℝ) ^ j := by rw [Real.rpow_natCast, one_div, inv_pow]

theorem v983619 (ψ : Gal(M/F) →* ℂˣ) (c : w043154 F) (hc : w838591 ψ c)
    (hP : c.v137734) : ∃ C : ℝ, ∀ s : ℂ, 1 < s.re → ‖w258296 (w316019 ψ.ker) s‖ ≤ C := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      S = (w935080 c).toFinset := ⟨_, rfl⟩
  have hf : Summable fun v : HeightOneSpectrum (𝓞 F) => if v ∈ S then (ψ.ker.index : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := S) fun v w573381 => if_neg w573381
  have hb : Summable fun vj : HeightOneSpectrum (𝓞 F) × ℕ =>
      (if vj.1 ∈ S then (ψ.ker.index : ℝ) else 0) * (1 / 2 : ℝ) ^ vj.2 :=
    Summable.mul_of_nonneg (f := fun v : HeightOneSpectrum (𝓞 F) =>
        if v ∈ S then (ψ.ker.index : ℝ) else 0) (g := fun j : ℕ => (1 / 2 : ℝ) ^ j)
      hf summable_geometric_two
      (fun v => by
        show 0 ≤ (if v ∈ S then (ψ.ker.index : ℝ) else 0)
        split_ifs
        · exact Nat.cast_nonneg _
        · exact le_rfl) fun j => by positivity
  refine ⟨∑' vj : HeightOneSpectrum (𝓞 F) × ℕ,
    (if vj.1 ∈ S then (ψ.ker.index : ℝ) else 0) * (1 / 2 : ℝ) ^ vj.2, fun s hs => ?_⟩
  have hle : ∀ vj : HeightOneSpectrum (𝓞 F) × ℕ, ‖w365565 (w316019 ψ.ker) s vj‖ ≤
      (if vj.1 ∈ S then (ψ.ker.index : ℝ) else 0) * (1 / 2 : ℝ) ^ vj.2 := by
    rintro ⟨v, j⟩
    simp only [w365565]
    by_cases w573381 : v ∈ S
    · have h1 : ‖w008144 (w316019 ψ.ker) v (j + 1)‖ ≤ ψ.ker.index :=
        w061557 _ (Nat.cast_nonneg _) (w551880 _) v (j + 1)
      have h3 : 1 ≤ ‖(j : ℂ) + 1‖ := by
        rw [show ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        exact_mod_cast Nat.succ_pos j
      rw [if_pos w573381, norm_div, norm_mul]
      calc ‖w008144 (w316019 ψ.ker) v (j + 1)‖ *
            ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(((j : ℂ) + 1) * s))‖ / ‖(j : ℂ) + 1‖ ≤
          ‖w008144 (w316019 ψ.ker) v (j + 1)‖ *
            ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(((j : ℂ) + 1) * s))‖ :=
            div_le_self (by positivity) h3
        _ ≤ (ψ.ker.index : ℝ) * (1 / 2 : ℝ) ^ j :=
            mul_le_mul h1 (w630942 v j hs) (norm_nonneg _) (Nat.cast_nonneg _)
    · have hcop : IsCoprime v.asIdeal c.modulus := by
        by_contra hnc
        exact w573381 (hS ▸ (w935080 c).mem_toFinset.mpr hnc)
      rw [w594887 ψ c hc hP v hcop (j + 1) (by omega), zero_mul, zero_div,
        norm_zero]
      rw [if_neg w573381, zero_mul]
  have hsn : Summable fun vj => ‖w365565 (w316019 ψ.ker) s vj‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hb
  calc ‖w258296 (w316019 ψ.ker) s‖ = ‖∑' vj, w365565 (w316019 ψ.ker) s vj‖ := rfl
    _ ≤ ∑' vj, ‖w365565 (w316019 ψ.ker) s vj‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ _ := hsn.tsum_le_tsum hle hb

open scoped Classical in
theorem w403319 (H : Subgroup Gal(M/F)) {s : ℂ} (hs : 1 < s.re) :
    w258296 (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) s =
      (H.index : ℂ) * w258296 (fun _ : Gal(M/F) => (1 : ℂ)) s + w258296 (w316019 H) s := by
  have h := v335278.w178134 (K := F) (L := M) (Finset.univ : Finset (Fin 2))
    ![(H.index : ℂ), 1] ![fun _ => (1 : ℂ), w316019 H] hs
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    one_mul, mul_one] at h
  rw [← h]
  congr 1
  funext g
  unfold w316019
  ring

theorem w356505 (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K']
    (n : ℕ) {B : ℝ} (hB : 0 < B)
    (h : ∀ s : ℝ, 1 < s → s < 2 → B * ‖dedekindZeta K s‖ ^ n ≤ ‖dedekindZeta K' s‖) :
    n ≤ 1 := by
  by_contra hn
  push_neg at hn
  have hr : 0 < dedekindZeta_residue K := dedekindZeta_residue_pos K
  have hf := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
  have hg := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K').norm
  rw [Complex.norm_of_nonneg hr.le] at hf
  set r := dedekindZeta_residue K
  set R := ‖(dedekindZeta_residue K' : ℂ)‖ + 1
  have hR : 0 < R := by positivity
  set δ := B * (r / 2) ^ n / (2 * R)
  have hδ : 0 < δ := by positivity
  have e1 : ∀ᶠ s : ℝ in 𝓝[>] 1, r / 2 < ‖((s : ℂ) - 1) * dedekindZeta K s‖ :=
    hf.eventually (lt_mem_nhds (by linarith))
  have e2 : ∀ᶠ s : ℝ in 𝓝[>] 1, ‖((s : ℂ) - 1) * dedekindZeta K' s‖ < R :=
    hg.eventually (gt_mem_nhds (by linarith))
  have w694113 : ∀ᶠ s : ℝ in 𝓝[>] 1, s ∈ Set.Ioo 1 (1 + min δ 1) :=
    Ioo_mem_nhdsGT (by have := lt_min hδ one_pos; linarith)
  obtain ⟨s, h1, h2, h3⟩ := (e1.and (e2.and w694113)).exists
  obtain ⟨hs1, w344415⟩ := h3
  set t := s - 1
  have ht : 0 < t := by simp only [t]; linarith
  have htd : t < δ := by simp only [t]; linarith [min_le_left δ 1]
  have w038255 : t ≤ 1 := by simp only [t]; linarith [min_le_right δ 1]
  have hnorm : ∀ z : ℂ, ‖((s : ℂ) - 1) * z‖ = t * ‖z‖ := fun z => by
    rw [norm_mul, show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg ht.le]
  rw [hnorm] at h1 h2
  have hz := h s hs1 (by linarith [min_le_right δ 1])
  set a := ‖dedekindZeta K s‖
  set a' := ‖dedekindZeta K' s‖
  have hA : (r / 2) ^ n < t ^ n * a ^ n := by
    rw [← mul_pow]
    exact pow_lt_pow_left₀ h1 (by positivity) (by omega)
  have hB1 : B * (t ^ n * a ^ n) ≤ t ^ n * a' := by
    have := mul_le_mul_of_nonneg_left hz (pow_nonneg ht.le n)
    linarith
  have w147913 : t ^ n ≤ t * t := by
    rw [← sq]
    exact pow_le_pow_of_le_one ht.le w038255 hn
  have hC : t ^ n * a' ≤ t * (t * a') := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right w147913 (norm_nonneg _)
  have hD : t * (t * a') < t * R := mul_lt_mul_of_pos_left h2 ht
  have hE : t * R < δ * R := mul_lt_mul_of_pos_right htd hR
  have hF : δ * R = B * (r / 2) ^ n / 2 := by
    simp only [δ]
    field_simp
  have hG : B * (r / 2) ^ n < B * (t ^ n * a ^ n) := mul_lt_mul_of_pos_left hA hB
  have hpos : 0 < B * (r / 2) ^ n := by positivity
  linarith

end w920300.w930170.w695588

namespace w920300.w930170

open NumberField

theorem w168083 {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] [IsGalois F M] (ψ : Gal(M/F) →* ℂˣ) (c : w043154 F) (hc : w838591 ψ c)
    (hP : c.v137734) : ψ = 1 := by
  obtain ⟨C, hC⟩ := w695588.v983619 ψ c hc hP
  have hidx : ψ.ker.index ≤ 1 := by
    refine w695588.w356505 F (IntermediateField.fixedField ψ.ker) ψ.ker.index
      (Real.exp_pos (-C)) fun s hs1 _ => ?_
    have hs : 1 < (s : ℂ).re := by simpa using hs1
    have w354342 : Real.exp (-C) ≤ ‖Complex.exp (w258296 (w695588.w316019 ψ.ker) s)‖ := by
      rw [Complex.norm_exp]
      have h1 := hC s hs
      have h2 := abs_le.mp (Complex.abs_re_le_norm (w258296 (w695588.w316019 ψ.ker) s))
      exact Real.exp_le_exp.mpr (by linarith [h2.1])
    rw [← w247078.w665573 ψ.ker hs, w695588.w403319 ψ.ker hs,
      Complex.exp_add, Complex.exp_nat_mul, v335278.w298242 (L := M) hs, norm_mul, norm_pow,
      mul_comm]
    exact mul_le_mul_of_nonneg_left w354342 (by positivity)
  have htop : ψ.ker = ⊤ := Subgroup.index_eq_one.mp
    (le_antisymm hidx (Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero_of_finite))
  refine MonoidHom.ext fun g => ?_
  have hg : g ∈ ψ.ker := by
    rw [htop]
    exact Subgroup.mem_top g
  simpa using MonoidHom.mem_ker.mp hg

end w920300.w930170
