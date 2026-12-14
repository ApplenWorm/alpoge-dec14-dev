module
public import P.M26446

@[expose] public section

namespace w387988

namespace w775941

open Filter Topology

noncomputable def v198511 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

lemma w696389 : Meromorphic (v198511 W L) := by
  unfold v198511
  fun_prop

lemma w636088 {z : ℂ} (hz : z ∉ L.lattice) : AnalyticAt ℂ (v198511 W L) z := by
  have h₁ := L.analyticOnNhd_derivWeierstrassP z hz
  have h₂ := L.analyticOnNhd_weierstrassP z hz
  unfold v198511
  fun_prop

lemma w188898 : meromorphicOrderAt (v198511 W L) 0 = -3 := by
  have hP : meromorphicOrderAt L.weierstrassP 0 = -2 := L.order_weierstrassP 0 (zero_mem _)
  have hP' : meromorphicOrderAt L.derivWeierstrassP 0 = ((-3 : ℤ) : WithTop ℤ) := by
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv (by norm_num) (by rw [hP]; norm_num)
  have hA : (-2 : WithTop ℤ) ≤ meromorphicOrderAt ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP) 0 := by
    classical
    rw [meromorphicOrderAt_smul (by fun_prop) (by fun_prop), meromorphicOrderAt_const, hP]
    split_ifs <;> simp
  have hB : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) 0 :=
    analyticAt_const.meromorphicOrderAt_nonneg
  have w220781 : ((-3 : ℤ) : WithTop ℤ) < meromorphicOrderAt
      ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP + fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) 0 := by
    refine lt_of_lt_of_le ?_ (meromorphicOrderAt_add (by fun_prop) (by fun_prop))
    have h₃₂ : ((-3 : ℤ) : WithTop ℤ) < -2 := WithTop.coe_lt_coe.2 (by norm_num : (-3 : ℤ) < -2)
    have w379992 : (-2 : WithTop ℤ) ≤ 0 := WithTop.coe_le_coe.2 (by norm_num : (-2 : ℤ) ≤ 0)
    exact lt_of_lt_of_le h₃₂ (le_min hA (w379992.trans hB))
  have hsplit : v198511 W L = L.derivWeierstrassP +
      ((fun _ : ℂ ↦ -W.a₁) • L.weierstrassP + fun _ : ℂ ↦ W.a₁ * (W.b₂ / 12) - W.a₃) := by
    ext z
    simp only [v198511, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [hsplit, meromorphicOrderAt_add_eq_left_of_lt (by fun_prop) (hP' ▸ w220781), hP']
  rfl

lemma w213613 {z : ℂ} (hz : z ∉ L.lattice) :
    w093789 W L z = ((-2 : ℂ) • (v198511 W L)⁻¹) z := by
  simp [w093789, hz, v198511, div_eq_mul_inv]

lemma w774300 (x : ℂ) : w093789 W L =ᶠ[𝓝[≠] x] (-2 : ℂ) • (v198511 W L)⁻¹ := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds x)] with z hzx hz
  exact w213613 W L fun h ↦ hz ⟨h, hzx⟩

lemma w328602 : Meromorphic (w093789 W L) := fun x ↦
  ((w696389 W L x).inv.const_smul (-2 : ℂ)).congr (w774300 W L x).symm

lemma w978784 (x : ℂ) :
    meromorphicOrderAt (w093789 W L) x = -meromorphicOrderAt (v198511 W L) x := by
  rw [meromorphicOrderAt_congr (w774300 W L x),
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by norm_num), meromorphicOrderAt_inv]

lemma w812724 {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    w093789 W L (z + l) = w093789 W L z := by
  have h₁ : L.weierstrassP (z + l) = L.weierstrassP z := L.weierstrassP_add_coe z ⟨l, hl⟩
  have h₂ : L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
    L.derivWeierstrassP_add_coe z ⟨l, hl⟩
  have h₃ : z + l ∈ L.lattice ↔ z ∈ L.lattice := Submodule.add_mem_iff_left (p := L.lattice) hl
  by_cases hz : z ∈ L.lattice
  · simp [w093789, hz, h₃.2 hz]
  · simp [w093789, hz, mt h₃.1 hz, h₁, h₂]

lemma w015218 (x : ℂ) : meromorphicOrderAt (v198511 W L) x ≠ ⊤ :=
  MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    ((w696389 W L).meromorphicOn (s := Set.univ)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ x)
    (by rw [w188898]; exact WithTop.coe_ne_top)

lemma w794148 {l : ℂ} (hl : l ∉ L.lattice) :
    {z | w093789 W L (z + l) = w093789 W L z}.Countable := by
  have hf := w328602 W L
  have w926604 : Meromorphic (w093789 W L ∘ (· + l) - w093789 W L) :=
    (Meromorphic.meromorphic_comp_add_const_iff_meromorphic.2 hf).sub hf
  have h₀ : meromorphicOrderAt (w093789 W L ∘ (· + l) - w093789 W L) 0 ≠ ⊤ := by
    intro htop
    have heq : w093789 W L ∘ (· + l) =ᶠ[𝓝[≠] 0] w093789 W L := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.1 htop] with z hz
      simpa [sub_eq_zero] using hz
    have h₁ := meromorphicOrderAt_congr heq
    rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add,
      w978784, w978784, w188898] at h₁
    have hnn := (w636088 W L hl).meromorphicOrderAt_nonneg
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (w015218 W L l)
    rw [← hn] at h₁ hnn
    have h₂ : -n = (3 : ℤ) := by
      apply WithTop.coe_injective
      change -(n : WithTop ℤ) = ((3 : ℤ) : WithTop ℤ)
      rw [h₁]
      norm_num
    have h₃ : (0 : ℤ) ≤ n := by exact_mod_cast hnn
    omega
  have w264725 : ∀ u ∈ Set.univ, meromorphicOrderAt (w093789 W L ∘ (· + l) - w093789 W L) u ≠ ⊤ :=
    fun u _ ↦ MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (w926604.meromorphicOn (s := Set.univ)) isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ u) h₀
  have w875786 := MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
    (w926604.meromorphicOn (s := Set.univ)) w264725
  have w725415 := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin
      (s := {z | (w093789 W L ∘ (· + l) - w093789 W L) z = 0}) (U := Set.univ)
      w875786)
  simpa [sub_eq_zero] using w725415

end w775941

theorem w188388 : w775941 := fun W L ↦
  ⟨w775941.w328602 W L, fun _ hl z ↦ w775941.w812724 W L hl z,
    fun _ hl ↦ w775941.w794148 W L hl⟩

end w387988
