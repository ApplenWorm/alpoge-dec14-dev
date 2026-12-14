import Mathlib
import P.M98554

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w402317

open Filter Topology

noncomputable section


theorem w773329 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  refine (Set.countable_range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂)).mono ?_
  intro x hx
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hx
  exact ⟨(m, n), h⟩

theorem w209864 {S : Set ℂ} (hS : S.Countable) : IsPreconnected Sᶜ :=
  (hS.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected

theorem w188204 {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (w608906 : F p ≠ 0) {x : ℂ} (hx : x ∈ O) :
    ∀ᶠ z in 𝓝[≠] x, F z ≠ 0 := by
  rcases (hF x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx h hp) w608906
  · exact h

theorem w017556 {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (w608906 : F p ≠ 0) :
    {z | z ∈ O ∧ F z = 0}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h := w188204 hc hF hp w608906 hx.1
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz w023101
  by_contra w713276
  exact hz w713276 w023101.2

theorem w296394 (L : PeriodPair) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z) (z w : ℂ) : g z = g w :=
  hg.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice _
    hg.continuous fun z l hl => hp z l hl).isBounded z w

theorem w400776 (L : PeriodPair) {l₀ : ℂ} (h : l₀ ∈ L.lattice) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept l₀ z + (1 / (z - l₀) ^ 2 - 1 / l₀ ^ 2) :=
  (L.weierstrassPExcept_add ⟨l₀, h⟩ z).symm

theorem w888891 (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.weierstrassP L (z + l) = PeriodPair.weierstrassP L z :=
  L.weierstrassP_add_coe z ⟨l, hl⟩

theorem w278638 (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.derivWeierstrassP L (z + l) = PeriodPair.derivWeierstrassP L z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

theorem w870985 (L : PeriodPair) (x0 : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0 := by
  classical
  by_contra hcon
  push Not at hcon
  set g : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else (PeriodPair.weierstrassP L z - x0)⁻¹
    with w799495
  have hdiff : Differentiable ℂ g := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have hQ : AnalyticAt ℂ (L.weierstrassPExcept z) z := L.analyticAt_weierstrassPExcept z
      have hA : AnalyticAt ℂ (fun u => (u - z) ^ 2 /
          (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0))) z := by
        apply AnalyticAt.div (by fun_prop) (by fun_prop)
        simp
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z] with u hu
      by_cases w769121 : u = z
      · subst w769121; simp [w799495, hz]
      · have w625572 : u ∉ L.lattice := fun h => hu ⟨h, w769121⟩
        have hsub : u - z ≠ 0 := sub_ne_zero.mpr w769121
        have hrel : PeriodPair.weierstrassP L u - x0 =
            (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0)) / (u - z) ^ 2 := by
          rw [w400776 L hz u]
          field_simp
          ring
        simp only [w799495, w625572, if_false]
        rw [hrel, inv_div]
    · have hA : AnalyticAt ℂ (fun u => (PeriodPair.weierstrassP L u - x0)⁻¹) z :=
        ((L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const).inv
          (sub_ne_zero.mpr (hcon z hz))
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
      have hu' : u ∉ L.lattice := hu
      simp [w799495, hu']
  have hper : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z := by
    intro z l hl
    have hmem : z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl
    simp only [w799495, hmem, w888891 L z hl]
  have h1 := w296394 L hdiff hper (L.ω₁ / 2) 0
  have hn : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  simp only [w799495, hn, if_false, Submodule.zero_mem, if_true] at h1
  exact inv_ne_zero (sub_ne_zero.mpr (hcon _ hn)) h1


theorem w390780 (L : PeriodPair) {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) :
    ¬ (PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] G) := by
  intro h
  have h1 := L.order_weierstrassP 0 (Submodule.zero_mem _)
  rw [meromorphicOrderAt_congr h] at h1
  have h2 := hG.meromorphicOrderAt_nonneg
  rw [h1] at h2
  have h3 : ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ) := by simpa using h2
  exact absurd (WithTop.coe_le_coe.mp h3) (by norm_num)

theorem w130993 (L : PeriodPair) : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz hz'
  exact fun h => hz' ⟨h, hz⟩

theorem w538844 (L : PeriodPair) (a : ℂ) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.weierstrassP L p ≠ a := by
  by_contra h
  push Not at h
  apply w390780 L (analyticAt_const (v := a))
  filter_upwards [w130993 L] with z hz
  exact h z hz

theorem w840316 (L : PeriodPair) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L p ≠ 0 := by
  by_contra h
  push Not at h
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := w209864 (w773329 L)
  have hd : DifferentiableOn ℂ (PeriodPair.weierstrassP L) (L.lattice : Set ℂ)ᶜ :=
    L.differentiableOn_weierstrassP
  have hd' : Set.EqOn (deriv (PeriodPair.weierstrassP L)) 0 (L.lattice : Set ℂ)ᶜ := by
    intro z hz
    rw [PeriodPair.deriv_weierstrassP]
    exact h z hz
  obtain ⟨p, hp, w713276⟩ := w538844 L (PeriodPair.weierstrassP L (L.ω₁ / 2))
  exact w713276 (hO.is_const_of_deriv_eq_zero hc hd hd' hp L.ω₁_div_two_notMem_lattice)

theorem w351660 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at this

theorem w754394 (L : PeriodPair) {v : ℂ} (w573381 : v ∉ L.lattice) :
    (fun z => PeriodPair.derivWeierstrassP L z ^ 2) =ᶠ[𝓝 v]
      (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 - L.g₂ * PeriodPair.weierstrassP L z - L.g₃) := by
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds w573381] with z hz
  exact L.derivWeierstrassP_sq z hz

theorem w944523 (L : PeriodPair) {u : ℂ} (hu : u ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2) u := by
  have hA : AnalyticAt ℂ (PeriodPair.derivWeierstrassP L) u :=
    L.analyticOnNhd_derivWeierstrassP u hu
  suffices hs : deriv (PeriodPair.derivWeierstrassP L) u =
      6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2 by
    rw [← hs]; exact hA.differentiableAt.hasDerivAt
  have key : ∀ v, v ∉ L.lattice → PeriodPair.derivWeierstrassP L v ≠ 0 →
      deriv (PeriodPair.derivWeierstrassP L) v =
        6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2 := by
    intro v w573381 w713276
    have hD := (L.analyticOnNhd_derivWeierstrassP v w573381).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun z => PeriodPair.derivWeierstrassP L z ^ 2)
        (2 * PeriodPair.derivWeierstrassP L v * deriv (PeriodPair.derivWeierstrassP L) v) v := by
      exact (hD.fun_pow 2).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 -
          L.g₂ * PeriodPair.weierstrassP L z - L.g₃)
        ((12 * PeriodPair.weierstrassP L v ^ 2 - L.g₂) * PeriodPair.derivWeierstrassP L v) v := by
      have hP := w351660 L w573381
      exact ((((hP.fun_pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃).congr_deriv
        (by norm_num; ring)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (w754394 L w573381))
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero w713276)
    linear_combination h3
  obtain ⟨p, hp, hpne⟩ := w840316 L
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := w209864 (w773329 L)
  have hiso := w188204 hc L.analyticOnNhd_derivWeierstrassP hp hpne hu
  have hcont : ContinuousAt (fun v => deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2)) u := by
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u := hA.deriv.continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u :=
      (L.analyticOnNhd_weierstrassP u hu).continuousAt
    exact h1.sub (((h2.pow 2).const_mul 6).sub continuousAt_const)
  have w000881 : ∀ᶠ v in 𝓝[≠] u, deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2) = 0 := by
    filter_upwards [hiso, mem_nhdsWithin_of_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds hu)] with v w573381 w772319
    rw [key v w772319 w573381, sub_self]
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {u}ᶜ))
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (w000881.mono fun v w573381 => w573381.symm))
  exact sub_eq_zero.mp this

theorem w535653 {O : Set ℂ} (hO : IsOpen O) {F : ℂ → ℂ} (hF : ContinuousOn F O) (b : ℂ) :
    IsOpen {z | z ∈ O ∧ F z ≠ b} :=
  hF.isOpen_inter_preimage hO isOpen_ne

theorem w601335 {V : Set ℂ} (h : Vᶜ.Countable) : IsPreconnected V := by
  simpa using w209864 h

theorem w877440 {V : Set ℂ} (h : Vᶜ.Countable) : V.Nonempty := by
  simpa using (h.dense_compl ℂ).nonempty

theorem w826813 (L : PeriodPair) {z l : ℂ} (hl : l ∈ L.lattice) :
    z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl

theorem w776324 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0
  simpa using this

theorem w363986 (L : PeriodPair) {m n : ℤ} (h : (m : ℂ) * L.ω₁ = n * L.ω₂) :
    m = 0 ∧ n = 0 := by
  have := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (-(n : ℝ)) (by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination h)
  refine ⟨by exact_mod_cast this.1, ?_⟩
  have h2 := this.2
  exact_mod_cast neg_eq_zero.mp h2

theorem w827270 (L : PeriodPair) {z₁ : ℂ} (hz₁ : z₁ ∉ L.lattice)
    (hd : PeriodPair.derivWeierstrassP L z₁ = 0) :
    12 * PeriodPair.weierstrassP L z₁ ^ 2 ≠ L.g₂ := by
  intro hg
  obtain ⟨a, ha⟩ : ∃ a, PeriodPair.weierstrassP L z₁ = a := ⟨_, rfl⟩
  rw [ha] at hg
  have w908484 := L.derivWeierstrassP_sq z₁ hz₁
  rw [hd, ha] at w908484
  have hg3 : L.g₃ = -8 * a ^ 3 := by linear_combination w908484 + a * hg
  have fac : ∀ z, z ∉ L.lattice → PeriodPair.derivWeierstrassP L z ^ 2 =
      4 * (PeriodPair.weierstrassP L z - a) ^ 2 * (PeriodPair.weierstrassP L z + 2 * a) := by
    intro z hz
    linear_combination L.derivWeierstrassP_sq z hz + PeriodPair.weierstrassP L z * hg - hg3
  set V : Set ℂ := {z | z ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L z ≠ 0 ∧
      PeriodPair.weierstrassP L z ≠ a} with hV
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := w209864 (w773329 L)
  have hVopen : IsOpen V := by
    have w594065 := w535653 hO L.differentiableOn_derivWeierstrassP.continuousOn 0
    have := w535653 w594065 (L.differentiableOn_weierstrassP.continuousOn.mono
      (fun z hz => hz.1)) a
    convert this using 1
    ext z
    simp [hV, and_assoc]
  have hVc : Vᶜ.Countable := by
    obtain ⟨p1, hp1, w630198⟩ := w840316 L
    obtain ⟨p2, hp2, w744485⟩ := w538844 L a
    have hA2 : AnalyticOnNhd ℂ (fun z => PeriodPair.weierstrassP L z - a)
        (L.lattice : Set ℂ)ᶜ := fun z hz => (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
    have c1 := w017556 hc L.analyticOnNhd_derivWeierstrassP hp1 w630198
    have c2 := w017556 hc hA2 hp2 (sub_ne_zero.mpr w744485)
    refine ((w773329 L).union (c1.union c2)).mono ?_
    intro z hz
    by_cases w811480 : z ∈ L.lattice
    · exact Or.inl w811480
    · right
      by_cases hD0 : PeriodPair.derivWeierstrassP L z = 0
      · exact Or.inl ⟨w811480, hD0⟩
      · right
        refine ⟨w811480, ?_⟩
        by_contra hPa
        exact hz ⟨w811480, hD0, fun e => hPa (sub_eq_zero.mpr e)⟩
  have w880742 : IsPreconnected V := w601335 hVc
  obtain ⟨p, hp⟩ := w877440 hVc
  have w831192 : ∀ z ∈ V, ∀ l ∈ L.lattice, z + l ∈ V := by
    intro z hz l hl
    refine ⟨fun e => hz.1 ((w826813 L hl).mp e), ?_, ?_⟩
    · rw [w278638 L z hl]; exact hz.2.1
    · rw [w888891 L z hl]; exact hz.2.2
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun z => PeriodPair.derivWeierstrassP L z /
      (2 * (PeriodPair.weierstrassP L z - a)) := ⟨_, rfl⟩
  have w964432 : ∀ z, ∀ l ∈ L.lattice, h (z + l) = h z := by
    intro z l hl
    rw [hh]
    simp only [w888891 L z hl, w278638 L z hl]
  have hsq : ∀ z ∈ V, h z ^ 2 = PeriodPair.weierstrassP L z + 2 * a := by
    intro z hz
    have w713276 : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    rw [hh, div_pow, fac z hz.1]
    field_simp
    ring
  have w197245 : ∀ z ∈ V, HasDerivAt h (PeriodPair.weierstrassP L z - a) z := by
    intro z hz
    have w713276 : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    have hne2 : 2 * (PeriodPair.weierstrassP L z - a) ≠ 0 := mul_ne_zero two_ne_zero w713276
    have h1 := (w944523 L hz.1).div (((w351660 L hz.1).sub_const a).const_mul 2) hne2
    rw [hh]
    refine h1.congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 2 hne2)]
    linear_combination (-2) * fac z hz.1 + (PeriodPair.weierstrassP L z - a) * hg
  by_cases ha0 : a = 0
  · have hG : ∀ z ∈ V, HasDerivAt (fun z => (h z)⁻¹ + z) 0 z := by
      intro z hz
      have w713276 : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
      have w827268 : h z ≠ 0 := by
        rw [hh]; exact div_ne_zero hz.2.1 (mul_ne_zero two_ne_zero w713276)
      have hP0 : PeriodPair.weierstrassP L z ≠ 0 := by
        have := hz.2.2; rwa [ha0] at this
      have h1 := ((w197245 z hz).inv w827268).add (hasDerivAt_id' z)
      refine h1.congr_deriv ?_
      rw [hsq z hz, ha0, sub_zero, mul_zero, add_zero, neg_div, div_self hP0]
      ring
    have w376493 : DifferentiableOn ℂ (fun z => (h z)⁻¹ + z) V :=
      fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
    have w579418 : Set.EqOn (deriv (fun z => (h z)⁻¹ + z)) 0 V := fun z hz => (hG z hz).deriv
    have hp1 : p + L.ω₁ ∈ V := w831192 p hp L.ω₁ L.ω₁_mem_lattice
    have e := hVopen.is_const_of_deriv_eq_zero w880742 w376493 w579418 hp1 hp
    simp only [w964432 p L.ω₁ L.ω₁_mem_lattice] at e
    exact w776324 L (by linear_combination e)
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (3 * a) two_pos
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply ha0
      linear_combination -hs / 3
    have hwit : ∀ z ∈ V, ∀ t : ℂ, t ^ 2 = s ^ 2 → h z = t → False := by
      intro z hz t ht e
      have e2 := hsq z hz
      rw [e, ht] at e2
      exact hz.2.2 (by linear_combination -e2 + hs)
    have w764751 : ∀ z ∈ V, HasDerivAt h (h z ^ 2 - s ^ 2) z := by
      intro z hz
      refine (w197245 z hz).congr_deriv ?_
      rw [hsq z hz, hs]
      ring
    have hq : ∀ z ∈ V, HasDerivAt
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) 0 z := by
      intro z hz
      have w713276 : h z + s ≠ 0 := fun e =>
        hwit z hz (-s) (by ring) (by linear_combination e)
      have h1 := (((w764751 z hz).sub_const s).div ((w764751 z hz).add_const s) w713276).mul
        (((hasDerivAt_id' z).const_mul (-(2 * s))).cexp)
      refine h1.congr_deriv ?_
      simp only [Pi.div_apply]
      field_simp
      ring
    have w376493 : DifferentiableOn ℂ
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) V :=
      fun z hz => (hq z hz).differentiableAt.differentiableWithinAt
    have w579418 : Set.EqOn
        (deriv (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z))) 0 V :=
      fun z hz => (hq z hz).deriv
    have key : ∀ l ∈ L.lattice, Complex.exp (-(2 * s) * l) = 1 := by
      intro l hl
      have w618899 : p + l ∈ V := w831192 p hp l hl
      have e := hVopen.is_const_of_deriv_eq_zero w880742 w376493 w579418 w618899 hp
      simp only [w964432 p l hl] at e
      have w190203 : (h p - s) / (h p + s) ≠ 0 :=
        div_ne_zero (fun e' => hwit p hp s rfl (by linear_combination e'))
          (fun e' => hwit p hp (-s) (by ring) (by linear_combination e'))
      rw [mul_add, Complex.exp_add] at e
      have w694113 : (h p - s) / (h p + s) * Complex.exp (-(2 * s) * p) *
          (Complex.exp (-(2 * s) * l) - 1) = 0 := by linear_combination e
      rcases mul_eq_zero.mp w694113 with w033666 | w033666
      · exact absurd w033666 (mul_ne_zero w190203 (Complex.exp_ne_zero _))
      · exact sub_eq_zero.mp w033666
    obtain ⟨n1, hn1⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₁_mem_lattice)
    obtain ⟨w570428, hn2⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₂_mem_lattice)
    have h2s : -(2 * s) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hs0)
    have hrel : (w570428 : ℂ) * L.ω₁ = n1 * L.ω₂ := by
      have w574061 : -(2 * s) * ((w570428 : ℂ) * L.ω₁ - n1 * L.ω₂) = 0 := by
        linear_combination (w570428 : ℂ) * hn1 - (n1 : ℂ) * hn2
      linear_combination (mul_eq_zero.mp w574061).resolve_left h2s
    obtain ⟨_, w784579⟩ := w363986 L hrel
    have w727708 : -(2 * s) * L.ω₁ = 0 := by rw [hn1, w784579]; simp
    rcases mul_eq_zero.mp w727708 with w586233 | w586233
    · exact h2s w586233
    · exact w776324 L w586233

theorem w679171 (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    (w733392.w556726.U.w745393 L c).toAffine.Nonsingular (w733392.w556726.U.w229205 L c z) (w733392.w556726.U.w904413 L z) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  have w908484 := L.derivWeierstrassP_sq z hz
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    simp only [w733392.w556726.U.w745393, w733392.w556726.U.w229205, w733392.w556726.U.w904413]
    linear_combination (1 / 4) * w908484
  · by_cases hd : PeriodPair.derivWeierstrassP L z = 0
    · left
      have hns := w827270 L hz hd
      intro e
      apply hns
      simp only [w733392.w556726.U.w745393, w733392.w556726.U.w229205, w733392.w556726.U.w904413] at e
      linear_combination -4 * e
    · right
      intro e
      apply hd
      simp only [w733392.w556726.U.w745393, w733392.w556726.U.w229205, w733392.w556726.U.w904413] at e
      linear_combination e

theorem w033038 (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) z = .some _ _ (w679171 L c hz) := by
  unfold w733392.w556726.U.w582343
  rw [dif_pos ⟨hz, w679171 L c hz⟩]

theorem w754576 (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∈ L.lattice) :
    w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) z = 0 := by
  unfold w733392.w556726.U.w582343
  rw [dif_neg (fun h => h.1 hz)]

theorem w006370 (L : PeriodPair) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  rw [w400776 L (Submodule.zero_mem _) z]
  simp

theorem w690776 (L : PeriodPair) (z : ℂ) :
    PeriodPair.derivWeierstrassP L z = L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 := by
  have h : L.derivWeierstrassPExcept 0 z = PeriodPair.derivWeierstrassP L z + 2 / (z - 0) ^ 3 :=
    L.derivWeierstrassPExcept_def ⟨0, Submodule.zero_mem _⟩ z
  rw [sub_zero] at h
  linear_combination -h

theorem w954705 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.weierstrassP L (w - t))
      (-PeriodPair.derivWeierstrassP L (w - z)) z := by
  have h1 := (w351660 L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

theorem w830173 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.derivWeierstrassP L (w - t))
      (-(6 * PeriodPair.weierstrassP L (w - z) ^ 2 - L.g₂ / 2)) z := by
  have h1 := (w944523 L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

def w207298 (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∉ L.lattice ∧ w - z ∉ L.lattice ∧
    PeriodPair.weierstrassP L z ≠ PeriodPair.weierstrassP L (w - z)}

def w162387 (L : PeriodPair) (w z : ℂ) : ℂ :=
  (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
    (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)))

theorem w040990 (L : PeriodPair) (w : ℂ) : {z : ℂ | w - z ∈ L.lattice}.Countable := by
  refine ((w773329 L).image (fun l => w - l)).mono ?_
  intro z hz
  exact ⟨w - z, hz, by ring⟩

theorem w179347 (L : PeriodPair) (w : ℂ) :
    IsOpen {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := by
  have h1 : IsOpen {z : ℂ | z ∉ L.lattice} := L.isClosed_lattice.isOpen_compl
  have h2 : IsOpen {z : ℂ | w - z ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_const.sub continuous_id)
  exact h1.inter h2

theorem w832395 (L : PeriodPair) (w : ℂ) :
    ({z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice})ᶜ.Countable := by
  refine ((w773329 L).union (w040990 L w)).mono ?_
  intro z hz
  by_cases h : z ∈ L.lattice
  · exact Or.inl h
  · right
    by_contra h'
    exact hz ⟨h, h'⟩

theorem w706687 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.weierstrassP L (w - t)) z :=
  (L.analyticOnNhd_weierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem w897926 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.derivWeierstrassP L (w - t)) z :=
  (L.analyticOnNhd_derivWeierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem w236266 (L : PeriodPair) (w : ℂ) : IsOpen (w207298 L w) := by
  have hF : ContinuousOn
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := fun z hz =>
    ((L.analyticOnNhd_weierstrassP z hz.1).continuousAt.sub
      (w706687 L hz.2).continuousAt).continuousWithinAt
  have := w535653 (w179347 L w) hF 0
  convert this using 1
  ext z
  simp [w207298, sub_eq_zero, and_assoc]

theorem w729453 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (w207298 L w)ᶜ.Countable := by
  have hpc : IsPreconnected {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    w601335 (w832395 L w)
  have hA : AnalyticOnNhd ℂ
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    fun z hz => (L.analyticOnNhd_weierstrassP z hz.1).sub (w706687 L hz.2)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have hwit : ∃ p ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice},
      PeriodPair.weierstrassP L p - PeriodPair.weierstrassP L (w - p) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply w390780 L (w706687 L hw0)
    have w000881 : ∀ᶠ t in 𝓝 (0:ℂ), w - t ∉ L.lattice :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds hw0)
    filter_upwards [w130993 L, mem_nhdsWithin_of_mem_nhds w000881] with t w038255 w342257
    exact sub_eq_zero.mp (hcon t ⟨w038255, w342257⟩)
  obtain ⟨p, hp, hpne⟩ := hwit
  have c1 := w017556 hpc hA hp hpne
  refine ((w832395 L w).union c1).mono ?_
  intro z hz
  by_cases h : z ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice}
  · right
    refine ⟨h, ?_⟩
    by_contra h'
    exact hz ⟨h.1, h.2, fun e => h' (sub_eq_zero.mpr e)⟩
  · exact Or.inl h

theorem w593972 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (𝓝[w207298 L w] (0:ℂ)).NeBot := by
  have hd : Dense (w207298 L w) := by simpa using (w729453 L hw).dense_compl ℂ
  exact mem_closure_iff_nhdsWithin_neBot.mp (hd.closure_eq ▸ Set.mem_univ _)

theorem w272347 (L : PeriodPair) (w : ℂ) : 𝓝[w207298 L w] (0:ℂ) ≤ 𝓝[≠] 0 :=
  nhdsWithin_mono _ (fun z hz h => hz.1 (by rw [Set.mem_singleton_iff.mp h]; exact Submodule.zero_mem _))

theorem w255478 (L : PeriodPair) {w z : ℂ} (hz : z ∈ w207298 L w) :
    HasDerivAt (w162387 L w) (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) z := by
  have w713276 : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hne2 := mul_ne_zero (two_ne_zero (α := ℂ)) w713276
  have h1 := ((w944523 L hz.1).sub (w830173 L hz.2.1)).div
    (((w351660 L hz.1).sub (w954705 L hz.2.1)).const_mul 2) hne2
  have e1 := L.derivWeierstrassP_sq z hz.1
  have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
  show HasDerivAt (fun t => (PeriodPair.derivWeierstrassP L t - PeriodPair.derivWeierstrassP L (w - t)) /
    (2 * (PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L (w - t)))) _ z
  refine h1.congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [div_eq_iff (pow_ne_zero 2 hne2)]
  linear_combination -2 * e1 + 2 * e2

theorem w131886 (L : PeriodPair) {w z : ℂ} (hz : z ∈ w207298 L w) :
    2 * w162387 L w z * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) =
      PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z) := by
  have w713276 : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  unfold w162387
  calc _ = (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) *
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) := by ring
    _ = _ := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero w713276)

theorem w904022 (z m q r p2 d2 w495851 w094225 : ℂ) (w333658 : z ≠ 0) (w713276 : w495851 - p2 ≠ 0)
    (hPz : w495851 = q + 1 / z ^ 2) (hDz : w094225 = r - 2 / z ^ 3) (hl : 2 * m * (w495851 - p2) = w094225 - d2) :
    1 + z ^ 2 * (q - p2) ≠ 0 ∧
      m = -1 / z + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) := by
  have hP2 : z ^ 2 * w495851 = z ^ 2 * q + 1 := by
    rw [hPz, mul_add, mul_one_div_cancel (pow_ne_zero 2 w333658)]
  have w453659 : z ^ 3 * w094225 = z ^ 3 * r - 2 := by
    rw [hDz, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 3 w333658)]
  have w714195 : 1 + z ^ 2 * (q - p2) = z ^ 2 * (w495851 - p2) := by linear_combination -hP2
  have hden : 1 + z ^ 2 * (q - p2) ≠ 0 := by
    rw [w714195]; exact mul_ne_zero (pow_ne_zero 2 w333658) w713276
  refine ⟨hden, ?_⟩
  have key : m * (z * (1 + z ^ 2 * (q - p2))) =
      -(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2) := by
    linear_combination (z ^ 3 / 2) * hl - (m * z) * hP2 + (1 / 2) * w453659
  have hm' : m = (-(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2)) /
      (z * (1 + z ^ 2 * (q - p2))) := by
    rw [eq_div_iff (mul_ne_zero w333658 hden)]; exact key
  rw [hm']
  field_simp
  try ring

theorem w232599 (c z m q r p2 d2 w495851 w094225 : ℂ) (w333658 : z ≠ 0) (w713276 : w495851 - p2 ≠ 0)
    (hPz : w495851 = q + 1 / z ^ 2) (hDz : w094225 = r - 2 / z ^ 3) (hl : 2 * m * (w495851 - p2) = w094225 - d2) :
    m ^ 2 - c - (w495851 - c / 3) - (p2 - c / 3) =
      -2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) +
        z ^ 2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) ^ 2 - c -
          (q - c / 3) - (p2 - c / 3) := by
  obtain ⟨hden, hm⟩ := w904022 z m q r p2 d2 w495851 w094225 w333658 w713276 hPz hDz hl
  rw [hm, hPz]
  field_simp
  ring

theorem w819723 (c z m q r p2 d2 w495851 w094225 w353565 : ℂ) (w333658 : z ≠ 0) (w713276 : w495851 - p2 ≠ 0)
    (hPz : w495851 = q + 1 / z ^ 2) (hDz : w094225 = r - 2 / z ^ 3) (hl : 2 * m * (w495851 - p2) = w094225 - d2) :
    -(w094225 / 2 + m * ((w353565 - c / 3) - (w495851 - c / 3))) =
      -(r / 2 + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) * (w353565 - q) -
        ((w353565 - p2) / z + z * (w353565 - q) * (q - p2) + (r - d2) / 2) / (1 + z ^ 2 * (q - p2))) := by
  obtain ⟨hden, hm⟩ := w904022 z m q r p2 d2 w495851 w094225 w333658 w713276 hPz hDz hl
  rw [hm, hPz, hDz]
  field_simp
  ring

theorem w647917 {F : ℂ → ℂ} {s : Set ℂ} (h : ContinuousAt F 0) :
    Tendsto F (𝓝[s] 0) (𝓝 (F 0)) :=
  h.tendsto.mono_left nhdsWithin_le_nhds

theorem w246740 (L : PeriodPair) {w : ℂ} (hw0 : w - 0 ∉ L.lattice) :
    ContinuousAt (fun t => (t * L.derivWeierstrassPExcept 0 t / 2 + L.weierstrassPExcept 0 t -
      t * PeriodPair.derivWeierstrassP L (w - t) / 2 - PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) 0 := by
  have w894379 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have w797648 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (w706687 L hw0).continuousAt
  have w058356 := (w897926 L hw0).continuousAt
  have w567160 : (1 : ℂ) + id 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  exact (((((continuousAt_id.mul w797648).div_const 2).add w894379).sub
    ((continuousAt_id.mul w058356).div_const 2)).sub hPc).div
    (continuousAt_const.add ((continuousAt_id.pow 2).mul (w894379.sub hPc))) w567160

theorem w355563 (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ w207298 L w, w162387 L w z ^ 2 - c - (PeriodPair.weierstrassP L z - c / 3) -
      (PeriodPair.weierstrassP L (w - z) - c / 3) = PeriodPair.weierstrassP L w - c / 3 := by
  obtain ⟨X, hX⟩ : ∃ X : ℂ → ℂ, X = fun t => w162387 L w t ^ 2 - c -
      (PeriodPair.weierstrassP L t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have w660390 : ∀ z ∈ w207298 L w, HasDerivAt X 0 z := by
    intro z hz
    have h1 := ((((w255478 L hz).fun_pow 2).sub_const c).sub
      ((w351660 L hz.1).sub_const (c / 3))).sub
        ((w954705 L hz.2.1).sub_const (c / 3))
    rw [hX]
    refine h1.congr_deriv ?_
    have hl := w131886 L hz
    norm_num
    linear_combination hl
  obtain ⟨K, hK⟩ := (w236266 L w).exists_is_const_of_deriv_eq_zero
    (w601335 (w729453 L hw))
    (fun z hz => (w660390 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (w660390 z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have w894379 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hPc := (w706687 L hw0).continuousAt
  obtain ⟨nu, w247376⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have w511958 : ContinuousAt nu 0 := by rw [w247376]; exact w246740 L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -2 * nu t + t ^ 2 * nu t ^ 2 - c -
      (L.weierstrassPExcept 0 t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have w131366 : ContinuousAt E 0 := by
    rw [hE]
    exact ((((continuousAt_const.mul w511958).add ((continuousAt_id.pow 2).mul (w511958.pow 2))).sub
      continuousAt_const).sub (w894379.sub continuousAt_const)).sub (hPc.sub continuousAt_const)
  have w076856 : E 0 = PeriodPair.weierstrassP L w - c / 3 := by
    rw [hE, w247376]
    simp
    try ring
  have w669738 : ∀ z ∈ w207298 L w, X z = E z := by
    intro z hz
    have w333658 : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hX, hE, w247376]
    exact w232599 c z (w162387 L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z) w333658
      (sub_ne_zero.mpr hz.2.2) (w006370 L z) (w690776 L z) (w131886 L hz)
  have := w593972 L hw
  have h1 : Tendsto E (𝓝[w207298 L w] 0) (𝓝 (E 0)) := w647917 w131366
  have h2 : Tendsto E (𝓝[w207298 L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← w669738 z hz, hK z hz])
  have w284176 : K = PeriodPair.weierstrassP L w - c / 3 := by rw [tendsto_nhds_unique h2 h1, w076856]
  intro z hz
  have := hK z hz
  rw [hX] at this
  exact this.trans w284176

theorem w977446 (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ w207298 L w, -(PeriodPair.derivWeierstrassP L z / 2 + w162387 L w z *
      ((PeriodPair.weierstrassP L w - c / 3) - (PeriodPair.weierstrassP L z - c / 3))) =
        PeriodPair.derivWeierstrassP L w / 2 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ → ℂ, Y = fun t => -(PeriodPair.derivWeierstrassP L t / 2 +
      w162387 L w t * ((PeriodPair.weierstrassP L w - c / 3) -
        (PeriodPair.weierstrassP L t - c / 3))) := ⟨_, rfl⟩
  have w948063 : ∀ z ∈ w207298 L w, HasDerivAt Y 0 z := by
    intro z hz
    have h1 := (((w944523 L hz.1).div_const 2).add ((w255478 L hz).mul
      ((hasDerivAt_const z (PeriodPair.weierstrassP L w - c / 3)).sub
        ((w351660 L hz.1).sub_const (c / 3))))).neg
    rw [hY]
    refine h1.congr_deriv ?_
    have hl := w131886 L hz
    have w221785 := w355563 L c hw z hz
    have e1 := L.derivWeierstrassP_sq z hz.1
    have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
    have w713276 : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
      sub_ne_zero.mpr hz.2.2
    simp only [Pi.sub_apply]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) w713276)
    linear_combination (-(2 * w162387 L w z * (PeriodPair.weierstrassP L z -
      PeriodPair.weierstrassP L (w - z)) - PeriodPair.derivWeierstrassP L z -
        PeriodPair.derivWeierstrassP L (w - z))) * hl + e1 - e2 +
      4 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) ^ 2 * w221785
  obtain ⟨K, hK⟩ := (w236266 L w).exists_is_const_of_deriv_eq_zero
    (w601335 (w729453 L hw))
    (fun z hz => (w948063 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (w948063 z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have w894379 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have w797648 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (w706687 L hw0).continuousAt
  have w058356 := (w897926 L hw0).continuousAt
  obtain ⟨nu, w247376⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have w511958 : ContinuousAt nu 0 := by rw [w247376]; exact w246740 L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -(L.derivWeierstrassPExcept 0 t / 2 +
      t * nu t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) -
      ((PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t +
        t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) *
          (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)) +
        (L.derivWeierstrassPExcept 0 t - PeriodPair.derivWeierstrassP L (w - t)) / 2) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) := ⟨_, rfl⟩
  have w676859 : ∀ z ∈ w207298 L w, Y z = E z := by
    intro z hz
    have w333658 : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hY, hE, w247376]
    exact w819723 c z (w162387 L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z)
      (PeriodPair.weierstrassP L w) w333658
      (sub_ne_zero.mpr hz.2.2) (w006370 L z) (w690776 L z) (w131886 L hz)
  have := w593972 L hw
  have hg0 := w954705 L (w := w) (z := 0) hw0
  have w721173 := (hasDerivAt_iff_tendsto_slope_zero.mp hg0).neg
  have hS : Tendsto (fun t => (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t)
      (𝓝[w207298 L w] 0) (𝓝 (PeriodPair.derivWeierstrassP L w)) := by
    have e : ∀ t : ℂ, -(t⁻¹ • (PeriodPair.weierstrassP L (w - (0 + t)) -
        PeriodPair.weierstrassP L (w - 0))) =
        (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t := by
      intro t
      simp only [smul_eq_mul, zero_add, sub_zero]
      ring
    have h3 := w721173.congr e
    rw [neg_neg, sub_zero] at h3
    exact h3.mono_left (w272347 L w)
  have tid : Tendsto (fun t : ℂ => t) (𝓝[w207298 L w] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have w182585 := w647917 (s := w207298 L w) w894379
  have w678029 := w647917 (s := w207298 L w) w797648
  have w801325 := w647917 (s := w207298 L w) hPc
  have w757562 := w647917 (s := w207298 L w) w058356
  have w482155 := w647917 (s := w207298 L w) w511958
  have w714283 : Tendsto (fun _ : ℂ => PeriodPair.weierstrassP L w) (𝓝[w207298 L w] 0)
      (𝓝 (PeriodPair.weierstrassP L w)) := tendsto_const_nhds
  have w896267 := (tendsto_const_nhds (x := (1 : ℂ))).add ((tid.pow 2).mul (w182585.sub w801325))
  have w567160 : (1 : ℂ) + 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  have hlim := ((((w678029.div_const 2).add ((tid.mul w482155).mul (w714283.sub w182585))).sub
    (((hS.add ((tid.mul (w714283.sub w182585)).mul (w182585.sub w801325))).add ((w678029.sub w757562).div_const 2)).div
      w896267 w567160))).neg
  have h2 : Tendsto E (𝓝[w207298 L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← w676859 z hz, hK z hz])
  rw [hE] at h2
  have w573381 := tendsto_nhds_unique h2 hlim
  have w284176 : K = PeriodPair.derivWeierstrassP L w / 2 := by
    rw [w573381]
    simp
    try ring
  intro z hz
  have := hK z hz
  rw [hY] at this
  exact this.trans w284176

theorem w277752 {S : Set ℂ} (h : S.Countable) : ∃ t, t ∉ S := by
  obtain ⟨t, ht⟩ := w877440 (V := Sᶜ) (by simpa using h)
  exact ⟨t, ht⟩

theorem w464621 {W : WeierstrassCurve ℂ} {x y x' y' : ℂ} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = .some x' y' h' := by
  subst hx
  subst hy
  rfl

theorem w194407 (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) {z : ℂ}
    (hz : z ∈ w207298 L w) :
    w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) z + w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) (w - z) =
      w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) w := by
  have hX := w355563 L c hw z hz
  have hY := w977446 L c hw z hz
  rw [w033038 L c hz.1, w033038 L c hz.2.1, w033038 L c hw]
  have w713276 : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hx : w733392.w556726.U.w229205 L c z ≠ w733392.w556726.U.w229205 L c (w - z) := by
    simp only [w733392.w556726.U.w229205]
    intro e
    exact w713276 (by linear_combination e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have w721173 : (w733392.w556726.U.w745393 L c).toAffine.slope (w733392.w556726.U.w229205 L c z) (w733392.w556726.U.w229205 L c (w - z))
      (w733392.w556726.U.w904413 L z) (w733392.w556726.U.w904413 L (w - z)) = w162387 L w z := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hx' : w733392.w556726.U.w229205 L c z - w733392.w556726.U.w229205 L c (w - z) ≠ 0 := sub_ne_zero.mpr hx
    unfold w162387
    rw [div_eq_div_iff hx' (mul_ne_zero two_ne_zero w713276)]
    simp only [w733392.w556726.U.w229205, w733392.w556726.U.w904413]
    ring
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  rw [w721173]
  refine ⟨?_, ?_⟩
  · simp only [WeierstrassCurve.Affine.addX, w733392.w556726.U.w745393, w733392.w556726.U.w229205]
    linear_combination hX
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, w733392.w556726.U.w745393,
      w733392.w556726.U.w229205, w733392.w556726.U.w904413]
    linear_combination hY - w162387 L w z * hX

theorem w326433 (L : PeriodPair) (c z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) (z + l) =
      w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) z := by
  by_cases hz : z ∈ L.lattice
  · rw [w754576 L c hz, w754576 L c (L.lattice.add_mem hz hl)]
  · have w147078 : z + l ∉ L.lattice := fun h => hz ((w826813 L hl).mp h)
    rw [w033038 L c hz, w033038 L c w147078]
    simp only [w733392.w556726.U.w229205, w733392.w556726.U.w904413, w888891 L z hl, w278638 L z hl]

theorem w249049 (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) (-z) =
      -w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) z := by
  have hnz : -z ∉ L.lattice := fun h => hz (by simpa using L.lattice.neg_mem h)
  rw [w033038 L c hnz, w033038 L c hz, WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, w733392.w556726.U.w229205, w733392.w556726.U.w904413,
    WeierstrassCurve.Affine.negY, w733392.w556726.U.w745393, PeriodPair.weierstrassP_neg,
    PeriodPair.derivWeierstrassP_neg]
  refine ⟨trivial, ?_⟩
  ring

theorem w979725 (L : PeriodPair) (c w z : ℂ) (hw : w ∉ L.lattice) :
    w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) z + w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) (w - z) =
      w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) w := by
  by_cases hz : z ∈ L.lattice
  · rw [w754576 L c hz, zero_add, sub_eq_add_neg, w326433 L c w (L.lattice.neg_mem hz)]
  by_cases hwz : w - z ∈ L.lattice
  · rw [w754576 L c hwz, add_zero]
    have e : z = w + -(w - z) := by ring
    rw [e, w326433 L c w (L.lattice.neg_mem hwz)]
  have w971503 := w729453 L hwz
  have w608937 : {t : ℂ | z + t ∈ L.lattice}.Countable := by
    refine ((w773329 L).image (fun l => l - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  have w236901 : {t : ℂ | t ∈ (L.lattice : Set ℂ)ᶜ ∧
      PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L z = 0}.Countable := by
    obtain ⟨p, hp, hpne⟩ := w538844 L (PeriodPair.weierstrassP L z)
    exact w017556 (w209864 (w773329 L))
      (fun t ht => (L.analyticOnNhd_weierstrassP t ht).sub analyticAt_const) hp
      (sub_ne_zero.mpr hpne)
  have w101995 : {t : ℂ | z + t ∈ (w207298 L w)ᶜ}.Countable := by
    refine ((w729453 L hw).image (fun u => u - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  obtain ⟨t, ht⟩ := w277752
    (((w971503.union (w773329 L)).union (w608937.union w236901)).union w101995)
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, not_not, Set.mem_ofPred_eq,
    SetLike.mem_coe] at ht
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ht
  have g1 := w194407 L c hwz h1
  have g2 : z ∈ w207298 L (z + t) := by
    refine ⟨hz, ?_, ?_⟩
    · rw [show z + t - z = t by ring]; exact h2
    · rw [show z + t - z = t by ring]
      intro e
      exact h4 ⟨h2, sub_eq_zero.mpr e.symm⟩
  have w731638 := w194407 L c hw h5
  have w969539 := w194407 L c h3 g2
  rw [show z + t - z = t by ring] at w969539
  rw [show w - (z + t) = w - z - t by ring] at w731638
  rw [← g1, ← add_assoc, w969539, w731638]

theorem w529325 (L : PeriodPair) (c a b : ℂ) :
    w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) (a + b) =
      w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) a + w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) b := by
  by_cases hab : a + b ∈ L.lattice
  · rw [w754576 L c hab]
    by_cases ha : a ∈ L.lattice
    · have hb : b ∈ L.lattice := by
        have := L.lattice.sub_mem hab ha
        rwa [add_sub_cancel_left] at this
      rw [w754576 L c ha, w754576 L c hb, add_zero]
    · have hb : b = -a + (a + b) := by ring
      rw [hb, w326433 L c (-a) hab,     w249049 L c ha, add_neg_cancel]
  · have := w979725 L c (a + b) a hab
    rw [show a + b - a = b by ring] at this
    exact this.symm

theorem w828346 (L : PeriodPair) (c z : ℂ) :
    w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c) z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h => ?_, w754576 L c⟩
  by_contra hz
  rw [w033038 L c hz] at h
  exact WeierstrassCurve.Affine.Point.some_ne_zero _ h

theorem w584912 (L : PeriodPair) (c : ℂ) :
    Function.Surjective (w733392.w556726.U.w582343 L c (w733392.w556726.U.w745393 L c)) := by
  intro P0
  rcases P0 with _ | ⟨x0, w253539, h0⟩
  · exact ⟨0, w754576 L c (Submodule.zero_mem _)⟩
  · obtain ⟨z, hz, hPz⟩ := w870985 L (x0 + c / 3)
    have hx : w733392.w556726.U.w229205 L c z = x0 := by simp [w733392.w556726.U.w229205, hPz]
    have e1 := (w679171 L c hz).1
    have e0 := h0.1
    rw [WeierstrassCurve.Affine.equation_iff'] at e1 e0
    rw [hx] at e1
    simp only [w733392.w556726.U.w745393] at e1 e0
    have hy : (w733392.w556726.U.w904413 L z - w253539) * (w733392.w556726.U.w904413 L z + w253539) = 0 := by
      linear_combination e1 - e0
    rcases mul_eq_zero.mp hy with h | h
    · refine ⟨z, ?_⟩
      rw [w033038 L c hz]
      exact w464621 hx (sub_eq_zero.mp h)
    · refine ⟨-z, ?_⟩
      rw [w249049 L c hz, w033038 L c hz, WeierstrassCurve.Affine.Point.neg_some]
      refine w464621 hx ?_
      simp only [WeierstrassCurve.Affine.negY, w733392.w556726.U.w745393]
      linear_combination -h

theorem w249327 (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b)
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b) :
    a - b ∈ L.lattice := by
  have heq : w733392.w556726.U.w582343 L 0 (w733392.w556726.U.w745393 L 0) a =
      w733392.w556726.U.w582343 L 0 (w733392.w556726.U.w745393 L 0) b := by
    rw [w033038 L 0 ha, w033038 L 0 hb]
    simp only [w733392.w556726.U.w229205, w733392.w556726.U.w904413, hP, hD]
  have h1 := w529325 L 0 a (-b)
  rw [w249049 L 0 hb, ← heq, add_neg_cancel, ← sub_eq_add_neg] at h1
  exact (w828346 L 0 (a - b)).mp h1

end

end w733392.w556726.w402317

namespace w733392.w556726

theorem w498592 : w733392.w556726.U.w679041 := fun L a b ha hb hP hD =>
  w402317.w249327 L a b ha hb hP hD

theorem w573251 : w733392.w556726.U.w131264 := fun L c w z hw => w402317.w979725 L c w z hw

theorem w866689 : w733392.w556726.U.w989226 := fun L c a b => w402317.w529325 L c a b

theorem w527329 : w733392.w556726.U.w036511 := fun L x0 => w402317.w870985 L x0

theorem w926505 : w733392.w556726.U.w851666 := fun L c =>
  ⟨w402317.w529325 L c, w402317.w828346 L c, w402317.w584912 L c⟩

end w733392.w556726
