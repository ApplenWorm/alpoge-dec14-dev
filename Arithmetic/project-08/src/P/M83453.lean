module
public import P.M22951
public import P.M47446

@[expose] public section

namespace w387988

open WeierstrassCurve PeriodPair Filter Topology

private lemma w617871 (α β t : ℂ) (hind : LinearIndependent ℝ ![α, β]) (p a b : ℤ)
    (hp : p ≠ 0) (w167635 : (p : ℂ) * t = a * α + b * β) (hb : IsCoprime b p) :
    ∃ γ : ℂ, LinearIndependent ℝ ![α, γ] ∧ ∀ z : ℂ,
      (∃ m n : ℤ, (m : ℂ) * α + n * γ = z) ↔
        ∃ j m n : ℤ, (m : ℂ) * α + n * β = z - j * t := by
  obtain ⟨u, v, huv⟩ := hb
  have huv' : (u : ℂ) * b + v * p = 1 := by exact_mod_cast huv
  refine ⟨u * t + v * β, ?_, fun z => ⟨?_, ?_⟩⟩
  · rw [LinearIndependent.pair_iff] at hind ⊢
    intro s r hsr
    simp only [Complex.real_smul] at hsr
    have h2 : (((p * s + r * u * a : ℝ)) : ℂ) * α + ((r : ℝ) : ℂ) * β = 0 := by
      have : (p : ℂ) * ((s : ℂ) * α + (r : ℂ) * (u * t + v * β)) = 0 := by rw [hsr, mul_zero]
      push_cast
      linear_combination this + (-(r : ℂ) * u) * w167635 + (-(r : ℂ) * β) * huv'
    have h3 := hind _ _ (by simpa only [Complex.real_smul] using h2)
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    obtain ⟨h4, h5⟩ := h3
    subst h5
    refine ⟨?_, rfl⟩
    simpa [hp'] using h4
  · rintro ⟨m, n, h⟩
    exact ⟨n * u, m, n * v, by push_cast; linear_combination h⟩
  · rintro ⟨j, m, n, h⟩
    refine ⟨m - n * u * a + j * a * v, n * p + j * b, ?_⟩
    push_cast
    linear_combination h + (n * u - j * v) * w167635 + (j * t + n * β) * huv'

theorem w742289 (Λ : PeriodPair) (t : ℂ) (p : ℕ) (hp : p.Prime)
    (w167635 : (p : ℂ) * t ∈ Λ.lattice) (ht : t ∉ Λ.lattice) :
    ∃ Λ' : PeriodPair, ∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice := by
  obtain ⟨a, b, hab⟩ := mem_lattice.mp w167635
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  have w357838 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have w575759 : ((p : ℤ) : ℂ) * t = a * Λ.ω₁ + b * Λ.ω₂ := by push_cast; exact hab.symm
  by_cases hb : (p : ℤ) ∣ b
  · have ha : ¬ (p : ℤ) ∣ a := by
      rintro ⟨a', rfl⟩
      obtain ⟨b', rfl⟩ := hb
      apply ht
      refine mem_lattice.mpr ⟨a', b', ?_⟩
      apply mul_left_cancel₀ w357838
      push_cast at hab ⊢
      linear_combination hab
    have hcop : IsCoprime a (p : ℤ) := ((hirr.coprime_iff_not_dvd).mpr ha).symm
    obtain ⟨γ, hind, hγ⟩ := w617871 Λ.ω₂ Λ.ω₁ t
      (LinearIndependent.pair_symm_iff.mp Λ.indep) p b a hp0 (by rw [w575759]; ring) hcop
    refine ⟨⟨γ, Λ.ω₂, LinearIndependent.pair_symm_iff.mp hind⟩, fun z => ?_⟩
    rw [mem_lattice]
    simp only [mem_lattice]
    constructor
    · rintro ⟨m, n, h⟩
      obtain ⟨j, m', n', h'⟩ := (hγ z).mp ⟨n, m, by rw [← h]; ring⟩
      exact ⟨j, n', m', by rw [← h']; ring⟩
    · rintro ⟨j, m, n, h⟩
      obtain ⟨m', n', h'⟩ := (hγ z).mpr ⟨j, n, m, by rw [← h]; ring⟩
      exact ⟨n', m', by rw [← h']; ring⟩
  · have hcop : IsCoprime b (p : ℤ) := ((hirr.coprime_iff_not_dvd).mpr hb).symm
    obtain ⟨γ, hind, hγ⟩ := w617871 Λ.ω₁ Λ.ω₂ t Λ.indep p a b hp0 w575759 hcop
    refine ⟨⟨Λ.ω₁, γ, hind⟩, fun z => ?_⟩
    rw [mem_lattice]
    simp only [mem_lattice]
    exact hγ z

private lemma w955904 (Λ Λ' : PeriodPair) (t : ℂ) (p : ℕ) (hp : 0 < p)
    (hmem : ∀ z, z ∈ Λ'.lattice ↔ ∃ j : ℤ, z - j * t ∈ Λ.lattice)
    (w472461 : ∀ j : ℤ, (j : ℂ) * t ∈ Λ.lattice ↔ (p : ℤ) ∣ j) (r : ℕ) (hr : 2 < r) :
    Λ'.G r = ∑ k ∈ Finset.range p, Λ.sumInvPow (k * t) r := by
  have w428092 : ∀ x : Fin p × Λ.lattice, (x.2 : ℂ) - ((x.1 : ℕ) : ℂ) * t ∈ Λ'.lattice := by
    intro x
    rw [hmem]
    exact ⟨-((x.1 : ℕ) : ℤ), by convert x.2.2 using 1; push_cast; ring⟩
  let e : Fin p × Λ.lattice → Λ'.lattice := fun x => ⟨_, w428092 x⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨k, l⟩ ⟨k', l'⟩ h
      have h' : (l : ℂ) - ((k : ℕ) : ℂ) * t = l' - ((k' : ℕ) : ℂ) * t := congrArg Subtype.val h
      have w672845 : (p : ℤ) ∣ ((k' : ℕ) : ℤ) - ((k : ℕ) : ℤ) := by
        rw [← w472461]
        have : (((((k' : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ)) : ℂ) * t = l' - l := by
          push_cast
          linear_combination h'
        rw [this]
        exact sub_mem l'.2 l.2
      have hk : k = k' := by
        have h0 := Int.eq_zero_of_abs_lt_dvd w672845 (by
          have := k.isLt
          have := k'.isLt
          rw [abs_lt]
          constructor <;> omega)
        ext
        omega
      subst hk
      have hl : l = l' := Subtype.ext (by simpa using h')
      rw [hl]
    · rintro ⟨z, hz⟩
      obtain ⟨j, hj⟩ := (hmem z).mp hz
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
      have hnn : 0 ≤ (-j) % (p : ℤ) := Int.emod_nonneg _ hp0
      have hlt : (-j) % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
      have hk : ((-j) % (p : ℤ)).toNat < p := by omega
      have hl : z + ((((-j) % (p : ℤ)).toNat : ℕ) : ℂ) * t ∈ Λ.lattice := by
        have hd : (p : ℤ) ∣ j + (-j) % (p : ℤ) := by
          rw [Int.emod_def]
          exact ⟨-((-j) / p), by ring⟩
        have h2 := (w472461 _).mpr hd
        have h3 : z + ((((-j) % (p : ℤ)).toNat : ℕ) : ℂ) * t =
            (z - j * t) + (((j + (-j) % (p : ℤ) : ℤ)) : ℂ) * t := by
          rw [show ((((-j) % (p : ℤ)).toNat : ℕ) : ℂ) = (((-j) % (p : ℤ) : ℤ) : ℂ) by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]]
          push_cast
          ring
        rw [h3]
        exact add_mem hj h2
      refine ⟨(⟨_, hk⟩, ⟨_, hl⟩), Subtype.ext ?_⟩
      simp [e]
  have h1 : HasSum (fun l : Λ'.lattice => ((l : ℂ) ^ r)⁻¹) (Λ'.G r) := by
    have := Λ'.hasSum_sumInvPow 0 hr
    simpa [sumInvPow_zero] using this
  have h2 : HasSum (fun x : Fin p × Λ.lattice => (((x.2 : ℂ) - ((x.1 : ℕ) : ℂ) * t) ^ r)⁻¹)
      (Λ'.G r) :=
    (Equiv.ofBijective e he).hasSum_iff.mpr h1
  have h3 := h2.prod_fiberwise (fun k => Λ.hasSum_sumInvPow (((k : ℕ) : ℂ) * t) hr)
  rw [h3.unique (hasSum_fintype _)]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => Λ.sumInvPow ((k : ℂ) * t) r) p

open Classical in
private lemma w727299 {K : Type} [Field K] (W : WeierstrassCurve K)
    (P : W.toAffine.Point) (h0 : P ≠ 0) (h2 : 2 • P ≠ 0) : w526547 W (P.xRep 0) ≠ 0 := by
  cases P with
  | zero => exact absurd rfl h0
  | some x y h =>
    intro hc
    apply h2
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, w526547, b₂, b₄, b₆] at hc
    have heq := (Affine.equation_iff x y).mp h.1
    have hsq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = 0 := by linear_combination hc + 4 * heq
    have hy : 2 * y + W.a₁ * x + W.a₃ = 0 := pow_eq_zero_iff two_ne_zero |>.mp hsq
    have hneg : -(Affine.Point.some x y h) = Affine.Point.some x y h := by
      rw [Affine.Point.neg_some]
      congr 1
      simp only [Affine.negY]
      linear_combination -hy
    rw [two_nsmul]
    nth_rewrite 1 [← hneg]
    exact neg_add_cancel _


private lemma w020799 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.toEquiv.symm.surjective.countable
  exact Set.countable_coe_iff.mp this

private lemma w258883 (L : PeriodPair) :
    ∃ w ∉ L.lattice, L.derivWeierstrassP w ≠ 0 := by
  by_contra! h
  have w573381 : ∀ x : ℂ, 4 * x ^ 3 - L.g₂ * x - L.g₃ = 0 := by
    intro x
    obtain ⟨w, hw, hwx⟩ := (w532041 L).1 x
    have := L.derivWeierstrassP_sq w hw
    rw [h w hw, hwx] at this
    linear_combination -this
  have w777271 : (24 : ℂ) = 0 := by linear_combination w573381 2 - 2 * w573381 1 + w573381 0
  norm_num at w777271

theorem w149655 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  set P := L.weierstrassP with w799076
  set D := L.derivWeierstrassP with w134855
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hP : ∀ w ∉ L.lattice, HasDerivAt P (D w) w := fun w hw ↦ by
    have := (L.differentiableOn_weierstrassP.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
    rwa [L.deriv_weierstrassP] at this
  have hD : ∀ w ∉ L.lattice, HasDerivAt D (deriv D w) w := fun w hw ↦
    (L.differentiableOn_derivWeierstrassP.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
  have hU : IsOpen ((L.lattice : Set ℂ)ᶜ ∩ D ⁻¹' {0}ᶜ) :=
    L.differentiableOn_derivWeierstrassP.continuousOn.isOpen_inter_preimage hopen
      isClosed_singleton.isOpen_compl
  have hA : ∀ w, w ∉ L.lattice → D w ≠ 0 → deriv D w = 6 * P w ^ 2 - L.g₂ / 2 := by
    intro w hw w959680
    have h1 : HasDerivAt (fun y ↦ D y ^ 2 - (4 * P y ^ 3 - L.g₂ * P y - L.g₃))
        (2 * D w * deriv D w - (4 * (3 * P w ^ 2 * D w) - L.g₂ * D w)) w := by
      refine (((hD w hw).pow 2).sub
        (((((hP w hw).pow 3).const_mul 4).sub ((hP w hw).const_mul L.g₂)).sub_const
          L.g₃)).congr_deriv ?_
      push_cast
      ring
    have h0 : HasDerivAt (fun y ↦ D y ^ 2 - (4 * P y ^ 3 - L.g₂ * P y - L.g₃)) 0 w := by
      apply (hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hw] with y hy
      rw [L.derivWeierstrassP_sq y hy, sub_self]
    have h2 := h1.unique h0
    have h3 : D w * (2 * deriv D w - 12 * P w ^ 2 + L.g₂) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h w959680
    · linear_combination h / 2
  obtain ⟨w₀, hw₀, hd₀⟩ := w258883 L
  have hf : AnalyticOnNhd ℂ (deriv D) (L.lattice : Set ℂ)ᶜ :=
    L.analyticOnNhd_derivWeierstrassP.deriv
  have hg : AnalyticOnNhd ℂ (fun w ↦ 6 * P w ^ 2 - L.g₂ / 2) (L.lattice : Set ℂ)ᶜ :=
    fun w hw ↦ (analyticAt_const.mul ((L.analyticOnNhd_weierstrassP w hw).pow 2)).sub
      analyticAt_const
  have hconn : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
      (w020799 L)).isPreconnected
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconn hw₀
    (by filter_upwards [hU.mem_nhds ⟨hw₀, hd₀⟩] with y hy using hA y hy.1 hy.2) hz

theorem w328079 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.sumInvPow z 4 = L.weierstrassP z ^ 2 - L.g₂ / 12 ∧
      L.sumInvPow z 6 =
        L.weierstrassP z ^ 3 - 3 * L.g₂ / 20 * L.weierstrassP z - L.g₃ / 10 := by
  set P := L.weierstrassP with w799076
  set D := L.derivWeierstrassP with w134855
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hP : ∀ w ∉ L.lattice, HasDerivAt P (D w) w := fun w hw ↦ by
    have := (L.differentiableOn_weierstrassP.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
    rwa [L.deriv_weierstrassP] at this
  have hD : ∀ w ∉ L.lattice, HasDerivAt D (deriv D w) w := fun w hw ↦
    (L.differentiableOn_derivWeierstrassP.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
  have hB : ∀ w, w ∉ L.lattice → deriv (deriv D) w = 12 * P w * D w := by
    intro w hw
    have w000881 : deriv D =ᶠ[𝓝 w] fun y ↦ 6 * P y ^ 2 - L.g₂ / 2 := by
      filter_upwards [hopen.mem_nhds hw] with y hy using w149655 L hy
    rw [w000881.deriv_eq]
    refine ((((hP w hw).pow 2).const_mul 6).sub_const (L.g₂ / 2)).deriv.trans ?_
    push_cast
    ring
  have w738015 : deriv (deriv D) =ᶠ[𝓝 z] fun y ↦ 12 * P y * D y := by
    filter_upwards [hopen.mem_nhds hz] with y hy using hB y hy
  have hC : deriv (deriv (deriv D)) z = 12 * D z * D z + 12 * P z * deriv D z := by
    rw [w738015.deriv_eq]
    exact (((hP z hz).const_mul 12).mul (hD z hz)).deriv
  have hE : L.derivWeierstrassPExcept z = D := L.derivWeierstrassPExcept_of_notMem z hz
  have h4 := L.iteratedDeriv_derivWeierstrassPExcept_self z (n := 0 + 1)
  have w911673 := L.iteratedDeriv_derivWeierstrassPExcept_self z (n := 0 + 1 + 1 + 1)
  rw [hE] at h4 w911673
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h4 w911673
  norm_num [Nat.factorial] at h4 w911673
  have hsq := L.derivWeierstrassP_sq z hz
  have w279884 := w149655 L hz
  constructor
  · linear_combination (w279884 - h4) / 6
  · linear_combination (hC - w911673 + 12 * hsq + 12 * P z * w279884) / 120

private lemma w423110 (L : PeriodPair) (z : ℂ) (p : ℕ) (hp : p.Prime)
    (hz : z ∉ L.lattice) (hpz : (p : ℂ) * z ∈ L.lattice) (j : ℤ) :
    (j : ℂ) * z ∈ L.lattice ↔ (p : ℤ) ∣ j := by
  constructor
  · intro hj
    by_contra hnd
    have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
    obtain ⟨u, v, huv⟩ := ((hirr.coprime_iff_not_dvd).mpr hnd).symm
    apply hz
    have h1 : (u : ℂ) * ((j : ℂ) * z) + (v : ℂ) * ((p : ℂ) * z) = z := by
      have : (u : ℂ) * j + v * p = 1 := by exact_mod_cast huv
      linear_combination z * this
    rw [← h1]
    exact add_mem (by rw [← zsmul_eq_mul]; exact zsmul_mem hj u)
      (by rw [← zsmul_eq_mul]; exact zsmul_mem hpz v)
  · rintro ⟨m, rfl⟩
    have : ((((p : ℤ) * m : ℤ)) : ℂ) * z = m • ((p : ℂ) * z) := by
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [this]
    exact zsmul_mem hpz m

private lemma w355007 (L : PeriodPair) (z : ℂ) (p : ℕ) (hp : p.Prime)
    (hz : z ∉ L.lattice) (hpz : (p : ℂ) * z ∈ L.lattice) :
    ∀ k ∈ Finset.Ico 1 p, ((k : ℕ) : ℂ) * z ∉ L.lattice := fun k hk hm ↦ by
  have := (w423110 L z p hp hz hpz k).mp (by exact_mod_cast hm)
  rw [Finset.mem_Ico] at hk
  have h2 : p ∣ k := by exact_mod_cast this
  exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)

private lemma w348907 (L L' : PeriodPair) (p : ℕ) (hp : p.Prime) (z : ℂ)
    (hz : z ∉ L.lattice) (hpz : (p : ℂ) * z ∈ L.lattice)
    (hL' : ∀ w, w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * z ∈ L.lattice) (r : ℕ) (hr : 2 < r) :
    L'.G r = L.G r + ∑ k ∈ Finset.Ico 1 p, L.sumInvPow (k * z) r := by
  rw [w955904 L L' z p hp.pos hL' (w423110 L z p hp hz hpz) r hr,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
  simp [sumInvPow_zero]

theorem w337092 (L L' : PeriodPair) (p : ℕ) (hp : p.Prime) (z : ℂ) (hz : z ∉ L.lattice)
    (hpz : (p : ℂ) * z ∈ L.lattice)
    (hL' : ∀ w, w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * z ∈ L.lattice) :
    L'.g₂ = L.g₂ + 60 * ∑ k ∈ Finset.Ico 1 p, (L.weierstrassP (k * z) ^ 2 - L.g₂ / 12) := by
  have e' : L'.g₂ = 60 * L'.G 4 := rfl
  have e : L.g₂ = 60 * L.G 4 := rfl
  have w666504 := w355007 L z p hp hz hpz
  rw [e', w348907 L L' p hp z hz hpz hL' 4 (by norm_num),
    Finset.sum_congr rfl fun k hk ↦ (w328079 L (w666504 k hk)).1]
  rw [e]
  ring

theorem w324628 (L L' : PeriodPair) (p : ℕ) (hp : p.Prime) (z : ℂ) (hz : z ∉ L.lattice)
    (hpz : (p : ℂ) * z ∈ L.lattice)
    (hL' : ∀ w, w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * z ∈ L.lattice) :
    L'.g₃ = L.g₃ + 140 * ∑ k ∈ Finset.Ico 1 p, (L.weierstrassP (k * z) ^ 3 -
      3 * L.g₂ / 20 * L.weierstrassP (k * z) - L.g₃ / 10) := by
  have e' : L'.g₃ = 140 * L'.G 6 := rfl
  have e : L.g₃ = 140 * L.G 6 := rfl
  have w666504 := w355007 L z p hp hz hpz
  rw [e', w348907 L L' p hp z hz hpz hL' 6 (by norm_num),
    Finset.sum_congr rfl fun k hk ↦ (w328079 L (w666504 k hk)).2]
  rw [e]
  ring

open Classical in
theorem w627688 (hD : w281037) (W : WeierstrassCurve ℂ)
    (L L' : PeriodPair) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hW : w266749 W L)
    (P : W.toAffine.Point) (hP : addOrderOf P = p) (z : ℂ) (hz : z ∉ L.lattice)
    (hpz : (p : ℂ) * z ∈ L.lattice)
    (hL' : ∀ w, w ∈ L'.lattice ↔ ∃ k : ℤ, w - k * z ∈ L.lattice)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • P).xRep 0 = L.weierstrassP (k * z) - W.b₂ / 12) :
    w213862 W p P = 1728 * L'.g₂ ^ 3 / (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2) := by
  obtain ⟨hg₂, hg₃⟩ := hW
  have w472461 := w423110 L z p hp hz hpz
  have hnd : ∀ k ∈ Finset.Ico 1 p, ¬ p ∣ k := fun k hk w672845 ↦ by
    rw [Finset.mem_Ico] at hk
    exact absurd (Nat.le_of_dvd (by omega) w672845) (by omega)
  have w666504 := w355007 L z p hp hz hpz
  have w117693 : ∀ k ∈ Finset.Ico 1 p, w526547 W ((k • P).xRep 0) =
      L.derivWeierstrassP (k * z) ^ 2 := by
    intro k hk
    rw [hx k hk, L.derivWeierstrassP_sq _ (w666504 k hk), hg₂, hg₃]
    simp only [w526547, c₄, c₆]
    ring
  have w197245 : ∀ k ∈ Finset.Ico 1 p, L.derivWeierstrassP (k * z) ≠ 0 := by
    intro k hk h0
    have w183632 : k • P ≠ 0 := by
      rw [ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, hP]
      exact hnd k hk
    have hne2 : 2 • k • P ≠ 0 := by
      rw [smul_smul, ne_eq, ← addOrderOf_dvd_iff_nsmul_eq_zero, hP]
      intro w672845
      rcases (Nat.Prime.dvd_mul hp).mp w672845 with h | h
      · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
      · exact hnd k hk h
    exact w727299 W _ w183632 hne2 (by rw [w117693 k hk, h0]; ring)
  have hG := w348907 L L' p hp z hz hpz hL' 4 (by norm_num)
  have hc₄ : W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • P).xRep 0 ^ 2 + W.b₂ * (k • P).xRep 0 + W.b₄) = 12 * L'.g₂ := by
    have hs : ∑ k ∈ Finset.Ico 1 p, (6 * (k • P).xRep 0 ^ 2 + W.b₂ * (k • P).xRep 0 + W.b₄) =
        6 * ∑ k ∈ Finset.Ico 1 p, L.sumInvPow (k * z) 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hx k hk, (w328079 L (w666504 k hk)).1, hg₂]
      simp only [c₄]
      ring
    rw [hs, PeriodPair.g₂, hG]
    have : 60 * L.G 4 = W.c₄ / 12 := hg₂
    linear_combination (-12) * this
  have w701094 : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = W.Δ := by
    rw [hg₂, hg₃]
    linear_combination (-1 / 1728 : ℂ) * W.c_relation
  have w333658 : z ≠ 0 := fun h ↦ hz (h ▸ zero_mem _)
  have hinj : Set.InjOn (fun k : ℕ ↦ (k : ℂ) * z) (Finset.Ico 1 p) := by
    intro k _ k' _ h
    exact_mod_cast mul_right_cancel₀ w333658 h
  have hcard : ((Finset.Ico 1 p).image (fun k : ℕ ↦ (k : ℂ) * z)).card = p - 1 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have w245098 : ∀ j k : ℕ, j < p → k < p → (p : ℤ) ∣ (j : ℤ) - k → j = k := by
    intro j k hj hk w672845
    have := Int.eq_zero_of_abs_lt_dvd w672845 (by rw [abs_lt]; constructor <;> omega)
    omega
  have key := hD L L' ((Finset.Ico 1 p).image (fun k : ℕ ↦ (k : ℂ) * z))
    (fun w hw ↦ (hL' w).mpr ⟨0, by simpa using hw⟩)
    (by rw [hcard]; exact Nat.Odd.sub_odd hodd odd_one)
    (by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hL' _).mpr ⟨k, by simp⟩, w666504 k hk⟩)
    (by
      intro x hx x' hx' hxx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hx'
      have : (((k : ℤ) - k' : ℤ) : ℂ) * z ∈ L.lattice := by
        push_cast
        rwa [sub_mul]
      rw [Finset.mem_Ico] at hk hk'
      rw [w245098 k k' hk.2 hk'.2 ((w472461 _).mp this)])
    (by
      intro w hw
      obtain ⟨j, hj⟩ := (hL' w).mp hw
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
      have hdj : (p : ℤ) ∣ j - j % p := by
        rw [Int.emod_def]
        exact ⟨j / p, by ring⟩
      have w693883 : w - ((j % p : ℤ) : ℂ) * z ∈ L.lattice := by
        have h2 := (w472461 _).mpr hdj
        have : w - ((j % p : ℤ) : ℂ) * z = (w - j * z) + (((j - j % p : ℤ)) : ℂ) * z := by
          push_cast
          ring
        rw [this]
        exact add_mem hj h2
      by_cases hr : j % (p : ℤ) = 0
      · left
        simpa [hr] using w693883
      · right
        have hnn := Int.emod_nonneg j hp0.ne'
        have hlt := Int.emod_lt_of_pos j hp0
        refine ⟨((j % p).toNat : ℂ) * z, Finset.mem_image.mpr ⟨(j % p).toNat, ?_, rfl⟩, ?_⟩
        · rw [Finset.mem_Ico]
          omega
        · have : (((j % (p : ℤ)).toNat : ℕ) : ℂ) = ((j % p : ℤ) : ℂ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
          rw [this]
          exact w693883)
  rw [hcard, Nat.sub_add_cancel hp.one_le, w701094, Finset.prod_image hinj] at key
  have hQ : ∏ k ∈ Finset.Ico 1 p, L.derivWeierstrassP (k * z) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr w197245
  have w728137 : ∏ k ∈ Finset.Ico 1 p, w526547 W ((k • P).xRep 0) =
      (∏ k ∈ Finset.Ico 1 p, L.derivWeierstrassP (k * z)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl w117693
  rw [w213862, w546650, hc₄, w728137, mul_div_assoc', div_div, ← pow_succ,
    Nat.sub_add_cancel hp.one_le, ← key, ← pow_mul]
  rw [show 2 * 2 = 4 from rfl, mul_div_mul_right _ _ (pow_ne_zero 4 hQ)]
  ring

end w387988
