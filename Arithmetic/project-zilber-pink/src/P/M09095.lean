import P.M92859
import P.M09199
import P.M45159

set_option autoImplicit false
noncomputable section
namespace w228282.w642562.v930162
open NumberField IsDedekindDomain WithZero w810138.w557246

theorem w050328 {K : Type} [Field K] [NumberField K] (w682678 : Ideal (𝓞 K)) (w895930 : Prime w682678) (p : ℕ) (hp : p.Prime)
    (hpP : (p : 𝓞 K) ∈ w682678) (hd : Module.finrank ℚ K < p) :
    ∃ e : ℕ, w682678 ^ e ∣ Ideal.span {(p : 𝓞 K)} ∧ ¬ w682678 ^ e ∣ differentIdeal ℤ (𝓞 K) := by
  classical
  have hPprime : w682678.IsPrime := (Ideal.prime_iff_isPrime w895930.ne_zero).mp w895930
  have w044968 : w682678.IsMaximal := hPprime.isMaximal w895930.ne_zero
  have hI0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  obtain ⟨Q, hPQ, hfac⟩ := Ideal.eq_prime_pow_mul_coprime hI0 w682678
  generalize Multiset.count w682678 (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})) = e at hfac
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hfac
    have hQ : Q ≤ w682678 := by rw [← hfac]; exact (Ideal.span_singleton_le_iff_mem _).2 hpP
    exact hPprime.ne_top (eq_top_iff.mpr (by rw [← hPQ]; exact sup_le le_rfl hQ))
  refine ⟨e, ⟨Q, hfac⟩, ?_⟩
  have hcop : IsCoprime (w682678 ^ e) Q := (Ideal.isCoprime_iff_sup_eq.mpr hPQ).pow_left
  obtain ⟨a, ha, x, hx, hax⟩ := Ideal.isCoprime_iff_exists.mp hcop
  have w728137 : w682678 ^ e * Q = Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ) ^ 1}) := by
    rw [Ideal.map_span, Set.image_singleton, pow_one, map_natCast, ← hfac]
  refine not_dvd_differentIdeal_of_intTrace_not_mem ℤ (w682678 ^ e) Q w728137 x hx ?_
  rw [Ideal.mem_span_singleton, Algebra.intTrace_eq_trace]
  refine w408519.P.w704625 p 1 hp one_pos ?_ x ?_ ?_
  · rw [NumberField.RingOfIntegers.rank, pow_one]; exact hd
  · have hmem : a * x ∈ w682678 ^ e * Q := Ideal.mul_mem_mul ha hx
    rw [← hfac, Ideal.mem_span_singleton] at hmem
    have hxx : x * x - x = -(a * x) := by linear_combination x * hax
    rw [hxx, pow_one]
    exact (dvd_neg).mpr hmem
  · rintro ⟨c, hc⟩
    have hxP : x ∈ w682678 := by rw [hc, pow_one]; exact Ideal.mul_mem_right _ _ hpP
    exact hPprime.ne_top ((Ideal.eq_top_iff_one _).mpr (hax ▸ w682678.add_mem (Ideal.pow_le_self he0 ha) hxP))

section
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (u : HeightOneSpectrum (𝓞 L))
abbrev w231743 := u.asIdeal.inertia (L ≃ₐ[ℚ] L)

lemma v855644 (F : Type) [Field F] [NumberField F] [Algebra F L] (x : F) :
    u.valuation L (algebraMap F L x) = (u.under (𝓞 F)).valuation F x ^
      Nat.card {g : L ≃ₐ[ℚ] L // g ∈ w231743 u ∧ ∀ y : F, g (algebraMap F L y) = algebraMap F L y} := by
  have : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  have : u.asIdeal.LiesOver (u.under (𝓞 F)).asIdeal := ⟨rfl⟩
  rw [w623014 (u.under (𝓞 F)) u x]
  congr 1
  exact Nat.card_congr ⟨fun s => ⟨s.1.restrictScalars ℚ, fun x => s.2 x, s.1.commutes⟩,
    fun s => ⟨AlgEquiv.ofRingEquiv (f := s.1.toRingEquiv) s.2.2, fun x => s.2.1 x⟩, fun _ => rfl, fun _ => rfl⟩

lemma w675722 {g : L ≃ₐ[ℚ] L} (hg : g ∈ w231743 u) {b : L} (hb : u.valuation L b ≤ 1) : u.valuation L (g b - b) < 1 := by
  rw [Ideal.mem_inertia] at hg
  obtain ⟨n, d, e, d1, d2, e'⟩ := v210575 g u u (fun x c => by simpa using sub_mem c (hg x)) b hb
  have : (g b - b) * algebraMap _ L d * algebraMap _ L (g • d) =
      algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • d - d)) := by
    simp only [map_sub, map_mul]
    linear_combination algebraMap _ L d * e' - algebraMap _ L (g • d) * e
  have t := congrArg (u.valuation L) this
  rw [map_mul, map_mul, d1, d2, mul_one, mul_one] at t
  rw [t]
  exact (u.valuation_lt_one_iff_mem _).2
    (sub_mem (Ideal.mul_mem_right _ _ (hg n)) (Ideal.mul_mem_left _ _ (hg d)))
lemma w445133 {g : L ≃ₐ[ℚ] L} (hg : g ∈ w231743 u) {b : L} (hb : u.valuation L b ≤ 1) : u.valuation L (g b) ≤ 1 := by
  have := (u.valuation L).map_add_le (w675722 u hg hb).le hb
  rwa [sub_add_cancel] at this
lemma w919739 {g : L ≃ₐ[ℚ] L} (hg : g ∈ w231743 u) {b : L} (hb : u.valuation L b < 1) : u.valuation L (g b) < 1 := by
  have := (u.valuation L).map_add_lt (w675722 u hg hb.le) hb
  rwa [sub_add_cancel] at this
lemma w149276 {a : ℤᵐ⁰} (h : a < 1) : a ≤ exp (-1) := by
  by_cases a0 : a = 0
  · simp [a0]
  rw [← exp_log a0, ← exp_zero, exp_lt_exp] at h
  rw [← exp_log a0, exp_le_exp]; omega
lemma w525226 {g : L ≃ₐ[ℚ] L} (hg : g ∈ w231743 u) {π : L} (hπ : u.valuation L π = exp (-1)) :
    u.valuation L (g π) = exp (-1) := by
  have l : u.valuation L π < 1 := by rw [hπ, ← exp_zero, exp_lt_exp]; omega
  have w837908 : π ≠ 0 := by rintro rfl; exact exp_ne_zero (hπ.symm.trans (map_zero _))
  refine le_antisymm (w149276 (w919739 u hg l)) ?_
  have h1 : u.valuation L (g⁻¹ π / π) ≤ 1 := by
    rw [map_div₀, hπ]; exact div_le_one_of_le₀ (w149276 (w919739 u (inv_mem hg) l)) zero_le
  have h2 := w445133 u hg h1
  rw [map_div₀, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, map_div₀, hπ,
    div_le_one₀ (by simpa [zero_lt_iff] using w837908)] at h2
  exact h2
lemma w057366 {p : ℕ} (hp : p.Prime) (vp : u.valuation L p < 1) {a b : L ≃ₐ[ℚ] L} (ha : a ∈ w231743 u) (hb : b ∈ w231743 u) :
    ∃ n : ℕ, ((b * a)⁻¹ * (a * b)) ^ p ^ n = 1 := by
  classical
  obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer L
  have w837908 : π ≠ 0 := by rintro rfl; exact exp_ne_zero (hπ.symm.trans (map_zero _))
  have one : ∀ g ∈ w231743 u, u.valuation L (g π / π) = 1 := fun g hg => by
    rw [map_div₀, w525226 u hg hπ, hπ, div_self exp_ne_zero]
  have mul : ∀ g ∈ w231743 u, ∀ h ∈ w231743 u, u.valuation L ((g * h) π / π - g π / π * (h π / π)) < 1 := fun g hg h hh => by
    have w586492 : g π ≠ 0 := by simpa using w837908
    have : (g * h) π / π - g π / π * (h π / π) = g π / π * (g (h π / π) - h π / π) := by
      rw [map_div₀, AlgEquiv.mul_apply]; field_simp
    rw [this, map_mul, one g hg, one_mul]
    exact w675722 u hg (one h hh).le
  let W : Submonoid (L ≃ₐ[ℚ] L) :=
    { carrier := {g | g ∈ w231743 u ∧ u.valuation L (g π / π - 1) < 1}
      one_mem' := ⟨one_mem _, by simp [w837908]⟩
      mul_mem' := fun {g h} hg hh => ⟨mul_mem hg.1 hh.1, by
        have : (g * h) π / π - 1 = ((g * h) π / π - g π / π * (h π / π)) + (g π / π * (h π / π - 1) + (g π / π - 1)) := by
          ring
        rw [this]
        refine (u.valuation L).map_add_lt (mul g hg.1 h hh.1) ((u.valuation L).map_add_lt ?_ hg.2)
        rw [map_mul, one g hg.1, one_mul]; exact hh.2⟩ }
  set c := (b * a)⁻¹ * (a * b) with hc
  have w151872 : c ∈ w231743 u := mul_mem (inv_mem (mul_mem hb ha)) (mul_mem ha hb)
  have w333408 : c ∈ W := ⟨w151872, by
    have e := mul (b * a) (mul_mem hb ha) c w151872
    rw [hc, mul_inv_cancel_left, ← hc] at e
    have : (b * a) π / π * (c π / π - 1) = ((a * b) π / π - a π / π * (b π / π)) -
        ((b * a) π / π - b π / π * (a π / π)) - ((a * b) π / π - (b * a) π / π * (c π / π)) := by ring
    have t := congrArg (u.valuation L) this
    rw [map_mul, one _ (mul_mem hb ha), one_mul] at t
    rw [t]
    exact (u.valuation L).map_sub_lt ((u.valuation L).map_sub_lt (mul a ha b hb) (mul b hb a ha)) e⟩
  obtain ⟨n, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos c).ne' p hp.ne_one
  refine ⟨n, ?_⟩
  set g := c ^ p ^ n
  have w836701 : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, ← e, pow_orderOf_eq_one])
  let H := Subgroup.zpowers g
  have w119303 : ∀ h : H, h.1 ∈ W := fun h => by
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 h.2
    exact hk ▸ pow_mem (pow_mem w333408 _) k
  have w952840 : u.valuation L (Nat.card H : L) = 1 := by
    obtain ⟨x, y, h⟩ := Nat.isCoprime_iff_coprime.2 ((hp.coprime_iff_not_dvd.2 hm).coprime_dvd_right w836701)
    have le : ∀ z : ℤ, u.valuation L z ≤ 1 := fun z => by simpa using u.valuation_le_one (K := L) (z : 𝓞 L)
    rw [Nat.card_zpowers]
    refine le_antisymm (by simpa using le (orderOf g)) (not_lt.1 fun c => ?_)
    have h' : (x : L) * p + y * orderOf g = 1 := by exact_mod_cast h
    have := (u.valuation L).map_add_lt (x := x * p) (y := y * orderOf g) (g := 1)
      (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (le x) zero_le vp)
      (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (le y) zero_le c)
    rw [h', map_one] at this
    exact this.false
  have w356495 : u.valuation L (∑ h : H, h.1 π) = exp (-1) := by
    have : ∑ h : H, h.1 π = π * (Nat.card H + ∑ h : H, (h.1 π / π - 1)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]; simp; field_simp
    rw [this, map_mul, hπ, Valuation.map_add_eq_of_lt_left, w952840, mul_one]
    rw [w952840]
    exact (u.valuation L).map_sum_lt one_ne_zero fun h _ => (w119303 h).2
  obtain ⟨k, hk⟩ := w268760 (K := ℚ) u H (fun h hh => (w119303 ⟨h, hh⟩).1) (∑ h : H, h.1 π) (fun h hh => by
    rw [AlgEquiv.smul_def, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨h, hh⟩ : H)) _ _ fun _ => rfl) (fun z => by rw [z, map_zero] at w356495; exact exp_ne_zero w356495.symm)
  rw [w356495, exp_inj, Nat.card_zpowers] at hk
  exact orderOf_eq_one_iff.1 (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg _) ⟨-k, by rw [mul_neg, ← hk]; rfl⟩)
lemma w762645 (F : Type) [Field F] [NumberField F] [Algebra F L] {p n : ℕ} (hp : p.Prime) (hd : Module.finrank ℚ F < p)
    {g : L ≃ₐ[ℚ] L} (hg : g ^ p ^ n = 1) (y : F) : g (algebraMap F L y) = algebraMap F L y := by
  let ι := IsScalarTower.toAlgHom ℚ F L
  have hi : ι.fieldRange.fixingSubgroup.index = Module.finrank ℚ F := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finrank_eq.symm
  obtain ⟨k, w450000, w456038, hk⟩ := ι.fieldRange.fixingSubgroup.exists_pow_mem_of_index_ne_zero
    (by rw [hi]; exact Module.finrank_pos.ne') g
  have co : k.Coprime (orderOf g) :=
    (((Nat.coprime_of_lt_prime w450000.ne' (by omega) hp).symm).pow_right n).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hg)
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime co
  exact (hm ▸ pow_mem hk m : g ∈ ι.fieldRange.fixingSubgroup) ⟨_, y, rfl⟩
end
end w228282.w642562.v930162
