module
public import P.M66912
public import P.M25666
public import P.M61091
public import P.M23013
public import P.M89171
public import P.M75733

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical WithZero

section w687158

private lemma w034578 {a b : ℤᵐ⁰} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 := by
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  exact (mul_lt_one_of_lt_of_le hlt hb).ne h

variable {K : Type*} [Field K] (V : Valuation K ℤᵐ⁰)

private lemma w756517 {c₄ c₆ Δ X : K} (hΔ : Δ ≠ 0) (h1728 : V 1728 = 1)
    (hrel : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2) (h₁ : V (c₄ ^ 2 * X ^ 2 / Δ) ≤ 1)
    (h₂ : V (c₆ * X ^ 3 / Δ) ≤ 1) : V (X ^ 12 / Δ ^ 2) ≤ 1 := by
  have hd : V Δ ≠ 0 := (Valuation.ne_zero_iff V).2 hΔ
  have key : ∀ y : K, V (y / Δ) ≤ 1 → V y ≤ V Δ := fun y hy =>
    calc V y = V (y / Δ) * V Δ := by rw [← map_mul, div_mul_cancel₀ _ hΔ]
      _ ≤ 1 * V Δ := mul_le_mul_left hy _
      _ = V Δ := one_mul _
  have k₁ := key _ h₁
  have k₂ := key _ h₂
  simp only [map_mul, map_pow] at k₁ k₂
  have hmax : V Δ ≤ max (V c₄ ^ 3) (V c₆ ^ 2) := by
    have h := V.map_sub (c₄ ^ 3) (c₆ ^ 2)
    rwa [← hrel, map_mul, h1728, one_mul, map_pow, map_pow] at h
  set d := V Δ with w760176
  set x := V X with w366543
  have w469865 : d ^ 2 ≠ 0 := pow_ne_zero _ hd
  have w911673 : x ^ 6 ≤ d := by
    suffices hs : d ^ 2 * x ^ 6 ≤ d ^ 2 * d by
      calc x ^ 6 = (d ^ 2)⁻¹ * (d ^ 2 * x ^ 6) := by rw [inv_mul_cancel_left₀ w469865]
        _ ≤ (d ^ 2)⁻¹ * (d ^ 2 * d) := mul_le_mul_right hs _
        _ = d := by rw [inv_mul_cancel_left₀ w469865]
    rcases le_max_iff.1 hmax with h | h
    · calc d ^ 2 * x ^ 6 ≤ (V c₄ ^ 3) ^ 2 * x ^ 6 :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le h 2) _
        _ = (V c₄ ^ 2 * x ^ 2) ^ 3 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        _ ≤ d ^ 3 := pow_le_pow_left₀ zero_le k₁ 3
        _ = d ^ 2 * d := pow_succ _ _
    · calc d ^ 2 * x ^ 6 = d * (d * x ^ 6) := by rw [pow_two, mul_assoc]
        _ ≤ d * (V c₆ ^ 2 * x ^ 6) := mul_le_mul_right (mul_le_mul_left h _) _
        _ = d * (V c₆ * x ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul]
        _ ≤ d * d ^ 2 := mul_le_mul_right (pow_le_pow_left₀ zero_le k₂ 2) _
        _ = d ^ 2 * d := mul_comm _ _
  rw [map_div₀, map_pow, map_pow, div_eq_mul_inv, ← w366543, ← w760176]
  calc x ^ 12 * (d ^ 2)⁻¹ = (x ^ 6) ^ 2 * (d ^ 2)⁻¹ := by rw [← pow_mul]
    _ ≤ d ^ 2 * (d ^ 2)⁻¹ := mul_le_mul_left (pow_le_pow_left₀ zero_le w911673 2) _
    _ = 1 := mul_inv_cancel₀ w469865

private lemma w110132 {A B D : K} (hA : V (A ^ 12 / D ^ 2) ≤ 1)
    (hB : V (B ^ 12 / D ^ 2) ≤ 1) : V ((A - B) ^ 12 / D ^ 2) ≤ 1 := by
  simp only [map_div₀, map_pow] at hA hB ⊢
  simp only [div_eq_mul_inv] at hA hB ⊢
  rcases le_max_iff.1 (V.map_sub A B) with h | h
  · exact (mul_le_mul_left (pow_le_pow_left₀ zero_le h 12) _).trans hA
  · exact (mul_le_mul_left (pow_le_pow_left₀ zero_le h 12) _).trans hB

end w687158

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma w578776 {p : ℕ} [Fact p.Prime] {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) (w626395 : w698702 v (6 * p : F) = 0) :
    w.valuation L (p : L) = 1 ∧ w.valuation L (1728 : L) = 1 := by
  have hp0 : (6 * p : F) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have h := w835629 hwv (6 * p : F)
  rw [w626395, mul_zero] at h
  have w713276 : w.valuation L (algebraMap F L (6 * p : F)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hp0)
  have w463900 : WithZero.log (w.valuation L (algebraMap F L (6 * p : F))) = 0 := by
    unfold w698702 at h
    omega
  have h1 : w.valuation L (algebraMap F L (6 * p : F)) = 1 := by
    rw [← WithZero.exp_log w713276, w463900]
    rfl
  rw [map_mul, map_ofNat, map_natCast, map_mul] at h1
  have hn : ∀ n : ℕ, w.valuation L (n : L) ≤ 1 := fun n => by
    simpa using w.valuation_le_one (n : 𝓞 L)
  have w542076 : w.valuation L (6 : L) ≤ 1 := by exact_mod_cast hn 6
  have w911673 : w.valuation L (6 : L) = 1 := w034578 w542076 (hn p) h1
  have hp : w.valuation L (p : L) = 1 :=
    w034578 (hn p) w542076 (by rw [mul_comm]; exact h1)
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, w911673]
  have h2 : w.valuation L (2 : L) = 1 :=
    w034578 (by exact_mod_cast hn 2) (by exact_mod_cast hn 3) h23
  refine ⟨hp, ?_⟩
  rw [show (1728 : L) = 6 ^ 3 * 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, w911673, h2, one_pow,
    one_mul]

private lemma w137247 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private lemma w334844 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (z : ℂ) :
    z ∈ (w177084 τ).lattice ↔ Λ.ω₂ * z ∈ Λ.lattice := by
  have hc := w137247 Λ
  simp only [PeriodPair.mem_lattice, w177084, hτ]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, h⟩
    refine ⟨n, m, mul_left_cancel₀ hc ?_⟩
    rw [← h]
    field_simp
    ring

private lemma w625160 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : w478571 F L W p ι ζ) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ι (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) =
      w579167 p a b P.τ := by
  obtain ⟨Λ, ⟨hg₂, hg₃⟩, hτ, hx⟩ := P.lattice
  have hc := w137247 Λ
  obtain ⟨w269974, hG₂, w579846⟩ :=
    w780898 Λ (w177084 P.τ) Λ.ω₂ hc (w334844 hτ)
  rw [WeierstrassCurve.map_c₄, RingHom.comp_apply] at hg₂
  rw [WeierstrassCurve.map_c₆, RingHom.comp_apply] at hg₃
  have hrel := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  have hD : ι (algebraMap F L W.Δ) ≠ 0 := (map_ne_zero ι).2 ((map_ne_zero _).2 hΔ)
  have w870431 : w062041 P.τ = Λ.ω₂ ^ 12 * ι (algebraMap F L W.Δ) := by
    rw [w062041, w235363, w325411, hG₂, w579846, hg₂, hg₃]
    linear_combination (-Λ.ω₂ ^ 12 / 1728) * hrel
  have hX : ∀ c : Fin 2 → ZMod p, c ≠ 0 →
      w102959 p c P.τ = Λ.ω₂ ^ 2 * (ι ((P.e c).xRep 0) + ι (algebraMap F L W.b₂) / 12) := by
    intro c hc0
    rw [w102959, w269974, hx c hc0, w030968]
    congr 2
    rw [sub_add_cancel]
    congr 1
    rw [hτ]
    field_simp
  rw [w579167, hX a ha, hX b hb, w870431, map_div₀, map_pow, map_pow, map_sub]
  field_simp
  ring

private lemma w136814 {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (w : HeightOneSpectrum (𝓞 L)) {y : ℂ} (hy : y ∈ w012249 p) :
    ∃ y' : L, ι y' = y ∧ w.valuation L y' ≤ 1 := by
  have hle : w012249 p ≤ (w.valuation L).integer.map ι := by
    unfold w012249
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have hι := hζ.map_of_injective ι.injective
    have w462571 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one w462571
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    change w.valuation L (ζ ^ i) ≤ 1
    rw [map_pow]
    refine pow_le_one' (not_lt.1 fun h => ?_) _
    have h1 := one_lt_pow' h (Fact.out : p.Prime).ne_zero
    rw [← map_pow, hζ.pow_eq_one, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨y', hy', rfl⟩ := Subring.mem_map.1 (hle hy)
  exact ⟨y', rfl, hy'⟩

variable [FiniteDimensional F L] [IsGalois F L]

theorem w008520
    (w144036 : w341627) (w445303 : w032589) (w638893 : w964972) (w328628 : w786731)
    (w350212 : w039463) (w149453 : w198060) (w725057 : w871048) (w513829 : w207341)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : w478571 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) (w626395 : w698702 v (6 * p : F) = 0)
    (hj : 0 ≤ w698702 v (w420111 W)) (a : Fin 2 → ZMod p) (ha : a ≠ 0) :
    w.valuation L (((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 12 / algebraMap F L W.Δ ^ 2) ≤ 1 := by
  have h₁ : w.valuation L (algebraMap F L W.c₄ ^ 2 * ((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 2 /
      algebraMap F L W.Δ) ≤ 1 :=
    w176273 w144036 w445303 w638893 w328628 w350212 w149453 w725057 w513829 hΔ hp hζ P hwv w626395 hj 1 ha
  have h₂ : w.valuation L (algebraMap F L W.c₆ * ((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 3 /
      algebraMap F L W.Δ) ≤ 1 :=
    w176273 w144036 w445303 w638893 w328628 w350212 w149453 w725057 w513829 hΔ hp hζ P hwv w626395 hj 2 ha
  have hrel : (1728 : L) * algebraMap F L W.Δ = algebraMap F L W.c₄ ^ 3 - algebraMap F L W.c₆ ^ 2 := by
    have h := congrArg (algebraMap F L) W.c_relation
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using h
  exact w756517 _ ((map_ne_zero _).2 hΔ)
    (w578776 hwv w626395).2 hrel h₁ h₂

theorem w040711
    (w144036 : w341627) (w445303 : w032589) (w638893 : w964972) (w328628 : w786731)
    (w350212 : w039463) (w149453 : w198060) (w725057 : w871048) (w513829 : w207341)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : w478571 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) (w626395 : w698702 v (6 * p : F) = 0)
    (hj : 0 ≤ w698702 v (w420111 W)) (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hab' : a ≠ -b) :
    w.valuation L (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by
  have w710571 := (w578776 hwv w626395).1
  let U : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → L := fun x =>
    ((P.e x.1).xRep 0 - (P.e x.2).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w.valuation L (U x) ≤ 1 := by
    intro x h₁ h₂
    have hsub : (P.e x.1).xRep 0 - (P.e x.2).xRep 0 =
        ((P.e x.1).xRep 0 + algebraMap F L W.b₂ / 12) -
          ((P.e x.2).xRep 0 + algebraMap F L W.b₂ / 12) := by ring
    simp only [U]
    rw [hsub]
    exact w110132 _
      (w008520 w144036 w445303 w638893 w328628 w350212 w149453 w725057 w513829 hΔ hp hζ P hwv w626395 hj _ h₁)
      (w008520 w144036 w445303 w638893 w328628 w350212 w149453 w725057 w513829 hΔ hp hζ P hwv w626395 hj _ h₂)
  obtain ⟨s, k, m, c, y, w994966, hk, hs, -, hy, w924030, w728137⟩ :=
    w926382 w350212 w725057 p a b ha hb hab hab'
  obtain ⟨y', w419837, w656973⟩ := w136814 hζ w hy
  set u : L := (∏ x ∈ s, (p : L) ^ 24 * U x) ^ k with hu
  have w382336 : ι u = c := by
    rw [← w728137 P.τ, hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (w625160 hΔ P (hs x hx).1 (hs x hx).2.1)
  have huy : u * y' = (p : L) ^ m :=
    ι.injective (by rw [map_mul, w382336, w419837, w924030, map_pow, map_natCast])
  have w112245 : 1 ≤ w.valuation L u := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w.valuation L) huy
    rw [map_mul, map_pow (w.valuation L) (p : L) m, w710571, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt w656973).ne h
  have hvu : w.valuation L u = (∏ x ∈ s, w.valuation L (U x)) ^ k := by
    rw [hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, w710571, one_pow, one_mul]
  show w.valuation L (U (a, b)) = 1
  refine le_antisymm (hint (a, b) ha hb) (not_lt.1 fun hlt => ?_)
  have hlt' : ∏ x ∈ s, w.valuation L (U x) < 1 := by
    rw [← Finset.mul_prod_erase s _ w994966]
    refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
    have hxs := hs x (Finset.mem_of_mem_erase hx)
    exact hint x hxs.1 hxs.2.1
  have h := pow_lt_one₀ zero_le hlt' hk.ne'
  rw [← hvu] at h
  exact absurd w112245 (not_le.2 h)

end w387988
