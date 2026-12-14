import Mathlib
import P.M92253

set_option autoImplicit false
noncomputable section
namespace w581521.w243304
open Matrix MvPowerSeries w581521.w397618 w581521.w397618.w534253 w581521.v169275
open w933418 (v921748 w940399 Eqv w932892 v261831 w014786 w524132 w277309 v083616 v159054 v836415 w015331 w605271 w151962 w467740 w488775 w265173 w581013 w733139 w838313 v527894 v025341 w396890)

theorem w454011 (V : ValuationSubring ℂ) {p d : ℕ} (hp : p.Prime)
    (hV : V.valuation (p : ℂ) < 1) (hd : ¬ p ∣ d) : V.valuation (d : ℂ) = 1 := by
  have hle : ∀ z : ℤ, V.valuation (z : ℂ) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).2 hd
  have hg := Nat.gcd_eq_gcd_ab p d
  rw [Nat.Coprime.gcd_eq_one hcop] at hg
  have h1 : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p d : ℂ) + (d : ℂ) * (Nat.gcdB p d : ℂ) := by
    exact_mod_cast hg
  have w484462 : V.valuation (d : ℂ) ≤ 1 := by simpa using hle d
  by_contra w713276
  have hlt : V.valuation (d : ℂ) < 1 := lt_of_le_of_ne w484462 w713276
  have h2 : V.valuation (1 : ℂ) < 1 := by
    rw [h1]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hV
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  simp at h2

theorem w391327 (V : ValuationSubring ℂ) (x : ℂ) (hx : IsIntegral ℤ x) : x ∈ V := by
  have w573381 : V.valuation.Integers V :=
    ⟨Subtype.val_injective, fun y => (V.valuation_le_one_iff _).2 y.2,
      fun r h => ⟨⟨r, (V.valuation_le_one_iff _).1 h⟩, rfl⟩⟩
  have h := w573381.mem_of_integral (IsIntegral.tower_top (A := V) hx)
  exact (V.valuation_le_one_iff _).1 ((Valuation.mem_integer_iff _ _).1 h)

theorem w576034 (a : ℂ) (ha : a ∈ w340002) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ →
    ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 → a ∈ V := by
  have hq : IsAlgebraic ℚ a := mem_algebraicClosure_iff.1 ha
  have hz : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hq
  obtain ⟨y, hy0, hyi⟩ := hz.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun p hp hpn V hV => ?_⟩
  have hmem : (y : ℂ) * a ∈ V := by
    have := w391327 V _ hyi
    rwa [zsmul_eq_mul] at this
  have hyv : V.valuation (y : ℂ) = 1 := by
    have h := w454011 V hp hV hpn
    rcases Int.natAbs_eq y with hy | hy
    · rw [hy, Int.cast_natCast]; exact h
    · rw [hy, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact h
  have w107972 : V.valuation a = V.valuation ((y : ℂ) * a) := by rw [map_mul, hyv, one_mul]
  exact (V.valuation_le_one_iff a).1 (w107972 ▸ (V.valuation_le_one_iff _).2 hmem)

theorem w204226 {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : w274932 P) (hQ : w274932 Q) :
    w274932 fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hpd V hV =>
    ⟨h p hp (fun hd => hpd (Dvd.dvd.mul_right hd _)) V hV,
      h' p hp (fun hd => hpd (Dvd.dvd.mul_left hd _)) V hV⟩⟩

theorem w725436 {ι : Type} [Fintype ι] {P : ι → ℕ → ValuationSubring ℂ → Prop}
    (h : ∀ i, w274932 (P i)) : w274932 fun p V => ∀ i, P i p V := by
  choose N hN hP using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => hN i, fun p hp hpd V hV i =>
    hP i p hp (fun hd => hpd (hd.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) V hV⟩

theorem w621335 {K K' : w559729} (hle : K ≤ K') (V : ValuationSubring ℂ) (p : ℕ)
    (h : w565168 K' V p) : w565168 K V p := fun a ha w573381 => h a (hle ha) w573381

theorem w797459 {ι : Type} [Fintype ι] {P : ι → ∀ p, v921748 p → Prop} (h : ∀ i, v783488 (P i)) :
    v783488 fun p v => ∀ i, P i p v := by
  choose K hK hP using h
  have hfin : ∀ i, FiniteDimensional ℚ (K i) := hK
  obtain ⟨N, hN, hh⟩ := w725436 (P := fun i p V => ∀ h, w565168 (K i) V p → P i p ⟨V, h⟩) hP
  exact ⟨⨆ i, K i, IntermediateField.finiteDimensional_iSup_of_finite, N, hN,
    fun p hp hpd V hV hl w749051 i => hh p hp hpd V hV i hl (w621335 (le_iSup K i) V p w749051)⟩

theorem w591019 {P Q : ∀ p, v921748 p → Prop} (hP : v783488 P) (hQ : v783488 Q) :
    v783488 fun p v => P p v ∧ Q p v := by
  have := w797459 (ι := Bool) (P := fun b => if b then P else Q) (by
    intro b; cases b <;> simpa)
  obtain ⟨K, hK, h⟩ := this
  obtain ⟨N, hN, hh⟩ := h
  exact ⟨K, hK, N, hN, fun p hp hpd V hV hl hs =>
    ⟨by simpa using hh p hp hpd V hV hl hs true, by simpa using hh p hp hpd V hV hl hs false⟩⟩

theorem w334580 {P : ∀ p, v921748 p → Prop} (h : w119390 P) : v783488 P := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨⊥, inferInstance, N, hN, fun p hp hpd V hV hl _ => h p hp hpd V hV hl⟩

theorem w814602 {Q : ℕ → ValuationSubring ℂ → Prop} (h : w274932 Q) : w119390 fun p v => Q p v.V := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, hN, fun p hp hpd V hV _ => h p hp hpd V hV⟩

theorem w620768 {n : ℕ} (V : ValuationSubring ℂ) (l : ℕ) (c : Fin l → ℂ) (g : Fin l → Fin n → ℂ)
    (hc : ∀ i, c i ∈ V) (a : Fin n → ℂ) (hg : ∀ i, V.valuation (∑ e, a e * g i e) < 1) (b : Fin n)
    (hsum : ∑ i, c i • g i = Pi.single b 1) : V.valuation (a b) < 1 := by
  have w759487 : a b = ∑ i, c i * ∑ e, a e * g i e := by
    calc a b = ∑ e, a e * (∑ i, c i • g i) e := by rw [hsum]; simp [Pi.single_apply]
      _ = ∑ i, c i * ∑ e, a e * g i e := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [w759487]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hc i))) (hg i)

theorem w394965 {n : ℕ} (W : Set (Fin n → ℂ)) (halg : ∀ ξ ∈ W, ∀ b, ξ b ∈ w340002)
    (w217862 : Submodule.span ℂ W = ⊤) (b : Fin n) : ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → Fin n → ℂ),
    (∀ i, c i ∈ w340002) ∧ (∀ i, g i ∈ W) ∧ ∑ i, c i • g i = Pi.single b 1 := by
  let ι : w340002 →+* ℂ := algebraMap w340002 ℂ
  let up : (Fin n → w340002) → (Fin n → ℂ) := fun η e => ι (η e)
  let W' : Set (Fin n → w340002) := {η | up η ∈ W}
  have hmem : (Pi.single b 1 : Fin n → w340002) ∈ Submodule.span w340002 W' := by
    by_contra hx
    obtain ⟨f, hf, w428092⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    let F : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => ∑ e, v e * ι (f (Pi.single e 1))
        map_add' := by intro v w; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intro r v; simp [Finset.mul_sum, mul_assoc] }
    have hF : ∀ η : Fin n → w340002, F (up η) = ι (f η) := by
      intro η
      have hf' : f η = ∑ e, η e * f (Pi.single e 1) := by
        rw [LinearMap.pi_apply_eq_sum_univ f η]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [smul_eq_mul]
        congr 2
        ext j; simp [Pi.single_apply, eq_comm]
      show ∑ e, ι (η e) * ι (f (Pi.single e 1)) = ι (f η)
      rw [hf', map_sum]
      simp [map_mul]
    have hW : ∀ ξ ∈ W, F ξ = 0 := by
      intro ξ hξ
      let η : Fin n → w340002 := fun e => ⟨ξ e, halg ξ hξ e⟩
      have hη : up η = ξ := rfl
      have w017661 : η ∈ W' := by simpa [W', hη] using hξ
      have : f η = 0 := by
        have : f η ∈ (Submodule.span w340002 W').map f := Submodule.mem_map_of_mem (Submodule.subset_span w017661)
        rw [w428092] at this; simpa using this
      rw [← hη, hF, this, map_zero]
    have w441061 : Submodule.span ℂ W ≤ LinearMap.ker F := Submodule.span_le.2 fun ξ hξ => hW ξ hξ
    rw [w217862] at w441061
    have h0 : F (up (Pi.single b 1)) = 0 := w441061 Submodule.mem_top
    rw [hF] at h0
    exact hf (by simpa [ι] using h0)
  obtain ⟨l, c, g, hs⟩ := Submodule.mem_span_set'.1 hmem
  refine ⟨l, fun i => ι (c i), fun i => up (g i), fun i => (c i).2, fun i => (g i).2, ?_⟩
  ext e
  have := congrArg (fun v : Fin n → w340002 => ι (v e)) hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, up, this]
  by_cases h : e = b <;> simp [Pi.single_apply, h]

theorem w187809 {T : w534253} (m : T.w558391) (s : ℂˣ) (x : T.X) (c : m.κ →₀ ℕ) :
    T.ev (s • x) (m.v454453 c) = s.1 ^ c.degree * T.ev x (m.v454453 c) := by
  have hz : ∀ i, T.ev (s • x) (m.z i) = s.1 * T.ev x (m.z i) := fun i => by
    simpa using m.w617143 i s x
  simp only [w558391.v454453, Finsupp.prod, map_prod, map_pow, hz, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem w978294 {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ) (x : T.X) (s : ℂˣ)
    (h1 : m.w300491 V x) (h2 : m.w300491 V (s • x)) : V.valuation s.1 = 1 := by
  have key : ∀ (y : T.X) (t : ℂˣ), m.w300491 V y → m.w300491 V (t • y) → V.valuation t.1 ≤ 1 := by
    intro y t hy w722735
    obtain ⟨c, hc, w144612⟩ := hy.2
    have hint : T.ev (t • y) (m.v454453 c) ∈ V := by
      simp only [w558391.v454453, Finsupp.prod, map_prod, map_pow]
      exact prod_mem fun i _ => pow_mem (w722735.1 i) _
    have w795580 : 0 < c.degree := by rw [m.w872670.2 c hc]; exact m.w872670.1
    rw [w187809] at hint
    have h := (V.valuation_le_one_iff _).2 hint
    rw [map_mul, map_pow, w144612, mul_one] at h
    by_contra hlt
    exact absurd h (not_le.2 (one_lt_pow' (not_le.1 hlt) w795580.ne'))
  refine le_antisymm (key x s h1 h2) ?_
  have h3 : V.valuation (s⁻¹).1 ≤ 1 := key (s • x) s⁻¹ h2 (by rwa [inv_smul_smul])
  calc (1 : _) = V.valuation (s.1 * (s⁻¹).1) := by simp
    _ = V.valuation s.1 * V.valuation (s⁻¹).1 := map_mul _ _ _
    _ ≤ V.valuation s.1 * 1 := by gcongr
    _ = V.valuation s.1 := mul_one _

theorem w271991 {T : w534253} (V : ValuationSubring ℂ) (Δ : Subgroup T.G) (x : T.X) (s : ℂˣ)
    (hs : V.valuation s.1 = 1) (f : T.R) (h : w929671 V Δ x f) : w929671 V Δ (s • x) f := by
  intro η hη t ht
  have := h η hη (t * s) (by rw [Units.val_mul, map_mul, ht, hs, one_mul])
  rwa [T.w067924, smul_smul]

theorem w523111 {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ) (Δ : Subgroup T.G) (x : T.X) (s : ℂˣ)
    (hs : V.valuation s.1 = 1) (h : w962158 m V Δ x) : w962158 m V Δ (s • x) := by
  intro a ha
  apply h a
  have := w271991 V Δ (s • x) s⁻¹ (by simp [hs]) a.1 ha
  rwa [inv_smul_smul] at this

theorem w440913 {T : w534253} {a b : ℕ} {f g : T.R} (hf : T.v593690 a f) (hg : T.v593690 b g) :
    T.v593690 (a + b) (f * g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ b * T.ev x g := hg s x
  show T.ev (s • x) (f * g) = s.1 ^ (a + b) * T.ev x (f * g)
  rw [map_mul, map_mul, h1, h2, pow_add]; ring

theorem w324261 {T : w534253} {a : ℕ} {f : T.R} (hf : T.v593690 a f) (k : ℕ) : T.v593690 (a * k) (f ^ k) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  show T.ev (s • x) (f ^ k) = s.1 ^ (a * k) * T.ev x (f ^ k)
  rw [map_pow, map_pow, h1, mul_pow, pow_mul]

theorem w024011 {T : w534253} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) {f g P : T.R} {j N : ℕ}
    (hg : T.v593690 j g) (hg0 : g ≠ 0) (hP : T.v593690 N P) (he : f * g = P) : T.v593690 (N - j) f := by
  obtain ⟨L, u, hu, hfu⟩ := T.w779923 f
  have key : ∀ i ∈ Finset.range L, i + j ≠ N → u i = 0 := by
    intro i hi w713276
    have hz : u i * g = 0 := by
      apply hG
      intro x
      let Q : Polynomial ℂ := (∑ i' ∈ Finset.range L, Polynomial.monomial (i' + j) (T.ev x (u i' * g))) -
        Polynomial.monomial N (T.ev x P)
      have w432456 : ∀ s : ℂˣ, Q.eval s.1 = 0 := by
        intro s
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
        have hs : ∀ i', T.ev (s • x) (u i' * g) = s.1 ^ (i' + j) * T.ev x (u i' * g) := fun i' =>
          w440913 (hu i') hg s x
        have hsP : T.ev (s • x) P = s.1 ^ N * T.ev x P := hP s x
        have h := congrArg (T.ev (s • x)) he
        rw [hfu, Finset.sum_mul, map_sum, hsP] at h
        simp only [hs] at h
        rw [sub_eq_zero]
        simpa [mul_comm] using h
      have hQ : Q = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine Set.Infinite.mono (s := ({0}ᶜ : Set ℂ)) ?_ (Set.finite_singleton 0).infinite_compl
        intro z hz
        exact w432456 (Units.mk0 z hz)
      have hc := congrArg (fun q => Polynomial.coeff q (i + j)) hQ
      simpa [Q, Polynomial.coeff_monomial, Polynomial.finset_sum_coeff, w713276.symm, hi] using hc
    exact (mul_eq_zero.1 hz).resolve_right hg0
  intro s x
  show T.ev (s • x) f = s.1 ^ (N - j) * T.ev x f
  by_cases w525050 : j ≤ N ∧ N - j < L
  · have hf' : f = u (N - j) := by
      rw [hfu, Finset.sum_eq_single (N - j)]
      · intro i hi w713276; exact key i hi (by omega)
      · intro h; exact absurd (Finset.mem_range.2 w525050.2) h
    rw [hf']; exact hu (N - j) s x
  · have w029106 : f = 0 := by
      rw [hfu]
      refine Finset.sum_eq_zero fun i hi => key i hi ?_
      intro h; apply w525050; have := Finset.mem_range.1 hi; constructor <;> omega
    rw [w029106]; simp

theorem w246056 {T : w534253} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) (m : T.w558391) (I : w529675 m) :
    T.v593690 (T.k * (T.n + 1) + 1) (m.J I) := by
  have ht : ∀ b : Fin T.n, ∃ t : T.F, T.φ t = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b =>
    (T.w101846 _).2 ⟨1, _, _, m.w617143 _, m.w617143 _, rfl⟩
  choose t ht using ht
  have hj := m.jac I t ht
  obtain ⟨j, f', g', hf', hg', he⟩ :=
    (T.w101846 (T.φ ((T.h : T.F) * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))).1 ⟨_, rfl⟩
  have w573381 : T.w907786 t = T.ι T.ν * (T.ι f' / T.ι g') := by rw [w534253.w907786, he]
  by_cases hg0 : g' = 0
  · have h0 : T.ι (m.J I) = 0 := by rw [hj, w573381, hg0, map_zero, div_zero, mul_zero, mul_zero]
    have w513829 : m.J I = 0 := IsFractionRing.injective T.R T.Ω (by rw [h0, map_zero])
    rw [w513829]; intro s x; show T.ev (s • x) 0 = _; simp
  · have w713276 : T.ι g' ≠ 0 := fun h => hg0 (IsFractionRing.injective T.R T.Ω (by rw [h, map_zero]))
    have hP : m.J I * g' = m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν * f' := by
      apply IsFractionRing.injective T.R T.Ω
      rw [map_mul, hj, w573381]
      simp only [map_mul, map_pow]
      have hc : T.ι f' / T.ι g' * T.ι g' = T.ι f' := div_mul_cancel₀ _ w713276
      linear_combination (T.ι (m.z (I 0)) ^ (T.k * (T.n + 1)) * T.ι T.ν) * hc
    have w795580 : T.v593690 (1 * (T.k * (T.n + 1)) + 1 + j) (m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν * f') :=
      w440913 (w440913 (w324261 (m.w617143 _) _) T.w450665.2) hf'
    have := w024011 hG hg' hg0 w795580 hP
    have w441559 : 1 * (T.k * (T.n + 1)) + 1 + j - j = T.k * (T.n + 1) + 1 := by omega
    rwa [w441559] at this

theorem w758495 {T : w534253} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) (m : T.w558391)
    (c : m.κ →₀ ℕ) (I : w529675 m) : T.v593690 (c.degree + (1 + (T.k * (T.n + 1) + 1))) (v674267 m c I) :=
  w440913 (fun s x => w187809 m s x c) (w440913 (m.w617143 _) (w246056 hG m I))

theorem w620693 {T : w534253} {d : ℕ} {h : T.R} (hd : T.v593690 d h) (s : ℂˣ) (y : T.X)
    (w713276 : T.ev (s • y) h ≠ 0) : T.ev y h ≠ 0 := fun h0 => w713276 (by
  have e : T.ev (s • y) h = s.1 ^ d * T.ev y h := hd s y
  rw [e, h0, mul_zero])

theorem w863511 {P Q : ℕ → ValuationSubring ℂ → Prop} (h : w274932 P) (hPQ : ∀ p V, P p V → Q p V) :
    w274932 Q := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, hN, fun p hp hpd V hV => hPQ p V (h p hp hpd V hV)⟩

theorem w321493 {P Q : ∀ p, v921748 p → Prop} (h : v783488 P) (hPQ : ∀ p v, P p v → Q p v) : v783488 Q := by
  obtain ⟨K, hK, N, hN, h⟩ := h
  exact ⟨K, hK, N, hN, fun p hp hpd V hV hl hs => hPQ p ⟨V, hl⟩ (h p hp hpd V hV hl hs)⟩

abbrev w452811 {D : w063846} (c : w295602 D.n ℝ) (𝔱 : w508236 D.n) := {U : w508236 D.n // w014786 c 𝔱 U}

theorem w172473 : w650826 := by
  intro w467892 w446521 w486984 w525067 w908664 w019052 w333706 w857084 w507157 w531087 w952152
  intro S hS D c 𝔱 M T o m w886819 hM h3 hIs
  have hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0 := (w446521 T).1
  obtain ⟨w624850, w383449, -⟩ := w333706 D c 𝔱 w886819
  have hB := w019052 D (S.C D) M T o m hM h3 hIs
  obtain ⟨x₀, w678193, w899131⟩ := hB.1 c w624850
  have w562137 : c ∈ D.X := w624850.1
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℂˣ, x₀ = s • o.sec c :=
    (o.im.2 _ _).1 ((o.sc c w562137).1.trans w678193.symm)
  haveI : Finite (w452811 c 𝔱) := w383449.to_subtype
  haveI : Fintype (w452811 c 𝔱) := Fintype.ofFinite _
  obtain ⟨K, hK, N, hN, hL'⟩ := w952152 S hS D c 𝔱 M T o m w886819 hM h3 hIs
  refine ⟨K, hK, N, hN, fun r hr hrN w772616 hVr hl w749051 => ?_⟩
  have hLr := hL' r hr hrN w772616 hVr hl w749051
  choose W w833597 w527081 w040182 w650082 using
    fun (q : w452811 c 𝔱 × w529675 m) => hLr q.1.1 q.1.2 x₀ w678193 w899131 q.2
  have hAI : ∀ q : w529675 m × Fin (T.n + 1), w274932 fun _ V =>
      Submodule.span ℂ (⋃ u : w452811 c 𝔱, W (u, q.1)) = ⊤ →
      ∃ (l : ℕ) (a : Fin l → ℂ) (g : Fin l → Fin (T.n + 1) → ℂ), (∀ i, a i ∈ V) ∧
        (∀ i, g i ∈ ⋃ u : w452811 c 𝔱, W (u, q.1)) ∧ ∑ i, a i • g i = Pi.single q.2 1 := by
    intro q
    by_cases w217862 : Submodule.span ℂ (⋃ u : w452811 c 𝔱, W (u, q.1)) = ⊤
    · obtain ⟨l, a, g, ha, hg, hs⟩ := w394965 _ (fun ξ hξ => by
          obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hξ
          exact w527081 _ ξ hu) w217862 q.2
      have := w725436 (P := fun i _ V => a i ∈ V) fun i => w576034 (a i) (ha i)
      exact w863511 this fun p V hV _ => ⟨l, a, g, hV, hg, hs⟩
    · exact ⟨1, one_pos, fun p _ _ V _ h => absurd h w217862⟩
  have A1 := w797459 w650082
  have A2 := w334580 hB.2
  have w800264 := w334580 (w531087 D (S.C D) M T o m hM h3 hIs)
  obtain ⟨N₄, w563458, w848249⟩ := hS D D
  have w029086 : v783488 fun p v => ∀ d α y, w940399 D D d α → w605271 v (S.C D) y → w605271 v (S.C D) (v159054 α y) :=
    w334580 ⟨N₄, w563458, fun p hp hpd V hV h => (w848249 p hp hpd ⟨V, h⟩).2.1⟩
  have w771673 := w334580 (w814602 ((w467892 T m m).2 x₀ w899131))
  have w456837 := w334580 (w814602 (w725436 hAI))
  have w773853 : 0 < Nat.card (GL (Fin D.n) (ZMod r)) := by
    haveI : NeZero r := ⟨hr.ne_zero⟩
    exact Nat.card_pos
  have w945029 : v783488 fun p (_ : v921748 p) => p ≠ r ∧ ¬ p ∣ r * Nat.card (GL (Fin D.n) (ZMod r)) :=
    w334580 (w814602 (Q := fun p _ => p ≠ r ∧ ¬ p ∣ r * Nat.card (GL (Fin D.n) (ZMod r)))
      ⟨r * Nat.card (GL (Fin D.n) (ZMod r)), Nat.mul_pos hr.pos w773853, fun p hp hpd V hV =>
        ⟨fun h => hpd (by rw [h]; exact dvd_mul_right _ _), hpd⟩⟩)
  unfold v699124
  refine w321493 (w591019 A1 (w591019 A2 (w591019 w800264 (w591019 w029086
    (w591019 w771673 (w591019 w456837 w945029)))))) ?_
  rintro p v ⟨h1, h2, w977972, h4, h5, w911673, hpr, hcard⟩ Δ x hΔ hxc w401025
  have w779249 := h2.1
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, x = s • x₀ := (o.im.2 _ _).1 (w678193.trans hxc.symm)
  have w905690 : v.V.valuation s.1 = 1 := w978294 m v.V x₀ s h5 (hs ▸ w401025)
  rw [hs]
  refine w523111 m v.V Δ x₀ s w905690 ?_
  obtain ⟨I, τ, w898838⟩ := (w525067 T m v.V p w779249 x₀).1 h5
  have w344882 : w646443 m v.V Δ := by
    intro η hη
    obtain ⟨⟨j, hj⟩, -⟩ := (hΔ η).1 hη
    have hcop : Nat.Coprime (r ^ j) p :=
      Nat.Coprime.pow_left j ((Nat.coprime_primes hr w779249.1).2 (Ne.symm hpr))
    have w264725 : r ^ j ∈ w015331 D.n p := ⟨pow_pos hr.pos j, fun l hl w760782 => by
      have := (Nat.prime_dvd_prime_iff_eq hl hr).1 (hl.dvd_of_dvd_pow w760782)
      subst this; exact hcard⟩
    exact w977972 h4 (r ^ j) hcop (Or.inl w264725) η hj η (Subgroup.mem_zpowers η)
  apply w908664 T m v.V p w779249 Δ x₀ I τ w344882 w898838
  intro j f hfB w162464 hfI w118556 b
  obtain ⟨c', hc', w275438⟩ := w898838.2.1
  have w183632 : T.ev x₀ (v674267 m c' I) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at w275438; exact zero_ne_one w275438
  have w713276 : T.ev (o.sec c) (v674267 m c' I) ≠ 0 :=
    w620693 (w758495 hG m c' I) s₀ (o.sec c) (by rw [← hs₀]; exact w183632)
  have w217862 := w507157 D (S.C D) M T o m hM h3 hIs c 𝔱 w886819 c' hc' I w713276
  have w592597 : Submodule.span ℂ (⋃ u : w452811 c 𝔱, W (u, I)) = ⊤ := by
    rw [eq_top_iff, ← w217862, Submodule.span_le]
    intro ξ hξ
    simp only [Set.mem_iUnion] at hξ
    obtain ⟨U, hU, hξ⟩ := hξ
    exact Submodule.span_mono (Set.subset_iUnion (fun u : w452811 c 𝔱 => W (u, I)) ⟨U, hU⟩)
      (w040182 (⟨U, hU⟩, I) hξ)
  obtain ⟨l, a, g, ha, hg, hsum⟩ := w911673 (I, b) w592597
  refine w620768 v.V l a g ha (fun e => coeff (.single e 1) (τ f)) ?_ b hsum
  intro i
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hg i)
  obtain ⟨w965044, Δ', -, w870431⟩ := (w857084 D (S.C D) M T o m hM h3 hIs).1 r M u.1
  have w307406 : w929671 v.V Δ' x₀ (f * f) := by
    intro η hη t ht
    have w018422 : η ∈ Δ := (hΔ η).2 ((w870431 η).1 hη).1
    have := w118556 η w018422 t ht
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this.le) this
  obtain ⟨w586492, hg0, -, hW⟩ := (h1 (u, I)).2 Δ' j j w870431 f hfB f hfB w162464 w162464
    (fun y I' τ' h => ⟨hfI y I' τ' h, hfI y I' τ' h⟩) w307406
  have w048461 : w586492 = f := by simpa using hg0
  subst w048461
  exact hW τ w898838 (g i) hu

end w581521.w243304
