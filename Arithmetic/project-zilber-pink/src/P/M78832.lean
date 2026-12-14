import Mathlib
import P.M78877
import P.M90223
import P.M67266

set_option autoImplicit false

namespace w399838.M.v129527
open Polynomial

section val
variable {V : ValuationSubring ℂ}

theorem w674598 {a b : V.ValueGroup} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

theorem w697818 (n : ℤ) : V.valuation (n : ℂ) ≤ 1 := by
  have : ((n : V) : ℂ) = (n : ℂ) := by simp
  rw [← this]; exact V.valuation_le_one _

theorem w537936 {p : ℕ} (hp : p.Prime) (w573381 : V.valuation (p : ℂ) < 1) {n : ℤ}
    (hn : ¬ (p : ℤ) ∣ n) : V.valuation (n : ℂ) = 1 := by
  obtain ⟨u, w, e⟩ : IsCoprime (p : ℤ) n :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp).irreducible).2 hn
  by_contra w713276
  have hlt : V.valuation (n : ℂ) < 1 := lt_of_le_of_ne (w697818 n) w713276
  have h1 : V.valuation ((u * p + w * n : ℤ) : ℂ) < 1 := by
    push_cast
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact w674598 (by exact_mod_cast w697818 u) w573381
    · rw [map_mul]; exact w674598 (w697818 w) hlt
  rw [e] at h1; simp at h1

theorem w717800 {ζ : ℂ} (hζ : ζ ∈ V) (U : ℤ[X]) : aeval ζ U ∈ V := by
  induction U using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_X, aeval_C]
    exact mul_mem (by simpa using intCast_mem V a) (pow_mem hζ _)

theorem w055193 {ζ : ℂ} (hζ : ζ ∈ V) (U : ℤ[X]) : V.valuation (aeval ζ U) ≤ 1 :=
  (V.valuation_le_one_iff _).2 (w717800 hζ U)

theorem w210391 (z : V) (U : ℤ[X]) : ((aeval z U : V) : ℂ) = aeval (z : ℂ) U := by
  induction U using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

end val

theorem w894473 {p : ℕ} {f : ℤ[X]} (h : f.map (Int.castRingHom (ZMod p)) = 0) :
    ∃ z : ℤ[X], f = C (p : ℤ) * z := by
  have : C (p : ℤ) ∣ f := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun q => q.coeff i) h
    simp only [coeff_map, coeff_zero, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  obtain ⟨z, hz⟩ := this
  exact ⟨z, hz⟩

theorem w759675 {p : ℕ} (hp : p.Prime) {μ A B : ℤ[X]} {N : ℤ}
    (e : μ * A + derivative μ * B = C N) (hN : ¬ (p : ℤ) ∣ N) :
    Squarefree (μ.map (Int.castRingHom (ZMod p))) := by
  haveI := Fact.mk hp
  apply Polynomial.Separable.squarefree
  rw [Polynomial.separable_def]
  have e' := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) e
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map] at e'
  have hn : (Int.castRingHom (ZMod p)) N ≠ 0 := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hN
  have hx : C ((Int.castRingHom (ZMod p)) N)⁻¹ * C ((Int.castRingHom (ZMod p)) N) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hn, C_1]
  exact ⟨C ((Int.castRingHom (ZMod p)) N)⁻¹ * A.map (Int.castRingHom (ZMod p)),
    C ((Int.castRingHom (ZMod p)) N)⁻¹ * B.map (Int.castRingHom (ZMod p)),
    by linear_combination (C ((Int.castRingHom (ZMod p)) N)⁻¹) * e' + hx⟩

theorem w264071 {ζ : ℂ} {V : ValuationSubring ℂ} (hζ : ζ ∈ V) {p : ℕ} (hp : p.Prime)
    (w573381 : V.valuation (p : ℂ) < 1) {μ : ℤ[X]} (hμ : aeval ζ μ = 0)
    (hsq : Squarefree (μ.map (Int.castRingHom (ZMod p)))) :
    ∃ h : ℤ[X], V.valuation (aeval ζ h) = 1 ∧ ∀ U : ℤ[X], V.valuation (aeval ζ U) < 1 →
      ∃ Y : ℤ[X], aeval ζ U * aeval ζ h = p * aeval ζ Y := by
  have := Fact.mk hp
  let π : ℤ[X] →+* (ZMod p)[X] := mapRingHom (Int.castRingHom (ZMod p))
  have w601777 : ∀ f, π f = f.map (Int.castRingHom (ZMod p)) := fun _ => rfl
  have hπ : Function.Surjective π := Polynomial.map_surjective _ (ZMod.ringHom_surjective _)
  let 𝔪 : Ideal ℤ[X] :=
    { carrier := {U | V.valuation (aeval ζ U) < 1}
      add_mem' := fun {a b} ha hb => by
        show V.valuation (aeval ζ (a + b)) < 1
        rw [map_add]; exact Valuation.map_add_lt _ ha hb
      zero_mem' := by show V.valuation (aeval ζ (0 : ℤ[X])) < 1; simp
      smul_mem' := fun c x hx => by
        show V.valuation (aeval ζ (c * x)) < 1
        rw [map_mul, map_mul]; exact w674598 (w055193 hζ c) hx }
  have hm : ∀ U, U ∈ 𝔪 ↔ V.valuation (aeval ζ U) < 1 := fun U => Iff.rfl
  have hμm : μ ∈ 𝔪 := by rw [hm, hμ]; simp
  obtain ⟨gb, hg⟩ := (IsPrincipalIdealRing.principal (𝔪.map π)).principal
  have w157548 : ∀ U ∈ 𝔪, ∃ y, π U = gb * y := fun U hU => by
    have : π U ∈ 𝔪.map π := Ideal.mem_map_of_mem π hU
    rw [hg, Submodule.mem_span_singleton] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  have w249795 : gb ∈ 𝔪.map π := by rw [hg]; exact Submodule.mem_span_singleton_self gb
  obtain ⟨g, hgm, w738804⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 w249795
  obtain ⟨hb, w513270⟩ := w157548 μ hμm
  obtain ⟨h, rfl⟩ := hπ hb
  have w713276 : ∀ U ∈ 𝔪, π U ≠ 1 := by
    intro U hU e
    obtain ⟨z, hz⟩ := w894473 (p := p) (f := U - 1) (by rw [Polynomial.map_sub, ← w601777, e]; simp)
    have h1 : aeval ζ U - 1 = p * aeval ζ z := by
      have := congrArg (aeval ζ) hz
      simpa using this
    have : V.valuation (1 : ℂ) < 1 := by
      have e1 : (1 : ℂ) = aeval ζ U - p * aeval ζ z := by linear_combination -h1
      rw [e1]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hU ?_)
      rw [map_mul, mul_comm]; exact w674598 (w055193 hζ z) w573381
    simp at this
  have w427098 : h ∉ 𝔪 := by
    intro hh
    obtain ⟨k, hk⟩ := w157548 h hh
    have hu : IsUnit gb := hsq gb ⟨k, by rw [← w601777, w513270, hk, mul_assoc]⟩
    obtain ⟨U, hU, e⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1
      (show (1 : (ZMod p)[X]) ∈ 𝔪.map π by
        rw [hg, Submodule.mem_span_singleton]
        exact ⟨↑(hu.unit⁻¹), by rw [smul_eq_mul]; exact hu.val_inv_mul⟩)
    exact w713276 U hU e
  have w420040 : V.valuation (aeval ζ h) = 1 := le_antisymm (w055193 hζ h) (not_lt.1 w427098)
  obtain ⟨r₀, hr₀⟩ := w894473 (p := p) (f := μ - g * h)
    (by rw [← w601777, map_sub, map_mul, w738804, w513270, sub_self])
  refine ⟨h, w420040, fun U hU => ?_⟩
  obtain ⟨yb, hy⟩ := w157548 U hU
  obtain ⟨y, rfl⟩ := hπ yb
  obtain ⟨z₀, hz₀⟩ := w894473 (p := p) (f := U - g * y)
    (by rw [← w601777, map_sub, map_mul, w738804, hy, sub_self])
  refine ⟨z₀ * h - r₀ * y, ?_⟩
  have e1 := congrArg (aeval ζ) hr₀
  have e2 := congrArg (aeval ζ) hz₀
  simp only [map_sub, map_mul, map_natCast, map_intCast, Int.cast_natCast] at e1 e2 ⊢
  rw [hμ] at e1
  linear_combination (aeval ζ h) * e2 - (aeval ζ y) * e1


theorem w600481 {ζ a : ℂ} (ha : a ∈ Algebra.adjoin ℚ {ζ}) :
    ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ⟨1, one_pos, X, by simp⟩
  | algebraMap q =>
    refine ⟨q.den, q.pos, C q.num, ?_⟩
    simp only [aeval_C, algebraMap_int_eq, eq_intCast]
    rw [eq_ratCast, Rat.cast_def]
    have : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.pos.ne'
    field_simp
    simp
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, W, hW⟩ := hx
    obtain ⟨n, hn, W', hW'⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, C (n : ℤ) * W + C (m : ℤ) * W', ?_⟩
    simp only [map_add, map_mul, map_natCast, map_intCast, Int.cast_natCast, Nat.cast_mul]
    linear_combination (n : ℂ) * hW + (m : ℂ) * hW'
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm, W, hW⟩ := hx
    obtain ⟨n, hn, W', hW'⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, W * W', ?_⟩
    simp only [map_mul, Nat.cast_mul]
    rw [← hW, ← hW']; ring

theorem w097457 {ζ : ℂ} {V : ValuationSubring ℂ} (hζ : ζ ∈ V) {p : ℕ} (hp : p.Prime)
    (w573381 : V.valuation (p : ℂ) < 1) {h : ℤ[X]} (hh : V.valuation (aeval ζ h) = 1)
    (st : ∀ U : ℤ[X], V.valuation (aeval ζ U) < 1 → ∃ Y : ℤ[X], aeval ζ U * aeval ζ h = p * aeval ζ Y)
    {a : ℂ} (ha : ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W) (w611282 : V.valuation a ≤ 1) :
    ∃ U D : ℤ[X], V.valuation (aeval ζ D) = 1 ∧ a * aeval ζ D = aeval ζ U := by
  obtain ⟨m, hm, W, hW⟩ := ha
  obtain ⟨k, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.one_lt.ne'
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have w774270 : V.valuation (p : ℂ) ≠ 0 := by simpa using hp0
  have key : ∀ k (W : ℤ[X]), V.valuation (aeval ζ W) ≤ V.valuation (p : ℂ) ^ k →
      ∃ W' : ℤ[X], aeval ζ W * aeval ζ h ^ k = (p : ℂ) ^ k * aeval ζ W' := by
    intro k
    induction k with
    | zero => intro W _; exact ⟨W, by simp⟩
    | succ k ih =>
      intro W w284395
      have hpk : V.valuation (p : ℂ) ^ (k + 1) < 1 := pow_lt_one₀ zero_le w573381 (Nat.succ_ne_zero k)
      obtain ⟨Y, hY⟩ := st W (lt_of_le_of_lt w284395 hpk)
      have e : V.valuation (p : ℂ) * V.valuation (aeval ζ Y) = V.valuation (aeval ζ W) := by
        rw [← map_mul, ← hY, map_mul, hh, mul_one]
      have w245841 : V.valuation (aeval ζ Y) ≤ V.valuation (p : ℂ) ^ k := by
        rw [pow_succ', ← e] at w284395
        exact (mul_le_mul_iff_right₀ (pos_iff_ne_zero.2 w774270)).1 w284395
      obtain ⟨W', hW'⟩ := ih Y w245841
      exact ⟨W', by linear_combination (aeval ζ h) ^ k * hY + (p : ℂ) * hW'⟩
  have hs1 : V.valuation (s : ℂ) = 1 := by
    have := w537936 hp w573381 (n := (s : ℤ)) (by exact_mod_cast hs)
    simpa using this
  have w571209 : V.valuation (aeval ζ W) ≤ V.valuation (p : ℂ) ^ k := by
    rw [← hW]; push_cast; rw [map_mul, map_mul, map_pow, hs1, mul_one]
    exact mul_le_of_le_one_right' w611282
  obtain ⟨W', hW'⟩ := key k W w571209
  refine ⟨W', C (s : ℤ) * h ^ k, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_natCast, map_intCast, Int.cast_natCast, hh, one_pow, mul_one]
    simpa using hs1
  · have hpk : (p : ℂ) ^ k ≠ 0 := pow_ne_zero _ hp0
    apply mul_left_cancel₀ hpk
    simp only [map_mul, map_pow, map_natCast, map_intCast, Int.cast_natCast]
    rw [← hW']
    push_cast at hW
    linear_combination (aeval ζ h) ^ k * hW

theorem w477717 {ζ : ℂ} {V : ValuationSubring ℂ} (hζ : ζ ∈ V) {p : ℕ} (hp : p.Prime)
    (w573381 : V.valuation (p : ℂ) < 1) {h : ℤ[X]} (hh : V.valuation (aeval ζ h) = 1)
    (st : ∀ U : ℤ[X], V.valuation (aeval ζ U) < 1 → ∃ Y : ℤ[X], aeval ζ U * aeval ζ h = p * aeval ζ Y)
    {a : ℂ} (ha : ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W) (hlt : V.valuation a < 1) :
    a / p ∈ V := by
  obtain ⟨U, D, hD, hU⟩ := w097457 hζ hp w573381 hh st ha hlt.le
  have w478509 : V.valuation (aeval ζ U) < 1 := by rw [← hU, map_mul, hD, mul_one]; exact hlt
  obtain ⟨Y, hY⟩ := st U w478509
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : a / p * (aeval ζ D * aeval ζ h) = aeval ζ Y := by
    rw [div_mul_eq_mul_div, div_eq_iff hp0]
    linear_combination (aeval ζ h) * hU + hY
  rw [← V.valuation_le_one_iff]
  have := congrArg V.valuation e
  rw [map_mul, map_mul, hD, hh, mul_one, mul_one] at this
  rw [this]; exact w055193 hζ Y

theorem w192392 (σ : ℂ ≃+* ℂ) (ζ : ℂ) (W : ℤ[X]) : σ (aeval ζ W) = aeval (σ ζ) W := by
  induction W using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

theorem w123055 {ζ : ℂ} (σ : ℂ ≃+* ℂ) (hσ : σ ζ = ζ) {a : ℂ}
    (ha : ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W) : σ a = a := by
  obtain ⟨m, hm, W, hW⟩ := ha
  have : (m : ℂ) * σ a = (m : ℂ) * a := by
    have := congrArg σ hW
    rw [map_mul, map_natCast, w192392, hσ] at this
    rw [this, hW]
  exact mul_left_cancel₀ (by exact_mod_cast hm.ne') this

theorem w981979 {ζ : ℂ} {V : ValuationSubring ℂ} (hζ : ζ ∈ V) {p : ℕ} (hp : p.Prime)
    (w573381 : V.valuation (p : ℂ) < 1) {μ A B : ℤ[X]} {N : ℤ} (hμ : aeval ζ μ = 0)
    (e : μ * A + derivative μ * B = C N) (hN : ¬ (p : ℤ) ∣ N)
    {ζ' : ℂ} (hζ' : aeval ζ' μ = 0) (hd : V.valuation (ζ' - ζ) < 1) : ζ' = ζ := by
  by_contra w713276
  have w866757 : ζ' ∈ V := by
    have : ζ' = ζ + (ζ' - ζ) := by ring
    rw [this]; exact add_mem hζ (V.mem_of_valuation_le_one _ hd.le)
  obtain ⟨z, rfl⟩ : ∃ z : V, (z : ℂ) = ζ := ⟨⟨ζ, hζ⟩, rfl⟩
  obtain ⟨z', rfl⟩ : ∃ z' : V, (z' : ℂ) = ζ' := ⟨⟨ζ', w866757⟩, rfl⟩
  have hz : aeval z μ = 0 := Subtype.ext (by rw [w210391]; simpa using hμ)
  have hz' : aeval z' μ = 0 := Subtype.ext (by rw [w210391]; simpa using hζ')
  have hne' : z' - z ≠ 0 := fun h0 => w713276 (by rw [sub_eq_zero.1 h0])
  have hr : (μ.map (algebraMap ℤ V)).IsRoot z := by rw [IsRoot, eval_map_algebraMap, hz]
  have e1 := mul_divByMonic_eq_iff_isRoot.2 hr
  have hr' : ((μ.map (algebraMap ℤ V)) /ₘ (X - C z)).IsRoot z' := by
    have : eval z' (μ.map (algebraMap ℤ V)) = 0 := by rw [eval_map_algebraMap, hz']
    rw [← e1, eval_mul, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left hne'
  have e2 := mul_divByMonic_eq_iff_isRoot.2 hr'
  have w197245 : aeval z (derivative μ) = (z - z') * eval z (((μ.map (algebraMap ℤ V)) /ₘ (X - C z)) /ₘ (X - C z')) := by
    rw [← eval_map_algebraMap, ← derivative_map]
    conv_lhs => rw [← e1]
    rw [derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub,
      eval_X, eval_C, sub_self, zero_mul, add_zero]
    conv_lhs => rw [← e2]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
  have hC : aeval (z : ℂ) (derivative μ) = ((z : ℂ) - z') *
      ((eval z (((μ.map (algebraMap ℤ V)) /ₘ (X - C z)) /ₘ (X - C z')) : V) : ℂ) := by
    rw [← w210391, w197245]; push_cast; ring
  have w694113 := congrArg (aeval (z : ℂ)) e
  simp only [map_add, map_mul, hμ, zero_mul, zero_add] at w694113
  rw [aeval_C, algebraMap_int_eq, eq_intCast] at w694113
  have hlt : V.valuation (N : ℂ) < 1 := by
    rw [← w694113, hC, map_mul, map_mul, Valuation.map_sub_swap]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (w055193 (by exact z.2) B)) ?_
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (V.valuation_le_one _)) hd
  exact absurd (w537936 hp w573381 hN) hlt.ne


theorem w536543 {V : ValuationSubring ℂ} {r : ℕ} (hr : r.Prime) (w573381 : V.valuation (r : ℂ) < 1)
    {ζ : ℂ} (hζ : ζ ∈ V) {s : ℤ} (hs : V.valuation (ζ - s) < 1) (U : ℤ[X]) :
    V.valuation (aeval ζ U ^ r - aeval ζ U) < 1 := by
  obtain ⟨T, hT⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := s) (p := U)
  have hxu : aeval ζ U - ((U.eval s : ℤ) : ℂ) = (ζ - s) * aeval ζ T := by
    have := congrArg (aeval ζ) hT
    simpa [map_sub, map_mul] using this
  have hxV : aeval ζ U ∈ V := w717800 hζ U
  have h1 : V.valuation (aeval ζ U - ((U.eval s : ℤ) : ℂ)) < 1 := by
    rw [hxu, map_mul, mul_comm]; exact w674598 (w055193 hζ T) hs
  have hG := geom_sum₂_mul (aeval ζ U) ((U.eval s : ℤ) : ℂ) r
  have w148780 : (∑ i ∈ Finset.range r, aeval ζ U ^ i * ((U.eval s : ℤ) : ℂ) ^ (r - 1 - i)) ∈ V :=
    sum_mem (fun i _ => mul_mem (pow_mem hxV _) (pow_mem (intCast_mem V _) _))
  have h2 : V.valuation (aeval ζ U ^ r - ((U.eval s : ℤ) : ℂ) ^ r) < 1 := by
    rw [← hG, map_mul]; exact w674598 ((V.valuation_le_one_iff _).2 w148780) h1
  have h3 : V.valuation (((U.eval s : ℤ) : ℂ) ^ r - ((U.eval s : ℤ) : ℂ)) < 1 := by
    have := Fact.mk hr
    have hd : (r : ℤ) ∣ (U.eval s) ^ r - U.eval s := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card, sub_self]
    obtain ⟨k, hk⟩ := hd
    have e : ((U.eval s : ℤ) : ℂ) ^ r - ((U.eval s : ℤ) : ℂ) = (r : ℂ) * k := by exact_mod_cast hk
    rw [e, map_mul, mul_comm]; exact w674598 (w697818 k) w573381
  have e : aeval ζ U ^ r - aeval ζ U = (aeval ζ U ^ r - ((U.eval s : ℤ) : ℂ) ^ r) +
      ((((U.eval s : ℤ) : ℂ) ^ r - ((U.eval s : ℤ) : ℂ)) - (aeval ζ U - ((U.eval s : ℤ) : ℂ))) := by ring
  rw [e]
  exact Valuation.map_add_lt _ h2 (lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 h1))

theorem w665680 {V : ValuationSubring ℂ} {r : ℕ} (hr : r.Prime) (w573381 : V.valuation (r : ℂ) < 1)
    {ζ : ℂ} (hζ : ζ ∈ V) {s : ℤ} (hs : V.valuation (ζ - s) < 1) {a : ℂ} {U D : ℤ[X]}
    (hD : V.valuation (aeval ζ D) = 1) (hU : a * aeval ζ D = aeval ζ U) :
    V.valuation (a ^ r - a) < 1 := by
  have e : (a ^ r - a) * aeval ζ D ^ (r + 1) =
      (aeval ζ U ^ r - aeval ζ U) * aeval ζ D - aeval ζ U * (aeval ζ D ^ r - aeval ζ D) := by
    rw [← hU]; ring
  have hx := w536543 hr w573381 hζ hs U
  have hyr := w536543 hr w573381 hζ hs D
  have hlt : V.valuation ((aeval ζ U ^ r - aeval ζ U) * aeval ζ D - aeval ζ U * (aeval ζ D ^ r - aeval ζ D)) < 1 := by
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_mul, mul_comm]; exact w674598 (w055193 hζ D) hx
    · rw [map_mul]; exact w674598 (w055193 hζ U) hyr
  rw [← e, map_mul, map_pow, hD, one_pow, mul_one] at hlt
  exact hlt

theorem w303947 {ζ : ℂ} (hζ : IsIntegral ℤ ζ) {r : ℕ} (hr : r.Prime) {s : ℤ}
    (hs : (r : ℤ) ∣ (minpoly ℤ ζ).eval s) :
    ∃ V : ValuationSubring ℂ, ζ ∈ V ∧ V.valuation (r : ℂ) < 1 ∧ V.valuation (ζ - s) < 1 := by
  let A : Subring ℂ := (Algebra.adjoin ℤ {ζ}).toSubring
  have w536121 : ζ ∈ A := Algebra.subset_adjoin (Set.mem_singleton ζ)
  let x : A := ⟨(r : ℂ), natCast_mem A r⟩
  let y : A := ⟨ζ - s, sub_mem w536121 (intCast_mem A s)⟩
  have hI : Ideal.span {x, y} ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ Ideal.span {x, y} := htop ▸ Submodule.mem_top
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h1
    have ha : (a : ℂ) ∈ Algebra.adjoin ℤ {ζ} := a.2
    have hb : (b : ℂ) ∈ Algebra.adjoin ℤ {ζ} := b.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha hb
    obtain ⟨w563048, hPa⟩ := ha
    obtain ⟨w497977, hPb⟩ := hb
    have hab' : aeval ζ w563048 * r + aeval ζ w497977 * (ζ - s) = 1 := by
      have := congrArg Subtype.val hab
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at this
      rw [← this]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hPa hPb
      rw [hPa, hPb]
    have hT : aeval ζ (w563048 * C (r : ℤ) + w497977 * (X - C s) - 1) = 0 := by
      simp only [map_sub, map_add, map_mul, map_one, aeval_X, map_natCast, map_intCast]
      rw [aeval_C, algebraMap_int_eq, eq_intCast, hab', sub_self]
    obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd hζ hT
    have w000881 := congrArg (eval s) hQ
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, sub_self, mul_zero, add_zero, eval_one] at w000881
    have h3 : (r : ℤ) ∣ 1 := by
      have h2 : (r : ℤ) ∣ eval s w563048 * r - 1 := w000881 ▸ hs.mul_right _
      have h4 : (r : ℤ) ∣ eval s w563048 * r := Dvd.intro_left _ rfl
      have := dvd_sub h4 h2
      simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h3
    exact hr.one_lt.ne' (by exact_mod_cast this)
  obtain ⟨V, w030833, w623020⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨V, by simpa using w030833 w536121, ?_, ?_⟩
  · have : (r : ℂ) ∈ V.nonunits := w623020 ⟨x, Ideal.subset_span (by simp), rfl⟩
    exact V.mem_nonunits_iff.1 this
  · have : (ζ - s : ℂ) ∈ V.nonunits := w623020 ⟨y, Ideal.subset_span (by simp), rfl⟩
    exact V.mem_nonunits_iff.1 this

theorem w295478 (f : ℤ[X]) {H : ℕ} (hH : ∀ i, (f.coeff i).natAbs ≤ H) (x : ℤ) :
    (f.eval x).natAbs ≤ (f.natDegree + 1) * H * (x.natAbs + 1) ^ f.natDegree := by
  rw [eval_eq_sum_range]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i * x ^ i).natAbs
      ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), H * (x.natAbs + 1) ^ f.natDegree := by
        apply Finset.sum_le_sum; intro i hi
        rw [Int.natAbs_mul, Int.natAbs_pow]
        apply Nat.mul_le_mul (hH i)
        calc x.natAbs ^ i ≤ (x.natAbs + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ _) _
          _ ≤ (x.natAbs + 1) ^ f.natDegree :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by simp only [Finset.mem_range] at hi; omega)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]


theorem w325949 {μ : ℤ[X]} (hμ : μ.Monic) {B : ℕ}
    (hroots : ∀ z ∈ (μ.map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ (B : ℝ)) (i : ℕ) :
    (μ.coeff i).natAbs ≤ (B + 1) ^ μ.natDegree * 2 ^ μ.natDegree := by
  have h := coeff_le_of_roots_le (f := algebraMap ℤ ℂ) i hμ (IsAlgClosed.splits _) hroots
  rw [coeff_map, algebraMap_int_eq, eq_intCast, Complex.norm_intCast] at h
  have h2 : ((μ.coeff i).natAbs : ℝ) ≤ (((B + 1) ^ μ.natDegree * 2 ^ μ.natDegree : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine h.trans ?_
    push_cast
    gcongr
    · calc (B : ℝ) ^ (μ.natDegree - i) ≤ ((B : ℝ) + 1) ^ (μ.natDegree - i) := by gcongr; linarith
        _ ≤ ((B : ℝ) + 1) ^ μ.natDegree := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
    · exact_mod_cast Nat.choose_le_two_pow _ _
  exact_mod_cast h2

theorem w689304 (f : ℤ[X]) (hf : f.Monic) (hn : 1 ≤ f.natDegree) {H L : ℕ}
    (hH : ∀ i, (f.coeff i).natAbs ≤ H) (hL : 3 ≤ L) :
    ∃ (r : ℕ) (s : ℤ), r.Prime ∧ ¬ r ∣ L ∧ (r : ℤ) ∣ f.eval s ∧
      r ≤ (f.natDegree + 1) * H * ((f.natDegree + (f.natDegree + 1) * H * (f.natDegree + 1) ^ f.natDegree
        * L * (f.natDegree + 1)) + 1) ^ f.natDegree := by
  have w029106 : f ≠ 0 := hf.ne_zero
  obtain ⟨x₀, hx₀, hc⟩ : ∃ x₀ : ℕ, x₀ ≤ f.natDegree ∧ f.eval (x₀ : ℤ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply w029106
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (f := fun i : Fin (f.natDegree + 1) => ((i : ℕ) : ℤ))
      (fun i j h => Fin.ext (by simpa using h)) (fun i => hcon i (Nat.lt_succ_iff.1 i.2)) (by simp)
  have hcb : (f.eval (x₀ : ℤ)).natAbs ≤ (f.natDegree + 1) * H * (f.natDegree + 1) ^ f.natDegree := by
    refine (w295478 f hH _).trans ?_
    gcongr
    simp only [Int.natAbs_natCast]; omega
  have w262360 : (L : ℤ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have w916902 : f.eval (x₀ : ℤ) * L ≠ 0 := mul_ne_zero hc w262360
  obtain ⟨t, w038255, w147913, w713276⟩ : ∃ t : ℕ, 1 ≤ t ∧ t ≤ f.natDegree + 1 ∧
      f.eval ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t) ≠ f.eval (x₀ : ℤ) := by
    by_contra hcon
    push Not at hcon
    have w094685 : (C (x₀ : ℤ) + C (f.eval (x₀ : ℤ) * L) * X).natDegree = 1 := by
      rw [add_comm, natDegree_add_C, natDegree_C_mul_X _ w916902]
    have w146431 : (f.comp (C (x₀ : ℤ) + C (f.eval (x₀ : ℤ) * L) * X) - C (f.eval (x₀ : ℤ))).natDegree = f.natDegree := by
      rw [natDegree_sub_C, natDegree_comp, w094685, mul_one]
    have w190203 : f.comp (C (x₀ : ℤ) + C (f.eval (x₀ : ℤ) * L) * X) - C (f.eval (x₀ : ℤ)) = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin (f.natDegree + 1) => ((i : ℕ) : ℤ) + 1)
        (fun i j h => Fin.ext (by simpa using h)) (fun i => ?_) (by rw [w146431]; simp)
      simp only [eval_sub, eval_comp, eval_add, eval_C, eval_mul, eval_X]
      rw [sub_eq_zero]
      have := hcon ((i : ℕ) + 1) (by omega) (by have := i.2; omega)
      push_cast at this ⊢
      exact this
    rw [w190203, natDegree_zero] at w146431
    omega
  obtain ⟨k, hk⟩ : ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t) - x₀ ∣
      f.eval ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t) - f.eval (x₀ : ℤ) := Polynomial.sub_dvd_eval_sub _ _ f
  have hfx : f.eval ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t) = f.eval (x₀ : ℤ) * (1 + L * t * k) := by
    linear_combination hk
  have w532320 : k ≠ 0 := by
    rintro rfl; apply w713276; rw [hfx]; ring
  have w304552 : 2 ≤ (1 + (L : ℤ) * t * k).natAbs := by
    have h3 : 3 ≤ ((L : ℤ) * t * k).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      simp only [Int.natAbs_natCast]
      have := Int.natAbs_pos.2 w532320
      calc 3 ≤ L := hL
        _ ≤ L * t := Nat.le_mul_of_pos_right _ w038255
        _ ≤ L * t * k.natAbs := Nat.le_mul_of_pos_right _ this
    have h4 := Int.natAbs_add_le (1 + (L : ℤ) * t * k) (-1)
    have h5 : (1 + (L : ℤ) * t * k) + -1 = (L : ℤ) * t * k := by ring
    rw [h5, Int.natAbs_neg, Int.natAbs_one] at h4
    omega
  obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd (show (1 + (L : ℤ) * t * k).natAbs ≠ 1 by omega)
  refine ⟨r, (x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t, hr, ?_, ?_, ?_⟩
  · intro w975158
    have h1 : (r : ℤ) ∣ 1 + L * t * k := Int.natCast_dvd.2 hrm
    have h2 : (r : ℤ) ∣ (L : ℤ) * t * k := ((Int.natCast_dvd_natCast.2 w975158).mul_right _).mul_right _
    have h3 : (r : ℤ) ∣ 1 := by have := dvd_sub h1 h2; simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h3
    exact hr.one_lt.ne' (by exact_mod_cast this)
  · rw [hfx]; exact (Int.natCast_dvd.2 hrm).mul_left _
  · have hxb : ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t).natAbs ≤ f.natDegree +
        (f.natDegree + 1) * H * (f.natDegree + 1) ^ f.natDegree * L * (f.natDegree + 1) := by
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul]
      simp only [Int.natAbs_natCast]
      gcongr
    calc r ≤ (1 + (L : ℤ) * t * k).natAbs := Nat.le_of_dvd (by omega) hrm
      _ ≤ (f.eval ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t)).natAbs := by
        rw [hfx, Int.natAbs_mul]; exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hc)
      _ ≤ _ := (w295478 f hH _).trans (by gcongr)


section w483221
variable {F : ℕ → ℕ}

theorem w577627 (hF : ∀ b, (b + 3) ^ (b + 3) ≤ F b) (b : ℕ) : b ≤ F b := by
  have h1 : b ≤ (b + 3) ^ (b + 3) := le_trans (Nat.le_add_right b 3) (Nat.le_self_pow (by omega) _)
  exact h1.trans (hF b)

theorem w496223 (hF : ∀ b, (b + 3) ^ (b + 3) ≤ F b) {R j k y : ℕ} (h : j ≤ k) (hy : y ≤ F^[j] R) : y ≤ F^[k] R :=
  hy.trans (Function.monotone_iterate_of_id_le (fun b => w577627 hF b) h R)

theorem w631459 (hF : ∀ b, (b + 3) ^ (b + 3) ≤ F b) {R j y a : ℕ} (ha : a ≤ F^[j] R) (hy : y ≤ (a + 3) ^ (a + 3)) :
    y ≤ F^[j + 1] R := by
  rw [Function.iterate_succ_apply']
  refine hy.trans ((Nat.pow_le_pow_left (show a + 3 ≤ F^[j] R + 3 by omega) (a + 3)).trans
    ((Nat.pow_le_pow_right (show 0 < F^[j] R + 3 by omega) (show a + 3 ≤ F^[j] R + 3 by omega)).trans ?_))
  exact hF _

theorem w126317 {x a : ℕ} (hx : x ≤ a + 3) : x ≤ (a + 3) ^ (a + 3) :=
  hx.trans (Nat.le_self_pow (by omega) _)
theorem w695651 {x y a : ℕ} (hx : x ≤ a) (hy : y ≤ a) : x ^ y ≤ (a + 3) ^ (a + 3) :=
  (Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega))
theorem w207228 {x y a : ℕ} (hx : x ≤ a) (hy : y ≤ a) : x * y ≤ (a + 3) ^ (a + 3) :=
  calc x * y ≤ (a + 3) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
theorem w584094 {x y a : ℕ} (hx : x ≤ a) (hy : y ≤ a) : x + y ≤ (a + 3) ^ (a + 3) :=
  calc x + y ≤ (a + 3) ^ 2 := by rw [sq]; nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
theorem w839765 {x a : ℕ} (hx : x ≤ a) : x.factorial ≤ (a + 3) ^ (a + 3) :=
  (Nat.factorial_le_pow x).trans (w695651 hx hx)
theorem w105101 {c : ℤ} {B : ℕ} (h : c.natAbs ≤ B) : |c| ≤ (B : ℤ) := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast h
end w483221

theorem w917215 (w861729 : K.w663842) (w497459 : K.w061500) {F : ℕ → ℕ} (hF : ∀ b, (b + 3) ^ (b + 3) ≤ F b)
    (w976006 : ∀ b, ack 6 b ≤ F b) : w453791 (w733626 F) := by
  intro R hR
  obtain ⟨-, -, ζ, w138681, hζ, hadj, -, -⟩ := w861729 R {z | w123946 R z} hR (fun z hz => hz)
  have w400042 : IsIntegral ℚ ζ := hζ.tower_top
  have hK : ∀ a ∈ w976467 R, ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W := by
    intro a ha
    have h1 : a ∈ IntermediateField.adjoin ℚ {ζ} := by rw [hadj]; exact ha
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w400042.isAlgebraic] at h1
    exact w600481 h1
  have w375782 : ζ ∈ w976467 R := by
    show ζ ∈ IntermediateField.adjoin ℚ {z | w123946 R z}
    rw [← hadj]; exact IntermediateField.mem_adjoin_simple_self ℚ ζ
  have hμm : (minpoly ℤ ζ).Monic := minpoly.monic hζ
  have hμ0 : aeval ζ (minpoly ℤ ζ) = 0 := minpoly.aeval ℤ ζ
  have w795580 : 0 < (minpoly ℤ ζ).natDegree := minpoly.natDegree_pos hζ
  obtain ⟨P, hP0, w513159, hPc, w810448⟩ := w138681
  have w025119 : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd hζ w810448
  have hn : (minpoly ℤ ζ).natDegree ≤ A 1 R := (natDegree_le_of_dvd w025119 hP0).trans w513159
  have hroots : ∀ z ∈ ((minpoly ℤ ζ).map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ ((A 1 R + 1 : ℕ) : ℝ) := by
    intro z hz
    rw [mem_roots (hμm.map _).ne_zero, IsRoot, eval_map_algebraMap] at hz
    have w138866 : aeval z P = 0 := by obtain ⟨Q, hQ⟩ := w025119; rw [hQ, map_mul, hz, zero_mul]
    have := (w497459 (A 1 R) z ⟨P, hP0, w513159, hPc, w138866⟩).1
    push_cast; exact this
  have w639332 := w325949 hμm hroots
  obtain ⟨w282952, PB, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant (minpoly ℤ ζ)
    (derivative (minpoly ℤ ζ)) le_rfl le_rfl (Or.inl w795580.ne')
  have w595136 : (minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
      (derivative (minpoly ℤ ζ)).natDegree ≠ 0 := by
    have hsep : ((minpoly ℤ ζ).map (algebraMap ℤ ℚ)).Separable := by
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hζ]
      exact (minpoly.irreducible w400042).separable
    have w713276 := resultant_ne_zero _ _ ((separable_def _).1 hsep)
    rw [derivative_map, natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, resultant_map_map] at w713276
    intro h0; apply w713276; rw [h0, map_zero]
  have w995525 : 0 < A 1 R := by
    have : R ≤ A 1 R := by simpa [A] using (lt_ack_right 6 R).le
    unfold w524132 at hR; omega
  have w358084 : ∀ i, ((minpoly ℤ ζ).coeff i).natAbs ≤ (A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree *
      2 ^ (minpoly ℤ ζ).natDegree * A 1 R ∧ ((derivative (minpoly ℤ ζ)).coeff i).natAbs ≤
      (A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree * 2 ^ (minpoly ℤ ζ).natDegree * A 1 R := by
    intro i
    refine ⟨(w639332 i).trans (Nat.le_mul_of_pos_right _ w995525), ?_⟩
    rw [coeff_derivative]
    by_cases h0 : (minpoly ℤ ζ).coeff (i + 1) = 0
    · simp [h0]
    · have hi : i + 1 ≤ (minpoly ℤ ζ).natDegree := le_natDegree_of_ne_zero h0
      have e : ((i : ℤ) + 1).natAbs = i + 1 := by
        rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      rw [Int.natAbs_mul, e]
      exact Nat.mul_le_mul (w639332 _) (hi.trans hn)
  have w285842 : ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
      (derivative (minpoly ℤ ζ)).natDegree).natAbs ≤
      ((minpoly ℤ ζ).natDegree + (derivative (minpoly ℤ ζ)).natDegree).factorial *
      ((A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree * 2 ^ (minpoly ℤ ζ).natDegree * A 1 R) ^
      ((minpoly ℤ ζ).natDegree + (derivative (minpoly ℤ ζ)).natDegree) := by
    have h := Matrix.det_le (A := sylvester (minpoly ℤ ζ) (derivative (minpoly ℤ ζ))
      (minpoly ℤ ζ).natDegree (derivative (minpoly ℤ ζ)).natDegree) (abv := AbsoluteValue.abs)
      (x := (((A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree * 2 ^ (minpoly ℤ ζ).natDegree * A 1 R : ℕ) : ℤ)) (by
        intro i j
        refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
        · simp only [sylvester, Matrix.of_apply, Fin.addCases_left, AbsoluteValue.abs_apply]
          split_ifs
          · exact w105101 (w358084 _).2
          · rw [abs_zero]; exact Nat.cast_nonneg _
        · simp only [sylvester, Matrix.of_apply, Fin.addCases_right, AbsoluteValue.abs_apply]
          split_ifs
          · exact w105101 (w358084 _).1
          · rw [abs_zero]; exact Nat.cast_nonneg _)
    simp only [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at h
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  have hRA : R ≤ A 1 R := by simpa [A] using (lt_ack_right 6 R).le
  have w164330 : A 1 R ≤ F^[1] R := by simpa [A] using w976006 R
  have hR' : 65536 ≤ R := hR
  have w439430 : (minpoly ℤ ζ).natDegree ≤ F^[1] R := hn.trans w164330
  have w563631 : (derivative (minpoly ℤ ζ)).natDegree ≤ F^[1] R :=
    (natDegree_derivative_le _).trans (by omega)
  have w457935 : 3 ≤ F^[1] R := by omega
  have w202287 : R ≤ F^[1] R := by omega
  have w069396 : A 1 R + 1 + 1 ≤ F^[2] R := w631459 hF w164330 (w126317 (by omega))
  have w718538 : 2 ≤ F^[2] R := w631459 hF w164330 (w126317 (by omega))
  have w235490 := w496223 hF (show 1 ≤ 2 by norm_num) w439430
  have w806155 := w631459 hF le_rfl (w695651 w069396 w235490)
  have w266457 := w631459 hF le_rfl (w695651 w718538 w235490)
  have w292759 := w631459 hF le_rfl (w207228 w806155 w266457)
  have w379105 := w631459 hF le_rfl (w207228 w292759 (w496223 hF (show 1 ≤ 4 by norm_num) w164330))
  have w026025 := w631459 hF le_rfl (w584094 w439430 w563631)
  have w495609 := w631459 hF le_rfl (w839765 w026025)
  have w012854 := w631459 hF le_rfl (w695651 w379105 (w496223 hF (show 2 ≤ 5 by norm_num) w026025))
  have w508517 := w285842.trans (w631459 hF le_rfl (w207228 (w496223 hF (show 3 ≤ 6 by norm_num) w495609) w012854))
  have w832365 : ∀ {y : ℕ} {j : ℕ}, j ≤ 99 → y ≤ F^[j] R → y ≤ w733626 F R := fun hj hy => w496223 hF hj hy
  refine ⟨fun p hp hpb V hV h' => ?_, ?_⟩
  · dsimp only
    have w237598 : ¬ (p : ℤ) ∣ (minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
        (derivative (minpoly ℤ ζ)).natDegree := by
      intro hd
      have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 w595136) (Int.natCast_dvd.1 hd)
      have h3 := w832365 (by norm_num) w508517
      omega
    have w626069 : A 1 R < p := by have := w832365 (by norm_num) w164330; omega
    have w821266 : ζ ∈ V :=
      (w497459 (A 1 R) ζ ⟨P, hP0, w513159, hPc, w810448⟩).2.2.2.2.2.1 p hp w626069 V hV
    have hsq := w759675 hp hAB w237598
    obtain ⟨h, hh, st⟩ := w264071 w821266 hp hV hμ0 hsq
    refine ⟨fun a ha hlt => w477717 w821266 hp hV hh st (hK a ha) hlt, ?_⟩
    intro σ hσ a ha
    have hd : V.valuation (σ ζ - ζ) < 1 := by
      rcases hσ with h1 | ⟨h1, h2⟩
      · have := h1 ζ w821266 w400042.isAlgebraic
        simpa using this
      · have e1 := h1 ζ w375782 w821266
        have e2 := h2 ζ w821266 w400042.isAlgebraic
        have e : σ ζ - ζ = (σ ζ - ζ ^ p) + (ζ ^ p - ζ) := by ring
        rw [e]; exact Valuation.map_add_lt _ e2 e1
    have hfix : σ ζ = ζ := w981979 w821266 hp hV hμ0 hAB w237598 (by rw [← w192392, hμ0, map_zero]) hd
    exact w123055 σ hfix (hK a ha)
  · have w128625 := Int.natAbs_pos.2 w595136
    have w643367 : 3 ≤ 3 * ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
        (derivative (minpoly ℤ ζ)).natDegree).natAbs * R.factorial := by
      have := Nat.factorial_pos R
      nlinarith
    obtain ⟨r, s, hr, w975158, hrs, w877478⟩ := w689304 (minpoly ℤ ζ) hμm w795580 w639332 w643367
    have hrN : ¬ (r : ℤ) ∣ (minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
        (derivative (minpoly ℤ ζ)).natDegree :=
      fun hd => w975158 (Dvd.dvd.mul_right (Dvd.dvd.mul_left (Int.natCast_dvd.1 hd) 3) _)
    have w599816 : R < r := by
      by_contra hle
      exact w975158 (Dvd.dvd.mul_left (Nat.dvd_factorial hr.pos (not_lt.1 hle)) _)
    obtain ⟨V, w821266, w433663, w127074⟩ := w303947 hζ hr hrs
    refine ⟨r, ⟨V, w433663⟩, hr, w599816, ?_, ?_⟩
    · have w954312 : R.factorial ≤ F^[2] R := w631459 hF w202287 (w839765 le_rfl)
      have w442715 := w631459 hF le_rfl (w207228 (w496223 hF (show 1 ≤ 7 by norm_num) w457935) w508517)
      have w055668 := w631459 hF le_rfl (w207228 w442715 (w496223 hF (show 2 ≤ 8 by norm_num) w954312))
      have w510757 := w631459 hF (w496223 hF (show 1 ≤ 9 by norm_num) w439430)
        (w126317 (show (minpoly ℤ ζ).natDegree + 1 ≤ (minpoly ℤ ζ).natDegree + 3 by omega))
      have w266483 := w496223 hF (show 1 ≤ 10 by norm_num) w439430
      have w392763 := w496223 hF (show 4 ≤ 10 by norm_num) w292759
      have w836244 := w631459 hF le_rfl (w695651 w510757 w266483)
      have w543760 := w631459 hF le_rfl (w207228 w510757 w392763)
      have w843661 := w631459 hF le_rfl (w207228 w543760 w836244)
      have w888256 := w631459 hF le_rfl (w207228 w843661 (w496223 hF (show 9 ≤ 12 by norm_num) w055668))
      have w371841 := w631459 hF le_rfl (w207228 w888256 (w496223 hF (show 10 ≤ 13 by norm_num) w510757))
      have w059456 := w631459 hF le_rfl (w584094 (w496223 hF (show 10 ≤ 14 by norm_num) w266483) w371841)
      have w236176 : (minpoly ℤ ζ).natDegree + ((minpoly ℤ ζ).natDegree + 1) * ((A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree *
          2 ^ (minpoly ℤ ζ).natDegree) * ((minpoly ℤ ζ).natDegree + 1) ^ (minpoly ℤ ζ).natDegree *
          (3 * ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
          (derivative (minpoly ℤ ζ)).natDegree).natAbs * R.factorial) * ((minpoly ℤ ζ).natDegree + 1) + 1 ≤ F^[16] R :=
        w631459 hF w059456 (w126317 (by omega))
      have w759213 := w631459 hF le_rfl (w695651 w236176 (w496223 hF (show 10 ≤ 16 by norm_num) w266483))
      have w164113 := w631459 hF le_rfl (w207228 (w496223 hF (show 11 ≤ 17 by norm_num) w543760) w759213)
      exact w832365 (j := 18) (by norm_num) (w877478.trans w164113)
    · intro a ha w611282
      have hsq := w759675 hr hAB hrN
      obtain ⟨h, hh, st⟩ := w264071 w821266 hr w433663 hμ0 hsq
      obtain ⟨U, D, hD, hU⟩ := w097457 w821266 hr w433663 hh st (hK a ha) ((V.valuation_le_one_iff _).2 w611282)
      exact w665680 hr w433663 w821266 w127074 hD hU


theorem w032850 {F : ℕ → ℕ} (g : w265480 F) : w453791 (w733626 F) :=
  w917215 w399838.K.v783589.w397363 w399838.K.v783589.w085240 (fun b => (w399838.N.v791119 b).trans ((w399838.N.v081207 g).le b))
    (w399838.N.w163551 g)

end w399838.M.v129527
