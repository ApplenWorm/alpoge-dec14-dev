module
public import P.M89084

@[expose] public section

noncomputable section

namespace w439130.v648205.w308999

open Polynomial

namespace w605506

variable {K : Type} [Field K]

theorem w817527 (x : K) (q : K[X]) :
    aeval (PowerSeries.C x + PowerSeries.X) q = ((q.comp (X + C x) : K[X]) : PowerSeries K) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_comp]
  | monomial k a => simp [add_comm]

theorem w434669 (x : K) (q : K[X]) :
    PowerSeries.coeff 0 (aeval (PowerSeries.C x + PowerSeries.X) q) = q.eval x := by
  rw [w817527, Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp]
  simp

theorem w920522 {x : K} {q : K[X]} {m : ℕ}
    (h : PowerSeries.X ^ m ∣ aeval (PowerSeries.C x + PowerSeries.X) q) : (X - C x) ^ m ∣ q := by
  rw [w817527, PowerSeries.X_pow_dvd_iff] at h
  obtain ⟨s, hs⟩ : X ^ m ∣ q.comp (X + C x) :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => by simpa [Polynomial.coeff_coe] using h d hd
  refine ⟨s.comp (X - C x), ?_⟩
  have hq : q = (q.comp (X + C x)).comp (X - C x) := by simp [comp_assoc]
  rw [hq, hs, mul_comp, X_pow_comp]

theorem w045577 (η : PowerSeries K) (m : ℕ) :
    PowerSeries.X ^ m ∣ η - (PowerSeries.trunc m η : PowerSeries K) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro d hd
  simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, hd]

theorem w522916 (p : K[X][X]) (g : K[X]) : ∃ A, p = C (p.eval g) + (X - C g) * A := by
  obtain ⟨A, hA⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := g)
  exact ⟨A, by rw [← hA]; ring⟩

theorem w027542 {Q : Type*} [CommRing Q] [Algebra K Q] (π : K[X][X] →ₐ[K] Q)
    (w : Q) (x' y' : K) (hx : π (C X) * w = algebraMap K Q x' * w)
    (hy : π X * w = algebraMap K Q y' * w) (p : K[X][X]) :
    π p * w = algebraMap K Q (p.evalEval x' y') * w := by
  obtain ⟨A, hA⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := C y')
  obtain ⟨B, hB⟩ := X_sub_C_dvd_sub_C_eval (p := p.eval (C y')) (a := x')
  have hp : p = (X - C (C y')) * A + C ((X - C x') * B) + C (C (p.evalEval x' y')) := by
    rw [← hA, ← hB]
    simp only [evalEval, map_sub]
    ring
  have hcc : ∀ c : K, π (C (C c)) = algebraMap K Q c := fun c => π.commutes c
  conv_lhs => rw [hp]
  simp only [map_add, map_mul, map_sub, hcc]
  linear_combination π A * hy + π (C B) * hx

end w605506

open w605506 in
theorem w714564 : w605506 := by
  intro K _ F Φ x η n hF w727232 hΦ hdim
  by_contra w713276
  push Not at w713276
  set y₀ := PowerSeries.constantCoeff η with hy₀
  set ψ : K[X][X] →ₐ[K] PowerSeries K := aevalAeval (PowerSeries.C x + PowerSeries.X) η
  set I : Ideal K[X][X] := Ideal.span {F, Φ} with hI
  set π : K[X][X] →ₐ[K] K[X][X] ⧸ I := Ideal.Quotient.mkₐ K I
  have w225531 : ∀ q : K[X], ψ (C q) = aeval (PowerSeries.C x + PowerSeries.X) q :=
    fun q => aevalAeval_C _ _ q
  have w566468 : ψ X = η := aevalAeval_Y _ _
  have w421116 : ψ (C (X - C x)) = PowerSeries.X := by
    rw [w225531, w817527]
    simp
  have w893981 : PowerSeries.X ^ n ∣ ψ Φ := by
    have h := PowerSeries.X_pow_order_dvd (φ := ψ Φ)
    rwa [hΦ, ENat.toNat_natCast] at h
  let T : K[X][X] →ₗ[K] (Fin n → K) :=
    LinearMap.pi fun i => (PowerSeries.coeff (R := K) (i : ℕ)) ∘ₗ ψ.toLinearMap
  have hT : ∀ p, T p = 0 ↔ PowerSeries.X ^ n ∣ ψ p := fun p => by
    rw [PowerSeries.X_pow_dvd_iff, funext_iff]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h i => h i i.2⟩
  have w153368 : I.restrictScalars K ≤ LinearMap.ker T := by
    intro p hp
    rw [Submodule.restrictScalars_mem, hI, Ideal.mem_span_pair] at hp
    obtain ⟨a, b, rfl⟩ := hp
    rw [LinearMap.mem_ker, hT, map_add, map_mul, map_mul, hF, mul_zero, zero_add]
    exact dvd_mul_of_dvd_right w893981 _
  let w065508 : (K[X][X] ⧸ I) →ₗ[K] (Fin n → K) :=
    ((I.restrictScalars K).liftQ T w153368).comp
      (Submodule.Quotient.restrictScalarsEquiv K I).symm.toLinearMap
  have hmem : ∀ p, π p ∈ LinearMap.ker w065508 ↔ PowerSeries.X ^ n ∣ ψ p := fun p => by
    rw [LinearMap.mem_ker, ← hT]
    rfl
  have hsurj : Function.Surjective w065508 := by
    intro v
    refine ⟨π (∑ i : Fin n, v i • C (X - C x) ^ (i : ℕ)), funext fun j => ?_⟩
    change PowerSeries.coeff (j : ℕ) (ψ (∑ i : Fin n, v i • C (X - C x) ^ (i : ℕ))) = v j
    simp only [map_sum, map_smul, map_pow, w421116, smul_eq_mul, PowerSeries.coeff_X_pow]
    simp [Fin.val_inj]
  have w441061 : Module.finrank K (LinearMap.ker w065508) = 1 := by
    have : FiniteDimensional K (K[X][X] ⧸ I) := Module.finite_of_finrank_pos (by omega)
    have h := LinearMap.finrank_range_add_finrank_ker w065508
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hdim] at h
    omega
  obtain ⟨⟨w, hw⟩, hw0, w477261⟩ := finrank_eq_one_iff'.mp w441061
  have w492100 : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  have w706694 : ∀ q ∈ LinearMap.ker w065508, ∃ c : K, q = algebraMap K _ c * w := fun q hq => by
    obtain ⟨c, hc⟩ := w477261 ⟨q, hq⟩
    exact ⟨c, by rw [← Algebra.smul_def]; exact (congrArg Subtype.val hc).symm⟩
  have w547959 : ∀ a, a * w ∈ LinearMap.ker w065508 := fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I w
    rw [← map_mul, hmem, map_mul]
    exact dvd_mul_of_dvd_right ((hmem b).mp hw) _
  have w651705 : ∀ c : K, algebraMap K _ c * w = 0 → c = 0 := fun c h => by
    rw [← Algebra.smul_def, smul_eq_zero] at h
    exact h.resolve_right w492100
  obtain ⟨x', hx'⟩ := w706694 _ (w547959 (π (C X)))
  obtain ⟨y', hy'⟩ := w706694 _ (w547959 (π X))
  have hact := w027542 π w x' y' hx' hy'
  have w260178 : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have w135175 : π Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have w644548 : F.evalEval x' y' = 0 := w651705 _ (by rw [← hact, w260178, zero_mul])
  obtain ⟨hxx, w315725⟩ := Prod.mk.inj (w713276 x' y' w644548)
  subst x' y'
  have huw : π (C (X - C x)) * w = 0 := by
    rw [hact, evalEval_C]
    simp
  obtain ⟨d, hd⟩ := w706694 _ ((hmem (C (X - C x) ^ n)).mpr (by rw [map_pow, w421116]))
  have w702889 : π (C (X - C x) ^ (n + 1)) = 0 := by
    rw [pow_succ, map_mul, hd, mul_assoc, mul_comm w, huw, mul_zero]
  have w225853 : ∀ (q : K[X]) (m : ℕ), PowerSeries.X ^ m ∣ ψ (C q) →
      ∃ s, π (C q) = π (C (X - C x) ^ m) * π (C s) := fun q m h => by
    obtain ⟨s, rfl⟩ := w920522 (by rwa [← w225531])
    exact ⟨s, by rw [C_mul, map_mul, C_pow]⟩
  set G : K[X] := (PowerSeries.trunc (n + 1) η).comp (X - C x) with hG
  have w831456 : PowerSeries.X ^ (n + 1) ∣ ψ (X - C G) := by
    have w688798 : ψ (C G) = (PowerSeries.trunc (n + 1) η : PowerSeries K) := by
      rw [w225531, w817527, hG, comp_assoc]
      simp
    rw [map_sub, w688798, w566468]
    exact w045577 η (n + 1)
  have w729037 : PowerSeries.X ^ n ∣ ψ (X - C G) := (pow_dvd_pow _ n.le_succ).trans w831456
  have w860779 : G.eval x = y₀ := by
    rw [hG, eval_comp, eval_sub, eval_X, eval_C, sub_self, ← coeff_zero_eq_eval_zero]
    simp [PowerSeries.coeff_trunc, hy₀]
  obtain ⟨c, hc⟩ := w706694 _ ((hmem (X - C G)).mpr w729037)
  obtain ⟨A, hA⟩ := w522916 F G
  have hAx : A.evalEval x y₀ ≠ 0 := by
    rw [hA] at w727232
    simpa [derivative_mul, evalEval_C, w860779] using w727232
  have w029106 : π (C (F.eval G)) = 0 := by
    have h : ψ (C (F.eval G)) = ψ F - ψ (X - C G) * ψ A := by
      conv_rhs => rw [hA]
      rw [map_add, map_mul]
      ring
    obtain ⟨s, hs⟩ := w225853 _ (n + 1) (by
      rw [h, hF, zero_sub]
      exact (dvd_mul_of_dvd_left w831456 _).neg_right)
    rw [hs, w702889, zero_mul]
  have hc0 : c = 0 := by
    have h := congrArg π hA
    rw [w260178, map_add, w029106, zero_add, map_mul, hc, mul_assoc, mul_comm w, hact, ← mul_assoc,
      ← map_mul] at h
    exact (mul_eq_zero.mp (w651705 _ h.symm)).resolve_right hAx
  rw [hc0, map_zero, zero_mul] at hc
  obtain ⟨B, hB⟩ := w522916 Φ G
  have hφ : ψ (C (Φ.eval G)) = ψ Φ - ψ (X - C G) * ψ B := by
    conv_rhs => rw [hB]
    rw [map_add, map_mul]
    ring
  obtain ⟨r, hr⟩ : (X - C x) ^ n ∣ Φ.eval G := w920522 (by
    rw [← w225531, hφ]
    exact dvd_sub w893981 (dvd_mul_of_dvd_left w729037 _))
  have hrx : r.eval x ≠ 0 := by
    have w183632 : ψ Φ ≠ 0 := fun h => by
      rw [h, PowerSeries.order_zero] at hΦ
      exact ENat.top_ne_natCast n hΦ
    have h1 := PowerSeries.coeff_order w183632
    rw [hΦ, ENat.toNat_natCast] at h1
    have h2 : PowerSeries.coeff n (ψ (X - C G) * ψ B) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left w831456 _) n n.lt_succ_self
    have h3 := congrArg (PowerSeries.coeff n) hφ
    rw [map_sub, h2, sub_zero, hr, C_mul, map_mul, C_pow, map_pow, w421116,
      PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, w225531,
      w434669] at h3
    rw [h3]
    exact h1
  have w579870 : d = 0 := by
    have h := congrArg π hB
    rw [w135175, map_add, map_mul, hc, zero_mul, add_zero, hr, C_mul, map_mul, C_pow, hd, mul_assoc,
      mul_comm w, hact, evalEval_C, ← mul_assoc, ← map_mul] at h
    exact (mul_eq_zero.mp (w651705 _ h.symm)).resolve_right hrx
  rw [w579870, map_zero, zero_mul] at hd
  obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective K I w
  obtain ⟨A', hA'⟩ := w522916 p G
  have hpn : PowerSeries.X ^ n ∣ ψ p := (hmem p).mp (by rw [hp]; exact hw)
  have hq : ψ (C (p.eval G)) = ψ p - ψ (X - C G) * ψ A' := by
    conv_rhs => rw [hA']
    rw [map_add, map_mul]
    ring
  obtain ⟨s, hs⟩ := w225853 _ n (by rw [hq]; exact dvd_sub hpn (dvd_mul_of_dvd_left w729037 _))
  apply w492100
  rw [← hp, hA', map_add, map_mul, hc, zero_mul, add_zero, hs, hd, zero_mul]

end w439130.v648205.w308999
