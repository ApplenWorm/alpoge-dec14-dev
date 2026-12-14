import Mathlib
import P.M56924

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w629660

open Filter Topology

noncomputable section

theorem w802126 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.toEquiv.injective.countable
  exact Set.countable_coe_iff.mp this

theorem w678225 (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((w802126 L).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).isConnected.isPreconnected

theorem w845503 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have h := (L.differentiableOn_weierstrassP z hz).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  simpa [PeriodPair.deriv_weierstrassP] using h.hasDerivAt

theorem w848026 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L) (deriv (PeriodPair.derivWeierstrassP L) z) z :=
  ((L.differentiableOn_derivWeierstrassP z hz).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

theorem w616568 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z * (deriv (PeriodPair.derivWeierstrassP L) z -
      (6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2)) = 0 := by
  have hU : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have h1 := (w848026 L hz).pow 2
  have hp := w845503 L hz
  have h2 := (((hp.pow 3).const_mul (4 : ℂ)).sub (hp.const_mul L.g₂)).sub_const L.g₃
  have heq : (fun w => PeriodPair.derivWeierstrassP L w ^ 2) =ᶠ[𝓝 z]
      (fun w => 4 * PeriodPair.weierstrassP L w ^ 3 - L.g₂ * PeriodPair.weierstrassP L w - L.g₃) := by
    filter_upwards [hU] with w hw
    exact L.derivWeierstrassP_sq w hw
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simp only [Nat.cast_ofNat] at this
  linear_combination (1 / 2 : ℂ) * this

theorem w020994 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (PeriodPair.derivWeierstrassP L) z = 6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2 := by
  have hUo : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have w223204 : DifferentiableOn ℂ (deriv (PeriodPair.derivWeierstrassP L)) (L.lattice : Set ℂ)ᶜ :=
    fun w hw => ((L.analyticOnNhd_derivWeierstrassP w hw).deriv).differentiableAt.differentiableWithinAt
  have han : AnalyticOnNhd ℂ (fun w => deriv (PeriodPair.derivWeierstrassP L) w -
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2)) (L.lattice : Set ℂ)ᶜ := by
    refine DifferentiableOn.analyticOnNhd ?_ hUo
    exact w223204.sub (((L.differentiableOn_weierstrassP.pow 2).const_mul 6).sub_const _)
  by_contra w713276
  have hne' : deriv (PeriodPair.derivWeierstrassP L) z -
      (6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2) ≠ 0 := sub_ne_zero.2 w713276
  have w000881 : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 z] 0 := by
    filter_upwards [(han z hz).continuousAt.eventually_ne hne', hUo.mem_nhds hz] with w hw w616946
    exact (mul_eq_zero.1 (w616568 L w616946)).resolve_right hw
  have w579418 := (L.analyticOnNhd_derivWeierstrassP).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (w678225 L) hz w000881
  have hc : ContinuousAt (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) 0 :=
    (continuousAt_id.pow 3).mul (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have ht : Tendsto (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) (𝓝[≠] 0) (𝓝 0) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simpa using this
  have w342257 : Tendsto (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) (𝓝[≠] 0) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    have hmem : (↑L.lattice \ {(0 : ℂ)})ᶜ ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)
    filter_upwards [hmem, self_mem_nhdsWithin] with w hw hw0
    have w492100 : w ≠ 0 := hw0
    have w188908 : w ∉ L.lattice := by
      intro h; exact hw ⟨h, w492100⟩
    have hd := L.derivWeierstrassPExcept_def (0 : L.lattice) w
    have w333658 := w579418 w188908
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, sub_zero] at hd w333658
    rw [hd, w333658, zero_add]
    field_simp
  exact two_ne_zero (tendsto_nhds_unique w342257 ht)

theorem w612658 {n : ℕ} (X : ℂ → Fin n → ℂ) (X' : Fin n → ℂ) (ζ : ℂ)
    (hX : ∀ j, HasDerivAt (fun w => X w j) (X' j) ζ) (P : MvPolynomial (Fin n) ℂ) :
    HasDerivAt (fun w => MvPolynomial.eval (X w) P)
      (∑ j, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv j P) * X' j) ζ := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const ζ a
  | add p q hp hq =>
    simpa [map_add, Finset.sum_add_distrib, add_mul] using hp.fun_add hq
  | mul_X p j hp =>
    have h := hp.mul (hX j)
    have hs : ∑ i, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv i (p * MvPolynomial.X j)) * X' i =
        (∑ i, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv i p) * X' i) * X ζ j +
          MvPolynomial.eval (X ζ) p * X' j := by
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
        MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · simp
    rw [hs]
    simpa [map_mul, MvPolynomial.eval_X] using hp.fun_mul (hX j)

section w760293

variable {l : ℂ} (Λ : w733392.w556726.v885827 l)

theorem w103010 (i : Fin 4) (x : ℂ) :
    Polynomial.eval x (Polynomial.derivative (Λ.w249014 i)) =
      3 * (x + w733392.v150566 l / 3) ^ 2 - (Λ.w683382 i).g₂ / 4 := by
  simp only [w733392.w556726.v885827.w249014, w733392.w556726.w069397, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C]
  simp

theorem w563531 (x : Fin 8 → ℂ) (a : w733392.w556726.w704041) (q : Polynomial ℂ) :
    MvPolynomial.eval x (Polynomial.aeval a q) = Polynomial.eval (MvPolynomial.eval x a) q := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x : w733392.w556726.w704041 →ₐ[ℂ] ℂ) a q
  rw [← MvPolynomial.coe_aeval_eq_eval, ← Polynomial.coe_aeval_eq_eval]
  exact h.symm

theorem w799296 (s : Finset (Fin 4)) (D : Fin 4 → Derivation ℂ w733392.w556726.w704041 w733392.w556726.w704041)
    (P : w733392.w556726.w704041) : (∑ i ∈ s, D i) P = ∑ i ∈ s, D i P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem w533036 (x : Fin 8 → ℂ) (v : Fin 4 → ℂ) (P : w733392.w556726.w704041) :
    MvPolynomial.eval x (Λ.w269440 v P) = ∑ i, v i * (2 * x (Fin.natAdd 4 i) *
        MvPolynomial.eval x (MvPolynomial.pderiv (Fin.castAdd 4 i) P) +
      Polynomial.eval (x (Fin.castAdd 4 i)) (Polynomial.derivative (Λ.w249014 i)) *
        MvPolynomial.eval x (MvPolynomial.pderiv (Fin.natAdd 4 i) P)) := by
  rw [w733392.w556726.v885827.w269440, w799296, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Derivation.smul_apply, w733392.w556726.v885827.w175369, Derivation.add_apply, smul_eq_mul]
  simp [MvPolynomial.smul_eval, w563531, w733392.w556726.w139685, w733392.w556726.w491099]
  ring

theorem w678854 (z v : Fin 4 → ℂ) (ζ : ℂ) (h : ∀ i, z i + ζ * v i ∉ (Λ.w683382 i).lattice)
    (P : w733392.w556726.w704041) :
    HasDerivAt (fun w => MvPolynomial.eval (Λ.v034202 fun i => z i + w * v i) P)
      (MvPolynomial.eval (Λ.v034202 fun i => z i + ζ * v i) (Λ.w269440 v P)) ζ := by
  have w745081 : ∀ i, HasDerivAt (fun w : ℂ => z i + w * v i) (v i) ζ := fun i => by
    simpa using ((hasDerivAt_id ζ).mul_const (v i)).const_add (z i)
  let X' : Fin 8 → ℂ := Fin.addCases (motive := fun _ => ℂ)
    (fun i => v i * PeriodPair.derivWeierstrassP (Λ.w683382 i) (z i + ζ * v i))
    (fun i => v i * (3 * PeriodPair.weierstrassP (Λ.w683382 i) (z i + ζ * v i) ^ 2 - (Λ.w683382 i).g₂ / 4))
  have hX : ∀ j, HasDerivAt (fun w => Λ.v034202 (fun i => z i + w * v i) j) (X' j) ζ := by
    intro j
    refine Fin.addCases (m := 4) (n := 4)
      (motive := fun j => HasDerivAt (fun w => Λ.v034202 (fun i => z i + w * v i) j) (X' j) ζ)
      (fun i => ?_) (fun i => ?_) j
    · simp only [w733392.w556726.v885827.v034202, Fin.addCases_left, w733392.w556726.v885827.v617636, X']
      have := ((w845503 _ (h i)).comp ζ (w745081 i)).sub_const (w733392.v150566 l / 3)
      simpa [Function.comp_def, mul_comm] using this
    · simp only [w733392.w556726.v885827.v034202, Fin.addCases_right, w733392.w556726.v885827.v325544, X']
      have := ((w848026 _ (h i)).comp ζ (w745081 i)).div_const 2
      rw [w020994 _ (h i)] at this
      exact this.congr_deriv (by ring)
  convert w612658 _ X' ζ hX P using 1
  have hs : ∀ g : Fin 8 → ℂ, ∑ j, g j =
      ∑ i : Fin 4, g (Fin.castAdd 4 i) + ∑ i : Fin 4, g (Fin.natAdd 4 i) :=
    fun g => by exact Fin.sum_univ_add (a := 4) (b := 4) g
  rw [w533036, hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [w733392.w556726.v885827.v034202, Fin.addCases_left, Fin.addCases_right, X', w733392.w556726.v885827.v617636,
    w733392.w556726.v885827.v325544, w103010]
  ring

def w752047 (z v : Fin 4 → ℂ) : Set ℂ := {w | ∀ i, z i + w * v i ∉ (Λ.w683382 i).lattice}

theorem w560645 (z v : Fin 4 → ℂ) : IsOpen (w752047 Λ z v) := by
  have : w752047 Λ z v = ⋂ i, (fun w : ℂ => z i + w * v i) ⁻¹' ((Λ.w683382 i).lattice : Set ℂ)ᶜ := by
    ext w; simp [w752047]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    ((Λ.w683382 i).isClosed_lattice.isOpen_compl).preimage (by fun_prop)

theorem w544494 (z v : Fin 4 → ℂ) (P : w733392.w556726.w704041) (k : ℕ) : ∀ ζ ∈ w752047 Λ z v,
    iteratedDeriv k (fun w => MvPolynomial.eval (Λ.v034202 fun i => z i + w * v i) P) ζ =
      MvPolynomial.eval (Λ.v034202 fun i => z i + ζ * v i) ((⇑(Λ.w269440 v))^[k] P) := by
  induction k with
  | zero => intro ζ _; simp
  | succ k ih =>
    intro ζ hζ
    rw [iteratedDeriv_succ]
    have w000881 : iteratedDeriv k (fun w => MvPolynomial.eval (Λ.v034202 fun i => z i + w * v i) P)
        =ᶠ[𝓝 ζ] fun w => MvPolynomial.eval (Λ.v034202 fun i => z i + w * v i) ((⇑(Λ.w269440 v))^[k] P) := by
      filter_upwards [(w560645 Λ z v).mem_nhds hζ] with w hw using ih w hw
    rw [w000881.deriv_eq, (w678854 Λ z v ζ hζ _).deriv, Function.iterate_succ_apply']

theorem w757101 (z v : Fin 4 → ℂ) (P : w733392.w556726.w704041) :
    DifferentiableOn ℂ (fun w => MvPolynomial.eval (Λ.v034202 fun i => z i + w * v i) P) (w752047 Λ z v) :=
  fun ζ hζ => (w678854 Λ z v ζ hζ P).differentiableAt.differentiableWithinAt

end w760293

end

end w733392.w556726.w629660
