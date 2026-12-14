import Mathlib
import P.M14070
import P.M40863
import P.M27417
import P.M90807

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.C

open Polynomial UpperHalfPlane

noncomputable section

namespace w575666

theorem w825903 : Countable (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  Function.Injective.countable
    (f := fun (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) => (γ : Matrix (Fin 2) (Fin 2) ℤ) i j)
    (fun _a _b h => Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))

theorem w128342 (w137321 : w099071.P.w740084) (N : ℕ) (x : ℂ) :
    {y | w528275 N x y}.Countable := by
  have := w825903
  by_cases h : ∃ w416359 : ℍ, w796585 w416359 = x
  · obtain ⟨w416359, w551961⟩ := h
    have hsub : {y | w528275 N x y} ⊆
        Set.range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ => w478872 ((N : ℂ) * ((γ • w416359 : ℍ) : ℂ))) := by
      rintro y ⟨τ, τ', hτ', hx, hy⟩
      obtain ⟨γ, hγ⟩ := w137321 w416359 τ (w551961.trans hx)
      refine ⟨γ, ?_⟩
      show w478872 ((N : ℂ) * ((γ • w416359 : ℍ) : ℂ)) = y
      rw [← hγ, ← hτ', w018188, hy]
    exact (Set.countable_range _).mono hsub
  · have he : {y | w528275 N x y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨τ, τ', -, hx, -⟩
      exact h ⟨τ, hx.symm⟩
    rw [he]
    exact Set.countable_empty

theorem w467770 (w137321 : w099071.P.w740084) (w620031 : w099071.J.w108132) (N : ℕ) (hN : 1 ≤ N) (x : ℂ) :
    {y | w528275 N x y}.Finite := by
  obtain ⟨Φ, -, hΦ⟩ := w620031 N hN
  have w181343 : {y | w528275 N x y} = {y | (Φ.map (evalRingHom x)).IsRoot y} := by
    ext y
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, map_evalRingHom_eval, hΦ]
  have w713276 : Φ.map (evalRingHom x) ≠ 0 := by
    intro h0
    apply not_countable_complex
    have : (Set.univ : Set ℂ) = {y | w528275 N x y} := by
      rw [w181343]
      ext y
      simp [h0]
    rw [this]
    exact w128342 w137321 N x
  rw [w181343]
  exact Polynomial.finite_setOfPred_isRoot w713276

end w575666

theorem w950010
    (w320672 : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), w528275 N x y → w528275 N (σ x) (σ y))
    (w821773 : v739701) : w668849 := by
  intro N x y hxy hx
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact absurd hxy (w684496 _ _)
  have hfin := w575666.w467770 w099071.J.w851056 w099071.J.w697772 N hN x
  have w275887 : IsAlgebraic (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y := by
    by_contra w592256
    have hinf : (Set.range (fun m : ℤ => y + (m : ℂ))).Infinite :=
      Set.infinite_range_of_injective (fun a b h => by simpa using h)
    apply hinf
    apply hfin.subset
    rintro _ ⟨m, rfl⟩
    obtain ⟨σ, hσ⟩ := w821773 (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y w592256 m
    have w507174 : σ x = x :=
      σ.commutes (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ :
        IntermediateField.adjoin ℚ ({x} : Set ℂ))
    have h2 : w528275 N (σ x) (σ y) := w320672 (σ : ℂ →+* ℂ) N x y hxy
    rw [w507174, hσ] at h2
    exact h2
  have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ ({x} : Set ℂ)) :=
    IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  exact w275887.restrictScalars ℚ

end

end w099071.C


namespace w099071.C

open Polynomial

noncomputable section

theorem w701578 : w370804 := by
  intro k _ _ Φ
  classical
  let cs : Finset ℂ :=
    Φ.support.biUnion (fun i => (Φ.coeff i).support.image (fun l => (Φ.coeff i).coeff l))
  let W : Submodule k ℂ := Submodule.span k (cs : Set ℂ)
  have hmem : ∀ i l, (Φ.coeff i).coeff l ∈ W := by
    intro i l
    by_cases h : (Φ.coeff i).coeff l = 0
    · rw [h]
      exact W.zero_mem
    · apply Submodule.subset_span
      have hi : i ∈ Φ.support := by
        rw [mem_support_iff]
        intro h'
        apply h
        rw [h', coeff_zero]
      have hl : l ∈ (Φ.coeff i).support := mem_support_iff.2 h
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨l, hl, rfl⟩⟩)
  have hfd : FiniteDimensional k W := FiniteDimensional.span_finset k cs
  let w188202 := Module.finBasis k W
  let f : ℕ → ℕ → Fin (Module.finrank k W) → k := fun i l j => w188202.repr ⟨_, hmem i l⟩ j
  have w029106 : ∀ i l j, (Φ.coeff i).coeff l = 0 → f i l j = 0 := by
    intro i l j h
    have h0 : (⟨_, hmem i l⟩ : W) = 0 := Subtype.ext h
    simp only [f, h0, map_zero, Finsupp.zero_apply]
  let Ψ : Fin (Module.finrank k W) → Polynomial (Polynomial k) := fun j =>
    ∑ i ∈ Φ.support, monomial i (∑ l ∈ (Φ.coeff i).support, monomial l (f i l j))
  have hΨ : ∀ j i l, ((Ψ j).coeff i).coeff l = f i l j := by
    intro j i l
    have h1 : (Ψ j).coeff i = if i ∈ Φ.support then
        ∑ l ∈ (Φ.coeff i).support, monomial l (f i l j) else 0 := by
      simp only [Ψ, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
    rw [h1]
    split_ifs with hi
    · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hl
      · rfl
      · exact (w029106 i l j (notMem_support_iff.1 hl)).symm
    · rw [coeff_zero]
      refine (w029106 i l j ?_).symm
      rw [notMem_support_iff.1 hi, coeff_zero]
  refine ⟨Module.finrank k W, fun j => (w188202 j : ℂ), Ψ, ?_, ?_⟩
  · exact w188202.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · ext i l
    have key : (Φ.coeff i).coeff l = ∑ j, f i l j • (w188202 j : ℂ) := by
      calc (Φ.coeff i).coeff l = ((⟨_, hmem i l⟩ : W) : ℂ) := rfl
        _ = ((∑ j, w188202.repr ⟨_, hmem i l⟩ j • w188202 j : W) : ℂ) := by rw [w188202.sum_repr]
        _ = ∑ j, f i l j • (w188202 j : ℂ) := by
          rw [Submodule.coe_sum]
          rfl
    rw [key]
    simp only [finsetSum_coeff, coeff_C_mul, w211169, coe_mapRingHom, coeff_map, hΨ,
      Algebra.smul_def]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end w099071.C


namespace w099071.C

open Polynomial UpperHalfPlane

noncomputable section

namespace w575666

theorem w913349 (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => evalEval z.1 z.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => evalEval z.1 z.2 (monomial n a)) = fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [evalEval, eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem w343136 (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℂ, w ∈ algebraicClosure ℚ ℂ ∧ dist w z < ε := by
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨q, w094685, w423175⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
  refine ⟨(p : ℂ) + (q : ℂ) * Complex.I, ?_, ?_⟩
  · have hI : Complex.I ∈ algebraicClosure ℚ ℂ := by
      refine mem_algebraicClosure_iff.2 ⟨X ^ 2 + C 1, (monic_X_pow_add_C 1 two_ne_zero).ne_zero, ?_⟩
      simp
    exact add_mem (SubfieldClass.ratCast_mem _ p) (mul_mem (SubfieldClass.ratCast_mem _ q) hI)
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |((p : ℂ) + (q : ℂ) * Complex.I - z).re| < ε / 2 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_lt]
      constructor <;> linarith
    have h2 : |((p : ℂ) + (q : ℂ) * Complex.I - z).im| < ε / 2 := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_lt]
      constructor <;> linarith
    linarith

theorem w385724 : IsOpen v017302 := isOpen_lt continuous_const Complex.continuous_im

theorem w874942 : Convex ℝ v017302 := by
  intro u hu v w573381 a b ha hb hab
  show 0 < (a • u + b • v).im
  have hu' : 0 < u.im := hu
  have hv' : 0 < v.im := w573381
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases ha.lt_or_eq with ha' | ha'
  · nlinarith
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hv'

theorem w650427 : ∀ s ⊆ v017302, IsOpen s → IsOpen (w478872 '' s) := by
  have han : AnalyticOnNhd ℂ w478872 v017302 := (w099071.J.w191729.1.1).analyticOnNhd w385724
  rcases han.is_constant_or_isOpen w874942.isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := w099071.J.w124687 (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [w018188, hτ] at this
    simp at this
  · exact h

end w575666

theorem w779247 (hG : w668849) : w533548 := by
  intro N hN Φ hΦ q b Ψ hb w554030
  subst w554030
  intro x y
  constructor
  · rintro ⟨τ, τ', hτ', rfl, rfl⟩ j
    let g : ℂ → ℂ := fun u => evalEval (w478872 u) (w478872 ((N : ℂ) * u)) (w211169 w340002 (Ψ j))
    have hjc : ContinuousOn w478872 v017302 := (w099071.J.w191729.1.1).continuousOn
    have hmul : Set.MapsTo (fun u : ℂ => (N : ℂ) * u) v017302 v017302 := by
      intro u hu
      show 0 < ((N : ℂ) * u).im
      have hu' : 0 < u.im := hu
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos hN' hu'
    have hcont : ContinuousOn g v017302 :=
      (w575666.w913349 (w211169 w340002 (Ψ j))).comp_continuousOn
        (hjc.prodMk (hjc.comp (continuousOn_const.mul continuousOn_id) hmul))
    have w579418 : ∀ u ∈ v017302, g u = 0 := by
      by_contra w713276
      push Not at w713276
      obtain ⟨u0, hu0, hg0⟩ := w713276
      set s : Set ℂ := v017302 ∩ g ⁻¹' {0}ᶜ with w333378
      have hs : IsOpen s := hcont.isOpen_inter_preimage w575666.w385724 isOpen_compl_singleton
      have hopen := w575666.w650427 s Set.inter_subset_left hs
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (w478872 u0) ⟨u0, ⟨hu0, hg0⟩, rfl⟩
      obtain ⟨w, w996302, w721472⟩ := w575666.w343136 (w478872 u0) ε hε
      obtain ⟨u1, ⟨hu1, hg1⟩, hw⟩ := hball w721472
      have w826580 : 0 < u1.im := hu1
      have w399648 : 0 < ((N : ℂ) * u1).im := hmul hu1
      have hrel : w528275 N (w478872 u1) (w478872 ((N : ℂ) * u1)) := by
        refine ⟨UpperHalfPlane.mk u1 w826580, UpperHalfPlane.mk _ w399648, ?_, ?_, ?_⟩
        · simp only
        · rw [← w018188, UpperHalfPlane.coe_mk]
        · rw [← w018188, UpperHalfPlane.coe_mk]
      have hx1 : w478872 u1 ∈ algebraicClosure ℚ ℂ := hw ▸ w996302
      have hy1 : w478872 ((N : ℂ) * u1) ∈ algebraicClosure ℚ ℂ := w970675 hG N _ _ hrel hx1
      have w133111 := (hΦ _ _).2 hrel
      have w264725 := (w472758 w340002 b Ψ hb ⟨_, hx1⟩ ⟨_, hy1⟩).1 w133111 j
      apply hg1
      show evalEval (w478872 u1) (w478872 ((N : ℂ) * u1)) (w211169 w340002 (Ψ j)) = 0
      have he := w662735 w340002 ⟨_, hx1⟩ ⟨_, hy1⟩ (Ψ j)
      rw [w264725, map_zero] at he
      exact he
    have h0 := w579418 (τ : ℂ) τ.im_pos
    have w813094 : w478872 ((N : ℂ) * (τ : ℂ)) = w796585 τ' := by rw [← hτ', w018188]
    show evalEval (w796585 τ) (w796585 τ') (w211169 w340002 (Ψ j)) = 0
    rw [← w813094, ← w018188]
    exact h0
  · intro h
    rw [← hΦ, evalEval_finsetSum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [evalEval_mul, h j, mul_zero]

theorem w785365
    (w320672 : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), w528275 N x y → w528275 N (σ x) (σ y))
    (w821773 : v739701) : w534748 :=
  w350807 w099071.J.w697772 w701578 (w779247 (w950010 w320672 w821773))

end

end w099071.C

