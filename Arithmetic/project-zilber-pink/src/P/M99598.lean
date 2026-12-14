module
public import P.M06289
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

noncomputable section

namespace w439130.w056416

open TopologicalSpace

variable {ι : Type}

private theorem w936188 [Fintype ι] {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (f : ι → A)
    (P : MvPolynomial ι ℂ) :
    D (MvPolynomial.aeval f P) = ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s P) * D (f s) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : ∑ s, MvPolynomial.aeval f (p * MvPolynomial.pderiv s (MvPolynomial.X i)) * D (f s) =
        MvPolynomial.aeval f p * D (f i) := by
      rw [Finset.sum_eq_single i (fun s _ hs => by rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hs)]; simp)
        (by simp)]
      simp
    simp only [MvPolynomial.pderiv_mul, map_add, add_mul, Finset.sum_add_distrib, h2]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    simp only [map_mul, MvPolynomial.aeval_X]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

private theorem w861601 {P : MvPolynomial ι ℂ} {s : ι} (h : MvPolynomial.pderiv s P ≠ 0) :
    (MvPolynomial.pderiv s P).totalDegree < P.totalDegree := by
  have key : ∀ m ∈ (MvPolynomial.pderiv s P).support, (m.sum fun _ e => e) < P.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm' : m + Finsupp.single s 1 ∈ P.support := MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm)
    have hle := MvPolynomial.le_totalDegree hm'
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
    omega
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h)
  rw [MvPolynomial.totalDegree]
  exact (Finset.sup_lt_iff (lt_of_le_of_lt (Nat.zero_le _) (key m hm))).2 key

private theorem w416635 {P : MvPolynomial ι ℂ} (h : P.totalDegree ≠ 0) :
    ∃ s, MvPolynomial.pderiv s P ≠ 0 := by
  obtain ⟨m, hm, hm0⟩ : ∃ m ∈ P.support, m ≠ 0 := by
    by_contra! H
    refine h (Nat.eq_zero_of_le_zero ?_)
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun m hm => by simp [H m hm]
  obtain ⟨s, hs⟩ : ∃ s, m s ≠ 0 := by
    by_contra! H
    exact hm0 (Finsupp.ext H)
  refine ⟨s, fun h0 => ?_⟩
  have hle : Finsupp.single s 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs)
  have hc := congrArg (fun q : MvPolynomial ι ℂ => q.coeff (m - Finsupp.single s 1)) h0
  rw [MvPolynomial.coeff_pderiv, tsub_add_cancel_of_le hle, AddMonoidAlgebra.coeff_zero] at hc
  exact mul_ne_zero (MvPolynomial.mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) hc

private theorem w234243 [Fintype ι] {U : Opens (ι → ℂ)} (hU : IsPreconnected (U : Set (ι → ℂ)))
    {a b : w999892 U} (h : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : U, a.1 x ≠ 0 := by
    by_contra! H
    exact ha (Subtype.ext (funext H))
  set S : Set (ι → ℂ) := {y | ∀ᶠ z in nhds y, w999892.v973109 b z = 0} with hS
  have hSo : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hxS : (x : ι → ℂ) ∈ S := by
    have hc : ContinuousAt (w999892.v973109 a) x := (w999892.w657559 a x.2).continuousAt
    have hax : w999892.v973109 a x ≠ 0 := by rwa [w999892.w748008]
    filter_upwards [hc.eventually_ne hax, U.isOpen.mem_nhds x.2] with z hz w453528
    have h1 : a.1 ⟨z, w453528⟩ * b.1 ⟨z, w453528⟩ = 0 := congrArg (fun k : w999892 U => k.1 ⟨z, w453528⟩) h
    have e1 := w999892.w748008 a ⟨z, w453528⟩
    have e2 := w999892.w748008 b ⟨z, w453528⟩
    change w999892.v973109 a z = _ at e1
    change w999892.v973109 b z = _ at e2
    rw [← e1, ← e2] at h1
    exact (mul_eq_zero.1 h1).resolve_left hz
  set T : Set (ι → ℂ) := {y | y ∈ U ∧ y ∉ S} with hT
  have w132871 : IsOpen T := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyU, hyS⟩
    obtain ⟨r, hr, w204459⟩ := Metric.isOpen_iff.1 U.isOpen y hyU
    refine ⟨r, hr, fun z hz => ⟨w204459 hz, fun w055033 => hyS ?_⟩⟩
    let B : Opens (ι → ℂ) := ⟨Metric.ball y r, Metric.isOpen_ball⟩
    have w873894 : Set.MapsTo id (B : Set (ι → ℂ)) U := fun w hw => w204459 hw
    have w000881 : ∀ᶠ w in nhds (⟨z, hz⟩ : B), w999892.v973109 b w.1 = 0 :=
      (continuous_subtype_val.continuousAt (x := (⟨z, hz⟩ : B))).eventually w055033
    have hg0 : w999892.v576004 id contDiffOn_id w873894 b = 0 :=
      w999892.w522625 (convex_ball y r) _ ⟨z, hz⟩ (by
        filter_upwards [w000881] with w hw
        exact (w999892.w748008 b ⟨w.1, w873894 w.2⟩).symm.trans hw)
    filter_upwards [Metric.ball_mem_nhds y hr] with w hw
    have hw0 : b.1 ⟨w, w204459 hw⟩ = 0 :=
      congrArg (fun k : w999892 B => k.1 ⟨w, hw⟩) hg0
    exact (w999892.w748008 b ⟨w, w204459 hw⟩).trans hw0
  have w264725 : ∀ y ∈ (U : Set (ι → ℂ)), y ∈ S := by
    by_contra! H
    obtain ⟨y, hyU, hyS⟩ := H
    obtain ⟨z, -, w055033, w650175⟩ := hU S T hSo w132871
      (fun w hw => by
        by_cases w945463 : w ∈ S
        exacts [Or.inl w945463, Or.inr ⟨hw, w945463⟩])
      ⟨x, x.2, hxS⟩ ⟨y, hyU, hyU, hyS⟩
    exact w650175.2 w055033
  apply Subtype.ext
  funext y
  change b.1 y = 0
  rw [← w999892.w748008]
  exact (w264725 y y.2).self_of_nhds

theorem w999892.w924973 {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : TopologicalSpace.Opens (ι → ℂ)} (hU : IsPreconnected (U : Set (ι → ℂ))) {f : ι → w999892 U}
    (hf : w999892.v882934 f ≠ 0) : AlgebraicIndependent ℂ f := by
  classical
  rw [algebraicIndependent_iff]
  by_contra! H
  obtain ⟨P₀, w427912, hP₀⟩ := H
  have hex : ∃ n, ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ MvPolynomial.aeval f P = 0 ∧ P.totalDegree = n :=
    ⟨_, P₀, hP₀, w427912, rfl⟩
  obtain ⟨P, hP, hPf, w773064⟩ := Nat.find_spec hex
  have w159613 : ∀ Q : MvPolynomial ι ℂ, Q ≠ 0 → MvPolynomial.aeval f Q = 0 → Nat.find hex ≤ Q.totalDegree :=
    fun Q hQ hQf => Nat.find_min' hex ⟨Q, hQ, hQf, rfl⟩
  have w795580 : P.totalDegree ≠ 0 := by
    intro h0
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0
    have hc : P.coeff 0 ≠ 0 := fun hc => hP (by rw [hC, hc, map_zero])
    rw [hC, MvPolynomial.aeval_C] at hPf
    have h1 : (1 : w999892 U) = 0 := by
      rw [← map_one (algebraMap ℂ (w999892 U)), ← inv_mul_cancel₀ hc, map_mul, hPf, mul_zero]
    exact hf (by rw [← mul_one (w999892.v882934 f), h1, mul_zero])
  obtain ⟨s, hs⟩ := w416635 w795580
  have w573381 : MvPolynomial.aeval f (MvPolynomial.pderiv s P) ≠ 0 := fun h0 => by
    have h1 := w159613 _ hs h0
    have h2 := w861601 hs
    omega
  let J : Matrix ι ι (w999892 U) := Matrix.of fun s t : ι => w999892.w459871 U (Pi.single t 1) (f s)
  have w441061 : J.transpose.mulVec (fun s => MvPolynomial.aeval f (MvPolynomial.pderiv s P)) = 0 := by
    funext t
    rw [Matrix.mulVec_transpose]
    simp only [Matrix.vecMul, dotProduct, J, Matrix.of_apply, Pi.zero_apply]
    rw [← w936188, hPf, map_zero]
  have w557112 := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors w441061 (i := s)
    (mem_nonZeroDivisors_iff_right.2 fun a ha => w234243 hU (by rw [mul_comm]; exact ha) w573381)
  rw [Matrix.det_transpose] at w557112
  exact hf w557112

end w439130.w056416
