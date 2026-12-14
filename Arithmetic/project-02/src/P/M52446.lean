import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w235088

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K]

theorem w263539 (hM : w458836) (hR : w420554) (Q : w877358 k K) {a : K} (ha : a ≠ 0) :
    Q.v494659 1 a ↔ a ∈ Q.R ∧ a⁻¹ ∉ Q.R := by
  rw [hR k K Q a, hR k K Q a⁻¹, Q.w428718 ha, Q.w428718 ha, Q.w428718 (inv_ne_zero ha),
    Q.w926864 hM ha]
  omega

theorem w235817 (hM : w458836) (Q : w877358 k K) {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, Q.v494659 0 (f i)) : Q.v494659 0 (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inr (by simp [Q.v976526 hM])
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have := Q.w058150 hM (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rwa [add_zero] at this

theorem w830022 (hM : w458836) (Q : w877358 k K) {n : ℤ} {a : K} (ha : Q.v494659 n a) (m : ℕ) :
    Q.v494659 (m * n) (a ^ m) := by
  induction m with
  | zero => exact Or.inr (by simp [Q.v976526 hM])
  | succ m ih =>
    rw [pow_succ]
    have := Q.w058150 hM ih ha
    convert this using 1
    push_cast
    ring

theorem w996014 (hM : w458836) (Q : w877358 k K) {a : K} (ha : Q.v494659 1 a) {m : ℕ} (hm : 0 < m) :
    Q.v494659 1 (a ^ m) := by
  have h1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  exact Q.w826404 (by linarith) (w830022 hM Q ha m)

theorem w264515 (w512847 : w660009) (hD : w465028) (hP : w653838) {a : K}
    (ha : ∀ c : k, a ≠ algebraMap k K c) : ∃ Q : w877358 k K, Q.v494659 1 a := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  by_contra hno
  have hle : ∀ Q : w877358 k K, Q.v121985 a ≤ 0 := fun Q => by
    by_contra hpos
    exact hno ⟨Q, (Q.w428718 ha0).2 (by omega)⟩
  obtain ⟨hfin, w937357⟩ := hP k K a ha
  have w795580 := hD k K a ha0
  have h1 : (w902588.v964276 k a).w438562 = -(w902588.v964276 k a).v957260 := by
    unfold w902588.v211053.w438562 w902588.v211053.v957260
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [v432712 w512847 ha0 Q]
    exact max_eq_right (by linarith [hle Q])
  have h2 : 0 < Module.finrank (IntermediateField.adjoin k {a}) K := Module.finrank_pos
  omega

theorem w220892 (hC : w325526) (hV : Val.v602443) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : v782116 X b) {w : ℕ} (hw : 0 < w) {φ : K} (hφ : φ ∈ X.R w 0) (l : Fin s)
    (y : w877358 k K) (hy : y.v494659 1 (X.x - algebraMap k K (b l))) : y.v494659 1 (φ * v809484 X b ^ w) := by
  obtain ⟨w592256, -, -, -, hO⟩ := hV.w308158 k K X s b hB
  obtain ⟨-, -, hK, -, w222182⟩ := (hO y).2 (b l) hy
  have w162481 := (hC.w335429 k K _ φ).1 hφ y
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at w162481
  rw [hK] at w162481
  have w713276 : X.x - algebraMap k K (b l) ≠ 0 := by
    intro h
    apply w592256
    rw [sub_eq_zero.mp h]
    exact isAlgebraic_algebraMap _
  have he : 1 ≤ y.v121985 (X.x - algebraMap k K (b l)) := (y.w428718 w713276).1 hy
  have w450383 : v809484 X b = (X.x - algebraMap k K (b l)) *
      ∏ j ∈ Finset.univ.erase l, (X.x - algebraMap k K (b j)) :=
    (Finset.mul_prod_erase _ (fun i => X.x - algebraMap k K (b i)) (Finset.mem_univ l)).symm
  have hd : y.v494659 (y.v121985 (X.x - algebraMap k K (b l))) (v809484 X b) := by
    rw [w450383]
    have := y.w058150 hC.w633397 (Or.inr le_rfl : y.v494659 (y.v121985 (X.x - algebraMap k K (b l))) _)
      (w235817 hC.w633397 y (Finset.univ.erase l) (fun j => X.x - algebraMap k K (b j)) fun j hj =>
        Or.inr (w222182 (b j) fun h => (Finset.ne_of_mem_erase hj) (hB.inj h)).symm.le)
    rwa [add_zero] at this
  have := y.w058150 hC.w633397 w162481 (w830022 hC.w633397 y hd w)
  refine y.w826404 ?_ this
  have hw1 : (1 : ℤ) ≤ w := by exact_mod_cast hw
  have w633072 : -((w : ℤ) * (y.v121985 (X.x - algebraMap k K (b l)) - 1)) +
      (w : ℤ) * y.v121985 (X.x - algebraMap k K (b l)) = w := by ring
  omega

end w235088

theorem w235088 : w063029 := by
  intro hC hV K _ _ _ X s b hB w i hw hi φ hφ l
  classical
  obtain ⟨w592256, hfd, -, -, -⟩ := hV.w308158 w687479 K X s b hB
  have : FiniteDimensional (IntermediateField.adjoin w687479 {X.x}) K := hfd
  have w582616 : IntermediateField.adjoin w687479 {X.x} ≠ ⊥ := by
    intro h
    have hx : X.x ∈ IntermediateField.adjoin w687479 {X.x} :=
      IntermediateField.mem_adjoin_simple_self w687479 X.x
    rw [h, IntermediateField.mem_bot] at hx
    obtain ⟨c, hc⟩ := hx
    exact w592256 (hc ▸ isAlgebraic_algebraMap c)
  have : w030724 w687479 (IntermediateField.adjoin w687479 {X.x}) :=
    (hC.w603287 w687479 K _ w582616).1
  have ha0 : ∀ c : w687479, X.x - algebraMap w687479 K (b l) ≠ algebraMap w687479 K c := by
    intro c hc
    apply w592256
    have : X.x = algebraMap w687479 K (c + b l) := by rw [map_add, ← hc]; ring
    rw [this]
    exact isAlgebraic_algebraMap _
  have hane : X.x - algebraMap w687479 K (b l) ≠ 0 := by simpa using ha0 0
  obtain ⟨Q, hQ⟩ := w235088.w264515 hC.w907986 hC.w962636 hC.w438562 ha0
  let g := IntermediateField.AdjoinSimple.gen w687479 X.x
  let u : IntermediateField.adjoin w687479 {X.x} := g - algebraMap w687479 _ (b l)
  have hu : algebraMap (IntermediateField.adjoin w687479 {X.x}) K u =
      X.x - algebraMap w687479 K (b l) := by
    simp only [u, g, map_sub, IntermediateField.AdjoinSimple.algebraMap_gen]
    rw [← IsScalarTower.algebraMap_apply]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact hane hu.symm
  let P := Q.v746011 (IntermediateField.adjoin w687479 {X.x})
  have w996371 := (w235088.w263539 hC.w633397 hC.w130204 Q hane).1 hQ
  have w257393 : ∀ Q' : w877358 w687479 K, Q'.v746011 (IntermediateField.adjoin w687479 {X.x}) = P →
      Q'.v494659 1 (X.x - algebraMap w687479 K (b l)) := by
    intro Q' hQ'
    have hR : ∀ z : IntermediateField.adjoin w687479 {X.x},
        algebraMap _ K z ∈ Q'.R ↔ algebraMap _ K z ∈ Q.R := by
      intro z
      have : z ∈ (Q'.v746011 (IntermediateField.adjoin w687479 {X.x})).R ↔ z ∈ P.R := by rw [hQ']
      simpa [P, w877358.v746011, ValuationSubring.mem_comap] using this
    rw [w235088.w263539 hC.w633397 hC.w130204 Q' hane, ← hu, ← map_inv₀, hR, hR, map_inv₀,
      hu]
    exact w996371
  have w734126 : P.v494659 1 u := by
    rw [w235088.w263539 hC.w633397 hC.w130204 P hu0]
    have h1 : u ∈ P.R ↔ algebraMap _ K u ∈ Q.R := by
      simp [P, w877358.v746011, ValuationSubring.mem_comap]
    have h2 : u⁻¹ ∈ P.R ↔ algebraMap _ K u⁻¹ ∈ Q.R := by
      simp [P, w877358.v746011, ValuationSubring.mem_comap]
    rw [h1, h2, map_inv₀, hu]
    exact w996371
  have hψ : ∀ Q' : w877358 w687479 K, Q'.v746011 (IntermediateField.adjoin w687479 {X.x}) = P →
      Q'.v494659 1 ((φ * v809484 X b ^ w) ^ i) := fun Q' h =>
    w235088.w996014 hC.w633397 Q'
      (w235088.w220892 hC hV X b hB hw hφ l Q' (w257393 Q' h)) hi
  have w107972 : ∀ Q' : w877358 w687479 K, Q'.v746011 (IntermediateField.adjoin w687479 {X.x}) = P →
      Q'.val ((φ * v809484 X b ^ w) ^ i) = 0 := fun Q' h =>
    Q'.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
      (by rw [map_zero, sub_zero]; exact hψ Q' h)
  obtain ⟨S, hS, w639332, w728137⟩ := hC.w454560 w687479 (IntermediateField.adjoin w687479 {X.x}) K P
    ((φ * v809484 X b ^ w) ^ i) (fun Q' h => Q'.w826404 (by norm_num) (hψ Q' h))
  have hd : 0 < Module.finrank (IntermediateField.adjoin w687479 {X.x}) K := Module.finrank_pos
  have w083233 : (LinearMap.mulLeft (IntermediateField.adjoin w687479 {X.x})
      ((φ * v809484 X b ^ w) ^ i)).charpoly.natDegree =
      Module.finrank (IntermediateField.adjoin w687479 {X.x}) K := LinearMap.charpoly_natDegree _
  have w295639 := LinearMap.charpoly_monic (LinearMap.mulLeft (IntermediateField.adjoin w687479 {X.x})
      ((φ * v809484 X b ^ w) ^ i))
  have hrhs : ∏ Q' ∈ S, (Polynomial.X - Polynomial.C (Q'.val ((φ * v809484 X b ^ w) ^ i))) ^
      Q'.w444202 (IntermediateField.adjoin w687479 {X.x}) =
      (Polynomial.X : w687479[X]) ^ ∑ Q' ∈ S, Q'.w444202 (IntermediateField.adjoin w687479 {X.x}) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun Q' hQ' => ?_
    rw [w107972 Q' ((hS Q').2 hQ'), map_zero, sub_zero]
  rw [hrhs] at w728137
  have w734129 : ∀ j, j ≤ Module.finrank (IntermediateField.adjoin w687479 {X.x}) K →
      P.val ((LinearMap.mulLeft (IntermediateField.adjoin w687479 {X.x})
        ((φ * v809484 X b ^ w) ^ i)).charpoly.coeff j) =
      ((Polynomial.X : w687479[X]) ^
        ∑ Q' ∈ S, Q'.w444202 (IntermediateField.adjoin w687479 {X.x})).coeff j := by
    intro j hj
    have := congrArg (fun p : w687479[X] => p.coeff j) w728137
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, w083233] at this
    rw [ite_eq_left (by omega)] at this
    exact this
  have htop := w734129 _ le_rfl
  rw [← w083233, w295639.coeff_natDegree, w083233, Polynomial.coeff_X_pow] at htop
  have w313712 : P.val (1 : IntermediateField.adjoin w687479 {X.x}) = 1 := by
    have := P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (1 : w687479)
    rwa [map_one] at this
  rw [w313712] at htop
  have hm : Module.finrank (IntermediateField.adjoin w687479 {X.x}) K =
      ∑ Q' ∈ S, Q'.w444202 (IntermediateField.adjoin w687479 {X.x}) := by
    by_contra w713276
    rw [ite_eq_right w713276] at htop
    exact one_ne_zero htop
  have hsub := w734129 (Module.finrank (IntermediateField.adjoin w687479 {X.x}) K - 1) (by omega)
  rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)] at hsub
  have htrace : Algebra.trace (IntermediateField.adjoin w687479 {X.x}) K ((φ * v809484 X b ^ w) ^ i) =
      -(LinearMap.mulLeft (IntermediateField.adjoin w687479 {X.x})
        ((φ * v809484 X b ^ w) ^ i)).charpoly.coeff
          (Module.finrank (IntermediateField.adjoin w687479 {X.x}) K - 1) := by
    have : Nonempty (Fin (Module.finrank (IntermediateField.adjoin w687479 {X.x}) K)) :=
      ⟨⟨0, hd⟩⟩
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace _ (Module.finBasis _ K),
      Matrix.trace_eq_neg_charpoly_coeff, LinearMap.charpoly_toMatrix, Fintype.card_fin]
    rfl
  have hc1 := P.w086193 hC.w701526
    (w639332 (Module.finrank (IntermediateField.adjoin w687479 {X.x}) K - 1))
  rw [hsub, map_zero, sub_zero] at hc1
  have w177318 : P.v494659 1 (Algebra.trace (IntermediateField.adjoin w687479 {X.x}) K
      ((φ * v809484 X b ^ w) ^ i)) := by
    rw [htrace]
    exact P.w621548 hC.w633397 hc1
  have w558393 := (hV.w110439 w687479 K X s b hB w φ hφ i).1
  obtain ⟨q, hq⟩ :=
    Polynomial.X_sub_C_dvd_sub_C_eval (a := b l) (p := v159054 X ((φ * v809484 X b ^ w) ^ i))
  have hrel : Polynomial.aeval g (v159054 X ((φ * v809484 X b ^ w) ^ i)) -
      algebraMap w687479 _ ((v159054 X ((φ * v809484 X b ^ w) ^ i)).eval (b l)) =
        u * Polynomial.aeval g q := by
    have := congrArg (Polynomial.aeval g) hq
    simpa [u, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using this
  have w939040 : g ∈ P.R := by
    have hu' : u ∈ P.R := (hC.w130204 w687479 _ P u).2 (P.w826404 (by norm_num) w734126)
    have : g = u + algebraMap w687479 _ (b l) := by simp [u]
    rw [this]
    exact add_mem hu' (P.w329091 (b l))
  have w255358 : Polynomial.aeval g q ∈ P.R := by
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (P.w329091 _) (pow_mem w939040 _)
  have w453650 : P.v494659 1 (u * Polynomial.aeval g q) := by
    have := P.w058150 hC.w633397 w734126 ((hC.w130204 w687479 _ P _).1 w255358)
    rwa [add_zero] at this
  rw [← hrel] at w453650
  have w070942 : Polynomial.aeval g (v159054 X ((φ * v809484 X b ^ w) ^ i)) =
      Algebra.trace (IntermediateField.adjoin w687479 {X.x}) K ((φ * v809484 X b ^ w) ^ i) := w558393
  rw [w070942] at w453650
  have hfin := P.w305260 hC.w633397 hC.w252861 w177318 w453650
  rw [sub_sub_cancel] at hfin
  exact P.w493646 hC.w041664 hfin

end w439130.w893729.w303889
