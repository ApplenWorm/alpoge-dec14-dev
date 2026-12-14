module
public import P.M28860
import P.M88644

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial w439130.V.w618655 w351061

section Norm

variable {σ : Type}

private def w661807 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w572046 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : w661807 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem w983077 (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w572046 (support_add (p := P) (q := Q)),
    w572046 (Finset.subset_union_left (s₂ := Q.support)),
    w572046 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem w396325 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w661807 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (w983077 _ _).trans (Nat.add_le_add_left ih _)

private theorem w502933 (m : σ →₀ ℕ) (c : ℤ) : w661807 (monomial m c) = c.natAbs := by
  classical
  rw [w572046 support_monomial_subset, Finset.sum_singleton]
  simp

private theorem w027250 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  classical
  rw [Finsupp.sum]
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

private theorem w474258 {m : σ →₀ ℕ} {i : σ} (hi : m i ≠ 0) :
    ((m - Finsupp.single i 1).sum fun _ e => e) + 1 = m.sum fun _ e => e := by
  have h : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  conv_rhs => rw [← h]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private theorem w424286 (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 ∧
      w661807 (pderiv i P) ≤ w661807 P * P.totalDegree := by
  classical
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    by_cases hi : m i = 0
    · simp [hi]
    · have h1 := w474258 hi
      have h2 := le_totalDegree hm
      by_cases hc : P.coeff m * (m i : ℤ) = 0
      · simp [hc]
      · rw [totalDegree_monomial _ hc]
        omega
  · refine (w396325 _ _).trans ?_
    calc ∑ m ∈ P.support, w661807 (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * P.totalDegree := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [w502933, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((w027250 m i).trans (le_totalDegree hm))
      _ = w661807 P * P.totalDegree := by rw [w661807, Finset.sum_mul]

private theorem w374053 (i : σ) (P : MvPolynomial σ ℤ) (j : ℕ) :
    ((pderiv i)^[j] P).totalDegree ≤ P.totalDegree - j ∧
      w661807 ((pderiv i)^[j] P) ≤ w661807 P * P.totalDegree ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := w424286 i ((pderiv i)^[j] P)
    refine ⟨by omega, h2.trans ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul ih.2 (ih.1.trans (Nat.sub_le _ _))

end Norm

section Root

variable {τ K : Type} [Field K]

private def w355305 (y : τ → K) : MvPolynomial (Option τ) ℤ →ₐ[ℤ] Polynomial K :=
  aeval fun o : Option τ => o.elim Polynomial.X fun i => Polynomial.C (y i)

private theorem w555646 (y : τ → K) (P : MvPolynomial (Option τ) ℤ) :
    Polynomial.derivative (w355305 y P) = w355305 y (pderiv none P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w355305]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [w355305, Derivation.leibniz, hp] at * <;> ring

private theorem w250570 (y : τ → K) (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (w355305 y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w355305]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p o hp => cases o <;> simp [w355305, hp] at *

private theorem w509246 [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (w355305 y) := by
  have h : w355305 y = (Polynomial.mapAlgHom (aeval y)).comp (optionEquivLeft ℤ τ).toAlgHom := by
    refine MvPolynomial.algHom_ext fun o => ?_
    cases o <;> simp [w355305, optionEquivLeft_X_none, optionEquivLeft_X_some]
  rw [h, AlgHom.coe_comp, Polynomial.coe_mapAlgHom]
  refine (Polynomial.map_injective _ fun p q hpq => ?_).comp (optionEquivLeft ℤ τ).injective
  refine map_injective _ (algebraMap ℤ ℚ).injective_int (hy ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

private theorem w719369 (y : τ → K) (P : MvPolynomial (Option τ) ℤ)
    (j : ℕ) : Polynomial.derivative^[j] (w355305 y P) = w355305 y ((pderiv none)^[j] P) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      w555646]

private theorem w605388 [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (hx : w854558 g y x) :
    ∃ R : MvPolynomial (Option τ) ℤ, v992012 ((g + 1) ^ 2) R ∧
      aeval (fun o : Option τ => o.elim x y) R = 0 ∧
      aeval (fun o : Option τ => o.elim x y) (pderiv none R) ≠ 0 := by
  obtain ⟨H, w152520, w954584, w708344⟩ := hx
  set q := w355305 y H
  have hq : q ≠ 0 := fun h => w152520 (w509246 hy (h.trans (map_zero _).symm))
  have w453135 : ∀ j, (Polynomial.derivative^[j] q).eval x =
      aeval (fun o : Option τ => o.elim x y) ((pderiv none)^[j] H) := fun j => by
    rw [w719369, w250570]
  set m := q.rootMultiplicity x
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq).mpr (by
    rw [Polynomial.IsRoot, w250570]; exact w708344)
  have w585416 : aeval (fun o : Option τ => o.elim x y) ((pderiv none)^[m] H) ≠ 0 := by
    rw [← w453135, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq)
  have hsucc : (pderiv none)^[m] H = pderiv none ((pderiv none)^[m - 1] H) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Function.iterate_succ_apply']
  obtain ⟨w795580, hnorm⟩ := w374053 none H (m - 1)
  have w575453 : m ≤ g := by
    by_contra hlt
    have h0 : ((pderiv none)^[m - 1] H).totalDegree = 0 := by have := w954584.1; omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [hsucc, h0, pderiv_C, map_zero] at w585416
    exact w585416 rfl
  have hsize : g + g * g ≤ (g + 1) ^ 2 := by nlinarith
  have hg2 : g ≤ (g + 1) ^ 2 := by nlinarith
  refine ⟨(pderiv none)^[m - 1] H, ⟨w795580.trans ((Nat.sub_le _ _).trans (w954584.1.trans hg2)), ?_⟩, ?_,
    by rwa [← hsucc]⟩
  · change w661807 _ ≤ _
    calc w661807 ((pderiv none)^[m - 1] H) ≤ 2 ^ g * g ^ g := by
          refine hnorm.trans (Nat.mul_le_mul w954584.2 ?_)
          exact (Nat.pow_le_pow_left w954584.1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ 2 ^ g * (2 ^ g) ^ g :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2 ^ (g + g * g) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ ((g + 1) ^ 2) := Nat.pow_le_pow_right (by omega) hsize
  · rw [← w453135]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)

end Root

section Laws

variable {σ : Type}

private theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

private theorem w002415 (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, hC, -⟩ := w951798 σ σ g g 0 0
  simpa using hC 1 (by simp [Nat.one_le_two_pow])

private theorem w231464 (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.1

private theorem w480969 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) : v992012 g (-P) := by
  obtain ⟨-, -, -, -, hneg, -⟩ := w951798 σ σ g g P P
  exact hneg hP

private theorem w996726 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g Q) :
    v992012 (g + 1) (P + Q) := by
  obtain ⟨-, -, -, -, -, w081924, -⟩ := w951798 σ σ g g P Q
  exact w081924 hP hQ

private theorem w248387 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := w951798 σ σ g g' P Q
  exact hmul hP hQ

private theorem w954167 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (i : σ) :
    v992012 (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := w951798 σ σ g g P P
  exact hpd hP i

private theorem w903527 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P)
    (f : σ → τ) : v992012 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, w994600, -⟩ := w951798 σ τ g g P P
  exact w994600 hP f

private theorem w383737 {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) ∧ v992012 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, w217862, -⟩ := w951798 σ ι g g 0 0
  exact w217862 s f hf

private theorem w975226 {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial σ ℤ)) (hM : ∀ i j, v992012 g (M i j)) :
    v992012 (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, w557112, -⟩ := w951798 σ ι g g 0 0
  exact w557112 M hM

end Laws

section Chain

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

omit [DecidableEq ι] in
private theorem w936188 (D : Derivation ℚ K K) (v : ι → K) (P : MvPolynomial ι ℤ) :
    D (aeval v P) = ∑ j, aeval v (pderiv j P) * D (v j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_mul, Finset.sum_add_distrib]
    have w240005 : ∑ j, aeval v p * aeval v ((Pi.single j 1 : ι → MvPolynomial ι ℤ) n) * D (v j) =
        aeval v p * D (v n) := by
      rw [Finset.sum_eq_single n (fun j _ hj => by simp [Ne.symm hj])
        (fun h => absurd (Finset.mem_univ n) h)]
      simp
    rw [w240005, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)

private def w207200 (den num : ι → MvPolynomial ι ℤ) (A : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ b, pderiv b A * num b * ∏ b' ∈ Finset.univ.erase b, den b'

private theorem w367568 (x : ι → K) (D : Derivation ℚ K K) (den num : ι → MvPolynomial ι ℤ)
    (hden : ∀ b, aeval x (den b) * D (x b) = aeval x (num b)) (A : MvPolynomial ι ℤ) :
    aeval x (∏ b, den b) * D (aeval x A) = aeval x (w207200 den num A) := by
  rw [w936188, Finset.mul_sum, w207200, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hΔ : aeval x (∏ b, den b) =
      aeval x (den b) * ∏ b' ∈ Finset.univ.erase b, aeval x (den b') := by
    rw [map_prod]
    exact (Finset.mul_prod_erase _ (fun b => aeval x (den b)) (Finset.mem_univ b)).symm
  rw [hΔ, map_mul, map_mul, map_prod, ← hden b]
  ring

private theorem w579641 (x : ι → K) (D : Derivation ℚ K K) (den num : ι → MvPolynomial ι ℤ)
    (hden : ∀ b, aeval x (den b) * D (x b) = aeval x (num b)) {A B : MvPolynomial ι ℤ} {u : K}
    (hu : aeval x B * u = aeval x A) :
    aeval x (B * B * ∏ b, den b) * D u =
      aeval x (B * w207200 den num A - A * w207200 den num B) := by
  have h1 := w367568 x D den num hden A
  have h2 := w367568 x D den num hden B
  have hl : D (aeval x A) = aeval x B * D u + u * D (aeval x B) := by
    rw [← hu, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rw [map_sub, map_mul, map_mul, map_mul, map_mul]
  linear_combination aeval x B * h1 - aeval x A * h2 -
    aeval x B * aeval x (∏ b, den b) * hl - aeval x (∏ b, den b) * D (aeval x B) * hu

private theorem w493253 {den num : ι → MvPolynomial ι ℤ} {A : MvPolynomial ι ℤ}
    {h s c : ℕ} (hc : Fintype.card ι ≤ c) (hden : ∀ b, v992012 s (den b))
    (hnum : ∀ b, v992012 s (num b)) (hA : v992012 h A) :
    v992012 (2 * h + s + c * s + c) (w207200 den num A) := by
  have w220495 : ∀ b ∈ (Finset.univ : Finset ι),
      v992012 (2 * h + s + c * s) (pderiv b A * num b * ∏ b' ∈ Finset.univ.erase b, den b') := by
    intro b _
    have hp := (w383737 (Finset.univ.erase b) den fun b' _ => hden b').2
    have hcard : (Finset.univ.erase b).card ≤ c := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]; omega
    refine w586498 ?_ (w248387 (w248387 (w954167 hA b) (hnum b)) hp)
    have := Nat.mul_le_mul_right s hcard
    omega
  have hsum := (w383737 _ _ w220495).1
  refine w586498 ?_ hsum
  rw [Finset.card_univ]
  omega

end Chain

private theorem w718078 {a : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G') (g : ℕ) :
    (g + 2) ^ 100 ≤ G' g := by
  obtain ⟨⟨-, hG⟩, w571671⟩ := hS
  have w424931 : ∀ b, b ≤ G b := fun b =>
    le_trans (by
      unfold w522146
      calc b ≤ a + b + 2 := by omega
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _) (hG b)
  have w547274 : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact w424931 _)
  have h1 : G g ≤ G' g := by
    refine le_trans ?_ (w571671 g)
    rw [Function.iterate_succ_apply]
    exact w547274 8 (G g)
  have h2 : (g + 2) ^ 100 ≤ w522146 a g := by
    unfold w522146
    calc (g + 2) ^ 100 ≤ (g + 2) ^ (a + 10) ^ 2 :=
          Nat.pow_le_pow_right (by omega)
            ((show 100 = 10 ^ 2 by norm_num).trans_le (Nat.pow_le_pow_left (by omega) 2))
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) _
  exact h2.trans ((hG g).trans h1)

private theorem w169921 (g c : ℕ) (hc : c ≤ g + 1) :
    let W := 4 * g + 2 + 2 * (g + 1) ^ 2 + c * (2 * (g + 1) ^ 2) + c
    W + c * (W + c) ≤ (g + 2) ^ 100 := by
  intro W
  have hs : c * (2 * (g + 1) ^ 2) ≤ 2 * (g + 2) ^ 3 := by
    calc c * (2 * (g + 1) ^ 2) ≤ (g + 2) * (2 * (g + 2) ^ 2) := by
          apply Nat.mul_le_mul (by omega)
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2 * (g + 2) ^ 3 := by ring
  have w344415 : 2 * (g + 1) ^ 2 ≤ 2 * (g + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hN : 2 ≤ g + 2 := by omega
  have hN2 : (g + 2) * 2 ≤ (g + 2) ^ 2 := by nlinarith
  have w360284 : (g + 2) ^ 2 * 2 ≤ (g + 2) ^ 3 := by nlinarith
  have hW : W ≤ 7 * (g + 2) ^ 3 := by
    simp only [W]; nlinarith
  have w673740 : c * (W + c) ≤ (g + 2) * (8 * (g + 2) ^ 3) := by
    apply Nat.mul_le_mul (by omega); nlinarith
  have h4 : (g + 2) ^ 4 * 16 ≤ (g + 2) ^ 8 := by
    have : 16 ≤ (g + 2) ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left hN _
    calc (g + 2) ^ 4 * 16 ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_left _ this
      _ = (g + 2) ^ 8 := by ring
  have w376869 : (g + 2) ^ 8 ≤ (g + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)
  have hA : W + c * (W + c) ≤ (g + 2) ^ 4 * 16 := by
    have e1 : (g + 2) * (8 * (g + 2) ^ 3) = 8 * (g + 2) ^ 4 := by ring
    have e2 : 7 * (g + 2) ^ 3 ≤ 7 * (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  omega

theorem w993786 : w426908 w821595 := by
  intro a G G' hS g P T hP
  have w619423 := w718078 hS g
  obtain ⟨hMr, hind, halg, -⟩ := hP
  have hR : ∀ b, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, v992012 ((g + 1) ^ 2) R ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) R = 0 ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (pderiv none R) ≠ 0 :=
    fun b => w605388 hind (halg b)
  refine ⟨hR, fun hD => ?_⟩
  choose R hRb w221876 hR1 using hR
  have w107972 : ∀ b (Q : MvPolynomial (Option (Fin P.n)) ℤ),
      aeval P.x (rename (fun o : Option (Fin P.n) => o.elim b T) Q) =
        aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) Q := by
    intro b Q
    have hcomp : P.x ∘ (fun o : Option (Fin P.n) => o.elim b T) =
        fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
      funext o
      cases o <;> rfl
    rw [aeval_rename, hcomp]
  set den : Fin (P.M + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun b => rename (fun o : Option (Fin P.n) => o.elim b T) (pderiv none (R b)) with w664369
  set num : Fin P.n → Fin (P.M + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun j b => -rename (fun o : Option (Fin P.n) => o.elim b T) (pderiv (some j) (R b))
    with w592099
  have w567160 : ∀ b, aeval P.x (den b) ≠ 0 := fun b => by
    simp only [w664369]
    rw [w107972]
    exact hR1 b
  have w647932 : aeval P.x (∏ b, den b) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b _ => w567160 b
  have hdx : ∀ j b, aeval P.x (den b) * P.w107538 j (P.x b) = aeval P.x (num j b) := by
    intro j b
    simp only [w664369, w592099, map_neg, w107972]
    have h := w936188 (P.w107538 j)
      (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (R b)
    have hD' : ∀ i, P.w107538 j (P.x (T i)) = if i = j then 1 else 0 := fun i => hD i j
    rw [w221876 b, map_zero, Fintype.sum_option] at h
    simp only [Option.elim_none, Option.elim_some, Function.comp_apply, hD', mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    linear_combination -h
  have hs : ∀ j b, v992012 (2 * (g + 1) ^ 2) (den b) ∧ v992012 (2 * (g + 1) ^ 2) (num j b) :=
    fun j b => ⟨w903527 (w954167 (hRb b) _) _,
      w480969 (w903527 (w954167 (hRb b) _) _)⟩
  have hn : P.n ≤ P.M + 1 := by
    have hinj : Function.Injective T := fun i i' h => hind.injective (by simp [h])
    simpa using Fintype.card_le_of_injective T hinj
  have w240261 := w169921 g (P.M + 1) (by omega)
  simp only at w240261
  have hderiv : ∀ (u : P.K) (j : Fin P.n) (A B : MvPolynomial (Fin (P.M + 1)) ℤ),
      v992012 g A → v992012 g B → aeval P.x B * u = aeval P.x A →
      v992012 (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1))
        (B * w207200 den (num j) A - A * w207200 den (num j) B) ∧
      v992012 (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1))
        (B * B * ∏ b, den b) ∧
      aeval P.x (B * B * ∏ b, den b) * P.w107538 j u =
        aeval P.x (B * w207200 den (num j) A - A * w207200 den (num j) B) := by
    intro u j A B hA hB hu
    have w970366 := w493253 (den := den) (num := num j) (c := P.M + 1) (by simp)
      (fun b => (hs j b).1) (fun b => (hs j b).2) hA
    have w536415 := w493253 (den := den) (num := num j) (c := P.M + 1) (by simp)
      (fun b => (hs j b).1) (fun b => (hs j b).2) hB
    have hΔ := (w383737 Finset.univ den fun b _ => (hs j b).1).2
    rw [Finset.card_univ, Fintype.card_fin] at hΔ
    have hsub := w996726 (w248387 hB w970366) (w480969 (w248387 hA w536415))
    rw [← sub_eq_add_neg] at hsub
    refine ⟨w586498 ?_ hsub, w586498 ?_ (w248387 (w248387 hB hB) hΔ),
      w579641 P.x (P.w107538 j) den (num j) (hdx j) hu⟩
    · omega
    · omega
  refine ⟨fun u j hu => ?_, fun u hu => ?_⟩
  · obtain ⟨A, B, hA, hB, hB0, w955620⟩ := hu
    obtain ⟨hN, w547519, heq⟩ := hderiv u j A B hA hB w955620
    refine ⟨_, _, w586498 ?_ hN, w586498 ?_ w547519, ?_, heq⟩
    · omega
    · omega
    · simp only [map_mul]
      exact mul_ne_zero (mul_ne_zero hB0 hB0) w647932
  · choose A B hA hB hB0 w955620 using hu
    by_cases hz : ∃ i, aeval P.x (A i) = 0
    · obtain ⟨i, hi⟩ := hz
      have hu0 : u i = 0 := by
        have := w955620 i
        rw [hi] at this
        exact (mul_eq_zero.mp this).resolve_left (hB0 i)
      have hL : P.w965591 u = 0 := by
        unfold Pair.w965591
        exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hu0]
      rw [hL]
      exact ⟨0, 1, w231464 _, w002415 _, by simp, by simp⟩
    · push Not at hz
      set N : Matrix (Fin P.n) (Fin P.n) (MvPolynomial (Fin (P.M + 1)) ℤ) :=
        Matrix.of fun i j => B i * w207200 den (num j) (A i) - A i * w207200 den (num j) (B i)
        with w204067
      set q : Fin P.n → MvPolynomial (Fin (P.M + 1)) ℤ := fun i => B i * (∏ b, den b) * A i
        with w603913
      have w190203 : ∀ i, aeval P.x (q i) ≠ 0 := fun i => by
        simp only [w603913, map_mul]
        exact mul_ne_zero (mul_ne_zero (hB0 i) w647932) (hz i)
      have hentry : ∀ i j, P.w107538 j (u i) / u i = (aeval P.x (q i))⁻¹ * aeval P.x (N i j) := by
        intro i j
        obtain ⟨-, -, h1⟩ := hderiv (u i) j (A i) (B i) (hA i) (hB i) (w955620 i)
        have hui : u i ≠ 0 := by
          intro h0
          apply hz i
          rw [← w955620 i, h0, mul_zero]
        have w908940 := w955620 i
        have hBi := hB0 i
        simp only [w204067, w603913, Matrix.of_apply, map_mul] at h1 ⊢
        rw [← h1, ← w908940]
        field_simp
      have hL : P.w965591 u =
          (∏ i, (aeval P.x (q i))⁻¹) * (N.map (aeval P.x)).det := by
        rw [← Matrix.det_mul_column]
        unfold Pair.w965591
        congr 1
        ext i j
        simp [hentry]
      refine ⟨N.det, ∏ i, q i, ?_, ?_, ?_, ?_⟩
      · have w285842 : ∀ i j, v992012
            (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (N i j) :=
          fun i j => (hderiv (u i) j (A i) (B i) (hA i) (hB i) (w955620 i)).1
        refine w586498 ?_ (w975226 N w285842)
        rw [Fintype.card_fin]
        have := Nat.mul_le_mul hn (Nat.add_le_add_left hn
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)))
        omega
      · have hqb : ∀ i ∈ (Finset.univ : Finset (Fin P.n)), v992012
            (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (q i) := by
          intro i _
          have hΔ := (w383737 Finset.univ den fun b _ =>
            (w903527 (w954167 (hRb b) none) _ :
              v992012 (2 * (g + 1) ^ 2) (den b))).2
          rw [Finset.card_univ, Fintype.card_fin] at hΔ
          refine w586498 ?_ (w248387 (w248387 (hB i) hΔ) (hA i))
          omega
        refine w586498 ?_ (w383737 _ _ hqb).2
        rw [Finset.card_univ, Fintype.card_fin]
        have := Nat.mul_le_mul_right
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) hn
        have := Nat.mul_le_mul_left (P.M + 1) (Nat.le_add_right
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (P.M + 1))
        omega
      · rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => w190203 i
      · rw [hL, map_prod, AlgHom.map_det, ← mul_assoc, ← Finset.prod_mul_distrib,
          Finset.prod_eq_one (fun i _ => mul_inv_cancel₀ (w190203 i)), one_mul]
        rfl

end w439130.V.v817492
