import Mathlib

set_option autoImplicit false
noncomputable section
namespace w299695.w681898
open MvPolynomial
variable {k F ν ι σ : Type} [Field k] [CommRing F] [Algebra k F]

theorem w949280 (G : ℕ → Submodule k F) [SetLike.GradedMonoid G] {B : F} {z : σ → F} {e d : ℕ} (hB : B ∈ G e)
    (hz : ∀ a, B * z a ∈ G e) {P : MvPolynomial σ k} (hP : P.totalDegree ≤ d) : B ^ d * aeval z P ∈ G (d * e) := by
  rw [aeval_def, eval₂_eq, Finset.mul_sum]
  refine sum_mem fun m hm => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ((le_totalDegree hm).trans hP)
  have := SetLike.mul_mem_graded (SetLike.prod_mem_graded G (F := m.support) (fun a => m a • e) (fun a => (B * z a) ^ m a)
    fun a _ => SetLike.pow_mem_graded _ (hz a)) (SetLike.pow_mem_graded r hB)
  rw [mul_left_comm, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  convert this using 1
  · simp only [smul_eq_mul, Finsupp.sum, add_mul, Finset.sum_mul]
  · simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.sum, pow_add]
    ring

theorem v459462 [Fintype σ] (G : ℕ → Submodule k F) [SetLike.GradedMonoid G] {l z : σ → F} {e : ℕ} (hl : ∀ a, l a ∈ G e)
    (hz : ∀ a, l a * z a ∈ G e) : ∏ a, l a ∈ G (Fintype.card σ * e) ∧ ∀ a, (∏ a, l a) * z a ∈ G (Fintype.card σ * e) := by
  classical
  refine ⟨by simpa using SetLike.prod_mem_graded G (F := Finset.univ) (fun _ => e) l fun a _ => hl a, fun a => ?_⟩
  have := SetLike.prod_mem_graded G (F := Finset.univ) (fun _ => e)
    (fun a' => l a' * if a' = a then z a else 1) fun a' _ => by
      by_cases h : a' = a
      · simpa [h] using hz a
      · simpa [h] using hl a'
  rw [Finset.prod_mul_distrib] at this
  simpa using this

variable (k) in
def w938601 (y : ν → F) (e : ℕ) : Submodule k F := (restrictTotalDegree ν k e).map (aeval y).toLinearMap
variable {y : ν → F} {e e' : ℕ}
theorem w444818 {z : F} : z ∈ w938601 k y e ↔ ∃ P : MvPolynomial ν k, P.totalDegree ≤ e ∧ aeval y P = z := by
  simp [w938601, mem_restrictTotalDegree]
instance : SetLike.GradedMonoid (w938601 k y) where
  one_mem := w444818.2 ⟨1, by simp, map_one _⟩
  mul_mem _ _ _ _ h h' := by
    obtain ⟨P, h1, rfl⟩ := w444818.1 h
    obtain ⟨Q, h2, rfl⟩ := w444818.1 h'
    exact w444818.2 ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add h1 h2), map_mul _ _ _⟩
theorem w773697 (h : e ≤ e') {z : F} (hz : z ∈ w938601 k y e) : z ∈ w938601 k y e' :=
  w444818.2 ((w444818.1 hz).imp fun _ h' => ⟨h'.1.trans h, h'.2⟩)
theorem w505065 (a : ν) : y a ∈ w938601 k y 1 := w444818.2 ⟨X a, by simp, aeval_X _ _⟩

theorem w693765 {t : ι → F} {x : F} {b : ℕ} {P : MvPolynomial (Option ι) k} (h0 : P ≠ 0) (hb : P.totalDegree ≤ b)
    (h : aeval (fun o : Option ι => o.elim x t) P = 0) : ∃ c : ℕ → MvPolynomial ι k, c b ≠ 0 ∧ (∀ i, (c i).totalDegree ≤ b) ∧
      aeval t (c b) * x ^ b = -∑ i : Fin b, aeval t (c i) * x ^ (i : ℕ) := by
  have e : ∀ P : MvPolynomial (Option ι) k, aeval (fun o : Option ι => o.elim x t) P =
      (optionEquivLeft k ι P).eval₂ (aeval t : MvPolynomial ι k →ₐ[k] F) x := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp [optionEquivLeft_C]
    | add P Q hP hQ => simp [hP, hQ]
    | mul_X P s hP => cases s <;> simp [hP, optionEquivLeft_X_none, optionEquivLeft_X_some]
  have hq : optionEquivLeft k ι P ≠ 0 := by simpa using h0
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le
    ((natDegree_optionEquivLeft k P).trans_le ((degreeOf_le_totalDegree P none).trans hb))
  refine ⟨(optionEquivLeft k ι P * Polynomial.X ^ r).coeff, ?_, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_mul_X_pow]
    exact Polynomial.leadingCoeff_ne_zero.2 hq
  · rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    exacts [(totalDegree_coeff_optionEquivLeft_le _ _ P _).trans hb, by simp]
  · have : (optionEquivLeft k ι P * Polynomial.X ^ r).eval₂ (aeval t : MvPolynomial ι k →ₐ[k] F) x = 0 := by
      rw [Polynomial.eval₂_mul, ← e, h, zero_mul]
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_mul_X_pow _ hq, Finset.sum_range_succ, Finset.sum_range] at this
    exact eq_neg_of_add_eq_zero_right this

variable [Fintype ν] [Fintype ι] [Fintype σ]

theorem w609506 (hp : (RingHom.ker (aeval y : MvPolynomial ν k →ₐ[k] F)).IsPrime) (j : ι → ν)
    (hi : ∀ P : MvPolynomial ι k, aeval (y ∘ j) P = 0 → P = 0) {b : ℕ} (hb : 0 < b)
    (hr : ∀ a, ∃ P : MvPolynomial (Option ι) k, P ≠ 0 ∧ P.totalDegree ≤ b ∧
      aeval (fun o : Option ι => o.elim (y a) (y ∘ j)) P = 0) (e : ℕ) :
    Module.finrank k (w938601 k y e) ≤ b ^ Fintype.card ν * (e * (Fintype.card ν * b) + 1) ^ Fintype.card ι := by
  classical
  choose c c1 c2 w915672 using fun a => (hr a).elim fun P h => w693765 h.1 h.2.1 h.2.2
  let W : ℕ → Submodule k F := fun H =>
    .span k {x | ∃ r ∈ w938601 k (y ∘ j) H, ∃ α : ν → Fin b, x = r * ∏ a, y a ^ (α a : ℕ)}
  let G : ℕ → Submodule k F := fun H =>
    { carrier := {r | ∀ H', ∀ x ∈ W H', r * x ∈ W (H + H')}
      add_mem' := fun h h' H' x hx => by rw [add_mul]; exact add_mem (h H' x hx) (h' H' x hx)
      zero_mem' := fun H' x _ => by rw [zero_mul]; exact zero_mem _
      smul_mem' := fun s r h H' x hx => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (h H' x hx) }
  haveI : SetLike.GradedMonoid G :=
    { one_mem := fun H' x hx => by rwa [one_mul, zero_add]
      mul_mem := fun _ _ _ _ h h' H' x hx => by rw [mul_assoc, add_assoc]; exact h _ _ (h' H' x hx) }
  have hG : ∀ r, (∀ H', ∀ r' ∈ w938601 k (y ∘ j) H', ∀ α : ν → Fin b, r * (r' * ∏ a, y a ^ (α a : ℕ)) ∈ W (b + H')) → r ∈ G b :=
    fun r h H' => (Submodule.span_le (p := (W (b + H')).comap (LinearMap.mulLeft k r))).2 (by
      rintro _ ⟨r', hr', α, rfl⟩
      exact h H' r' hr' α)
  have hc : ∀ a i H', ∀ r' ∈ w938601 k (y ∘ j) H', ∀ α : ν → Fin b,
      aeval (y ∘ j) (c a i) * (r' * ∏ a, y a ^ (α a : ℕ)) ∈ W (b + H') := fun a i H' r' hr' α =>
    Submodule.subset_span ⟨_, SetLike.mul_mem_graded (w444818.2 ⟨_, c2 a i, rfl⟩) hr', α, (mul_assoc _ _ _).symm⟩
  obtain ⟨h1, h2⟩ := v459462 G (l := fun a => aeval (y ∘ j) (c a b)) (z := y) (fun a => hG _ (hc a b)) fun a =>
    hG _ fun H' r' hr' α => by
      have hu : ∀ i : Fin b, ∏ a', y a' ^ (Function.update α a i a' : ℕ) =
          y a ^ (i : ℕ) * ∏ a' ∈ Finset.univ.erase a, y a' ^ (α a' : ℕ) := fun i => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun a' h => by rw [Function.update_of_ne (Finset.ne_of_mem_erase h)])
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      rcases (Nat.succ_le_of_lt (α a).2).eq_or_lt with h | h
      · have := neg_mem (sum_mem (S := W (b + H')) (t := Finset.univ) fun (i : Fin b) _ =>
          hc a i H' r' hr' (Function.update α a i))
        convert this using 1
        have e1 : y a ^ b = y a * y a ^ (α a : ℕ) := by rw [← pow_succ']; exact congrArg _ h.symm
        calc _ = aeval (y ∘ j) (c a b) * y a ^ b * (r' * ∏ a' ∈ Finset.univ.erase a, y a' ^ (α a' : ℕ)) := by rw [e1]; ring
          _ = _ := by
            rw [w915672, neg_mul, Finset.sum_mul]
            exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [hu]; ring)
      · convert hc a b H' r' hr' (Function.update α a ⟨_, h⟩) using 1
        rw [hu, pow_succ]
        ring
  set H := e * (Fintype.card ν * b)
  let v : (ν → Fin b) × (ι → Fin (H + 1)) → F := fun p => (∏ i, y (j i) ^ (p.2 i : ℕ)) * ∏ a, y a ^ (p.1 a : ℕ)
  have hW : W H ≤ Submodule.span k (Set.range v) := Submodule.span_le.2 (by
    rintro _ ⟨r, hr, α, rfl⟩
    obtain ⟨P, hP, rfl⟩ := w444818.1 hr
    rw [aeval_def, eval₂_eq', Finset.sum_mul]
    refine sum_mem fun m hm => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α, fun i => ⟨m i, Nat.lt_succ_of_le
      ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hP))⟩), rfl⟩))
  haveI := FiniteDimensional.span_of_finite k (Set.finite_range v)
  refine (LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.mulLeft k ((∏ a, aeval (y ∘ j) (c a b)) ^ e)).restrict (q := .span k (Set.range v)) fun z hz => ?_)
    ((injective_iff_map_eq_zero _).2 fun z hz => ?_)).trans ((finrank_range_le_card v).trans_eq (by simp))
  · obtain ⟨P, hP, rfl⟩ := w444818.1 hz
    have := w949280 G h1 h2 hP 0 1
      (Submodule.subset_span ⟨1, SetLike.one_mem_graded _, fun _ => ⟨0, hb⟩, by simp⟩)
    rw [mul_one] at this
    exact hW this
  · obtain ⟨P, -, hP⟩ := w444818.1 z.2
    have : rename j ((∏ a, c a b) ^ e) * P ∈ RingHom.ker (aeval y : MvPolynomial ν k →ₐ[k] F) := by
      rw [RingHom.mem_ker, map_mul, aeval_rename, map_pow, map_prod, hP]
      exact congrArg Subtype.val hz
    refine Subtype.ext (hP.symm.trans ((hp.mem_or_mem this).resolve_left fun h => ?_))
    exact pow_ne_zero e (Finset.prod_ne_zero_iff.2 fun a _ => c1 a) (hi _ ((aeval_rename _ _ _).symm.trans h))

variable (k y) in
def w297251 (e : ℕ) (z : F) : Prop := ∃ B ∈ w938601 k y e, B ∈ nonZeroDivisors F ∧ B * z ∈ w938601 k y e

omit [Fintype ν] in
theorem w297251.mono {z : F} (h : w297251 k y e z) (he : e ≤ e') : w297251 k y e' z :=
  h.imp fun _ h => ⟨w773697 he h.1, h.2.1, w773697 he h.2.2⟩
omit [Fintype ν] in
theorem w297251.v927822 {z : σ → F} (h : ∀ a, w297251 k y e (z a)) : ∃ B ∈ w938601 k y (Fintype.card σ * e), B ∈ nonZeroDivisors F ∧
    ∀ a, B * z a ∈ w938601 k y (Fintype.card σ * e) := by
  choose B h1 h2 h3 using h
  exact ⟨_, (v459462 _ h1 h3).1, _root_.prod_mem fun a _ => h2 a, (v459462 _ h1 h3).2⟩
omit [Fintype ν] in
theorem w297251.v185148 {z : σ → F} (h : ∀ a, w297251 k y e (z a)) {d : ℕ} {P : MvPolynomial σ k} (hP : P.totalDegree ≤ d) :
    w297251 k y (d * (Fintype.card σ * e)) (aeval z P) := by
  obtain ⟨B, h1, h2, h3⟩ := w297251.v927822 h
  exact ⟨B ^ d, SetLike.pow_mem_graded d h1, pow_mem h2 d, w949280 _ h1 h3 hP⟩
omit [Fintype ν] in
theorem w297251.v964276 {f f' z : F} (h : w297251 k y e f) (h' : w297251 k y e' f') (h0 : f' ∈ nonZeroDivisors F) (hz : f' * z = f) :
    w297251 k y (e + e') z := by
  obtain ⟨B, a1, a2, a3⟩ := h
  obtain ⟨B', w747348, w583709, w462446⟩ := h'
  refine ⟨_, SetLike.mul_mem_graded a1 w462446, mul_mem a2 (mul_mem w583709 h0), ?_⟩
  convert SetLike.mul_mem_graded a3 w747348 using 1
  rw [← hz]
  ring

theorem w424925 {A K n : ℕ} (hG : ∀ e, Module.finrank k (w938601 k y e) ≤ A * (e * K + 1) ^ n) (hn : Fintype.card σ = n + 1)
    {z : σ → F} (h : ∀ a, w297251 k y e (z a)) : ∃ P : MvPolynomial σ k, P ≠ 0 ∧
      P.totalDegree ≤ (n + 1) * (A * ((n + 1) * ((n + 1) * e) * K + 1) ^ n) ∧ aeval z P = 0 := by
  classical
  obtain ⟨B, h1, h2, h3⟩ := w297251.v927822 h
  rw [hn] at h1 h3
  obtain ⟨D, hD⟩ : ∃ D, D = A * ((n + 1) * ((n + 1) * e) * K + 1) ^ n := ⟨_, rfl⟩
  rw [← hD]
  let m : (σ → Fin (D + 1)) → σ →₀ ℕ := fun γ => Finsupp.equivFunOnFinite.symm fun a => γ a
  have hm : ∀ γ, (monomial (m γ) (1 : k)).totalDegree ≤ (n + 1) * D := fun γ => by
    rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ fun _ => rfl, ← hn]
    exact Finset.sum_le_card_nsmul _ _ D fun a _ => Nat.lt_succ_iff.1 (γ a).2
  haveI : FiniteDimensional k (w938601 k y ((n + 1) * D * ((n + 1) * e))) := Module.Finite.map _ _
  obtain ⟨c, c1, γ, c2⟩ := Fintype.not_linearIndependent_iff.1 fun
      (hl : LinearIndependent k fun γ => (⟨_, w949280 _ h1 h3 (hm γ)⟩ : w938601 k y _)) => by
    have h4 := hl.fintype_card_le_finrank.trans (hG _)
    rw [Fintype.card_fun, Fintype.card_fin, hn, pow_succ'] at h4
    have h5 : A * ((n + 1) * D * ((n + 1) * e) * K + 1) ^ n ≤ D * (D + 1) ^ n := by
      calc _ ≤ A * (((n + 1) * ((n + 1) * e) * K + 1) * (D + 1)) ^ n := by
            gcongr
            nlinarith [Nat.zero_le ((n + 1) * ((n + 1) * e) * K)]
        _ = _ := by rw [mul_pow, ← mul_assoc, ← hD]
    have := Nat.le_of_mul_le_mul_right (h4.trans h5) (by positivity)
    omega
  refine ⟨∑ γ, c γ • monomial (m γ) 1, fun h0 => c2 ?_, totalDegree_finsetSum_le fun γ _ =>
    (totalDegree_smul_le _ _).trans (hm γ), (pow_mem h2 ((n + 1) * D)).1 _ ?_⟩
  · have hi : ∀ γ', m γ' = m γ ↔ γ' = γ := fun γ' => ⟨fun h => funext fun a => Fin.ext (DFunLike.congr_fun h a), congrArg m⟩
    simpa [coeff_sum, coeff_monomial, hi] using congrArg (fun P : MvPolynomial σ k => P.coeff (m γ)) h0
  · have := congrArg Subtype.val c1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at this
    simpa only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm] using this

end w299695.w681898
