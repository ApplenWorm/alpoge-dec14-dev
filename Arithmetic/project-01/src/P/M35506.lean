import Mathlib
import P.M24674
import P.M22680
import P.M72770
import P.M62630
import P.M05344

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.E.w937173

open MvPolynomial

noncomputable section

variable {w871030 : Type} [Field w871030] [CharZero w871030]

theorem v113546 {R : Type*} [CommSemiring R] [Algebra R w871030] (d : Derivation ℚ w871030 w871030)
    (hd : ∀ r : R, d (algebraMap R w871030 r) = 0) (η : Fin 10 → w871030) (G : MvPolynomial (Fin 10) R) :
    d (aeval η G) = ∑ j, aeval η (pderiv j G) * d (η j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [hd]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ j, aeval η (pderiv j (p * X n)) * d (η j) =
        η n * (aeval η (pderiv j p) * d (η j)) + aeval η p * (if n = j then d (η j) else 0) := by
      intro j
      rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X, Pi.single_apply]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hp, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), map_mul, aeval_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem w675226 (d : Derivation ℚ w871030 w871030) (r : ℤ) : d (algebraMap ℤ w871030 r) = 0 := by
  rw [eq_intCast]; exact d.map_intCast r

theorem w178565 {R : Type*} [CommSemiring R] (k : Fin 10) (p : MvPolynomial (Fin 10) R) :
    (pderiv k p).vars ⊆ p.vars := by
  classical
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨β, hβ, w175289⟩ := hi
  refine ⟨β + Finsupp.single k 1, ?_, ?_⟩
  · rw [mem_support_iff, coeff_pderiv] at hβ
    rw [mem_support_iff]
    intro h0; exact hβ (by rw [h0, zero_mul])
  · rw [Finsupp.mem_support_iff] at w175289 ⊢
    rw [Finsupp.add_apply]; omega

theorem w139033 (z : ℕ) (η : Fin 10 → w871030) (d : Derivation ℚ w871030 w871030) (k : Fin 10) (hk : k.val < z)
    (hd : w101243 z η d k) (p : MvPolynomial (Fin 10) ℤ) (hp : p.vars ⊆ w515026 z) :
    d (aeval η p) = aeval η (pderiv k p) := by
  classical
  rw [v113546 d (w675226 d) η p, Finset.sum_eq_single k]
  · rw [hd k hk, if_pos rfl, mul_one]
  · intro j _ hjk
    by_cases hj : j ∈ p.vars
    · have w261566 : j.val < z := by
        have := hp hj; simp only [w515026, Finset.mem_filter] at this; exact this.2
      rw [hd j w261566, if_neg hjk, mul_zero]
    · rw [pderiv_eq_zero_of_notMem_vars hj, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem w372606 (z δ : ℕ) {F : Type*} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030) (hG : w802876 z δ ξ m η) (i : Fin 10)
    (d d' : Derivation ℚ w871030 w871030) (hd : w101243 z η d i) (hd' : w101243 z η d' i) : d = d' := by
  obtain ⟨-, -, -, -, hfin, -, -⟩ := hG
  haveI := hfin
  haveI : Algebra.IsSeparable (w215002 z η) w871030 := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI := Algebra.FormallyEtale.of_isSeparable (w215002 z η) w871030
  apply w733392.G.w046542.w313728 ℚ (w215002 z η) w871030 d d'
  rintro ⟨a, ha⟩
  show d a = d' a
  have ha' : a ∈ IntermediateField.adjoin ℚ (η '' w009923 z) := ha
  clear ha
  induction ha' using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [hd j hj, hd' j hj]
  | algebraMap x => exact (d.map_algebraMap x).trans (d'.map_algebraMap x).symm
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]

omit [Field w871030] [CharZero w871030] in
theorem w743570 (z : ℕ) (η : Fin 10 → w871030) :
    Set.range (fun i : {i : Fin 10 // i.val < z} => η i.1) = η '' w009923 z := by
  ext x; simp [w009923]

theorem w674596 (D : Derivation ℤ w871030 w871030) (q : ℚ) : D (algebraMap ℚ w871030 q) = 0 := by
  have hden : ((q.den : ℕ) : w871030) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : ((q.den : ℕ) : w871030) * algebraMap ℚ w871030 q = ((q.num : ℤ) : w871030) := by
    rw [eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hden]
  have h2 := congrArg D h1
  rw [Derivation.leibniz, D.map_natCast, smul_zero, add_zero, D.map_intCast, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hden

def v886128 (D : Derivation ℤ w871030 w871030) : Derivation ℚ w871030 w871030 :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q x => by
        rw [Algebra.smul_def, D.leibniz, w674596 D q, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => D.leibniz a b)

theorem w587415 (D : Derivation ℤ w871030 w871030) (x : w871030) : v886128 D x = D x := rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w956973 (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030) (hG : w802876 z δ ξ m η) (i : Fin 10)
    (hi : i.val < z) : ∃ d : Derivation ℚ w871030 w871030, w101243 z η d i := by
  classical
  obtain ⟨-, hind, -, -, hfin, -, -⟩ := hG
  let ι := {i : Fin 10 // i.val < z}
  let x : ι → w871030 := fun i => η i.1
  let w452652 := Algebra.adjoin ℚ (Set.range x)
  let w881715 := IntermediateField.adjoin ℚ (Set.range x)
  have w539228 : FiniteDimensional w881715 w871030 := by
    show FiniteDimensional (IntermediateField.adjoin ℚ (Set.range x)) w871030
    rw [w743570]; exact hfin
  let e : MvPolynomial ι ℚ ≃ₐ[ℚ] w452652 := hind.aevalEquiv
  let w580425 : Derivation ℚ w452652 w452652 :=
    Derivation.mk' (e.toLinearMap ∘ₗ (pderiv ⟨i, hi⟩ : Derivation ℚ _ _).toLinearMap ∘ₗ
        e.symm.toLinearMap) (fun a b => by
      show e (pderiv ⟨i, hi⟩ (e.symm (a * b))) =
        a • e (pderiv ⟨i, hi⟩ (e.symm b)) + b • e (pderiv ⟨i, hi⟩ (e.symm a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul])
  obtain ⟨D1, hD1, -⟩ := w733392.G.w850572 ℤ w452652 w881715 (nonZeroDivisors w452652) (w580425.restrictScalars ℤ)
  obtain ⟨w033410, w453659, -⟩ := w733392.G.w774793 ℤ w881715 w871030 D1
  refine ⟨v886128 w033410, fun j hj => ?_⟩
  rw [w587415]
  have w139120 : η j = algebraMap w881715 w871030 (algebraMap w452652 w881715 (e (X ⟨j, hj⟩))) := by
    show η j = ((e (X ⟨j, hj⟩) : w452652) : w871030)
    rw [AlgebraicIndependent.aevalEquiv_apply_coe, aeval_X]
  rw [w139120, w453659, hD1]
  have h2 : (w580425.restrictScalars ℤ) (e (X ⟨j, hj⟩)) = e (pderiv ⟨i, hi⟩ (X ⟨j, hj⟩)) := by
    show e (pderiv ⟨i, hi⟩ (e.symm (e _))) = _
    rw [AlgEquiv.symm_apply_apply]
  rw [h2]
  show ((e (pderiv ⟨i, hi⟩ (X ⟨j, hj⟩)) : w452652) : w871030) = _
  rw [AlgebraicIndependent.aevalEquiv_apply_coe, pderiv_X, Pi.single_apply]
  by_cases hji : j = i
  · subst hji; simp
  · have : (⟨j, hj⟩ : ι) ≠ ⟨i, hi⟩ := fun h => hji (congrArg Subtype.val h)
    simp [this, hji]

end

end w733392.E.w937173

namespace w733392.E

theorem w795880 : w885529 := by
  intro F _ _ w871030 _ _ z δ ξ m η hG i hi
  obtain ⟨d, hd⟩ := w937173.w956973 z δ ξ m η hG i hi
  exact ⟨d, hd, fun d' hd' => w937173.w372606 z δ ξ m η hG i d' d hd' hd⟩

end w733392.E

namespace w733392.E.w937173

open MvPolynomial

noncomputable section

variable {w871030 : Type} [Field w871030] [CharZero w871030]

abbrev w246276 (p : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) p

theorem w465919 (η : Fin 10 → w871030) (p : MvPolynomial (Fin 10) ℤ) : aeval η (w246276 p) = aeval η p :=
  aeval_map_algebraMap ℚ η p

theorem w977181 (p : MvPolynomial (Fin 10) ℤ) : (w246276 p).totalDegree = p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (algebraMap ℤ ℚ).injective_int]

theorem w264669 {R : Type} [CommSemiring R] (i : Fin 10) (f : MvPolynomial (Fin 10) R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : R)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine totalDegree_finsetSum_le fun m hm => ?_
  exact (totalDegree_monomial_le _ _).trans
    ((w733392.G.w688363.w418615 m (Finsupp.single i 1)).trans (le_totalDegree hm))

def w728383 (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (S : Finset (Fin 10)) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ S, pderiv j (m j)

theorem w834794 (m : Fin 10 → MvPolynomial (Fin 10) ℤ) {S T : Finset (Fin 10)} (h : S ⊆ T) :
    w728383 m T = w728383 m (T \ S) * w728383 m S := by
  classical
  unfold w728383; rw [Finset.prod_sdiff h]

theorem w421308 (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hT : w279396 z δ m)
    (S : Finset (Fin 10)) (hS : S ⊆ w534134 z) : (w728383 m S).totalDegree ≤ δ * S.card := by
  unfold w728383
  refine (totalDegree_finset_prod _ _).trans ?_
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
  have hz : z ≤ j.val := by
    have := hS hj; simp only [w534134, Finset.mem_filter] at this; exact this.2
  exact (w264669 j (m j)).trans (hT j hz).2.1

theorem w967165 (d : Derivation ℚ w871030 w871030) (η : Fin 10 → w871030) (j : Fin 10)
    (p : MvPolynomial (Fin 10) ℤ) (hp : p.vars ⊆ v746011 j) (h0 : aeval η p = 0) :
    aeval η (pderiv j p) * d (η j) =
      -∑ k ∈ Finset.univ.filter (· < j), aeval η (pderiv k p) * d (η k) := by
  classical
  have h := v113546 d (w675226 d) η p
  rw [h0, d.map_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)] at h
  have h2 : ∑ k ∈ Finset.univ.filter (fun k => ¬ k < j), aeval η (pderiv k p) * d (η k) =
      aeval η (pderiv j p) * d (η j) := by
    refine Finset.sum_eq_single_of_mem j (by simp) fun k hk hkj => ?_
    have hjk : j < k := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      exact lt_of_le_of_ne hk (Ne.symm hkj)
    have hkv : k ∉ p.vars := fun hkv => by
      have := hp hkv; simp only [v746011, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact absurd this (not_le.mpr hjk)
    rw [pderiv_eq_zero_of_notMem_vars hkv, map_zero, zero_mul]
  rw [h2] at h
  linear_combination -h

theorem w405047 (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030)
    (d : Derivation ℚ w871030 w871030) (i : Fin 10) (hT : w279396 z δ m)
    (hm : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) (hd : w101243 z η d i) :
    ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ,
      G.totalDegree ≤ δ * ((w534134 z).filter (· ≤ j)).card ∧
      aeval η (w728383 m ((w534134 z).filter (· ≤ j))) * d (η j) = aeval η G := by
  classical
  have key : ∀ n, ∀ j : Fin 10, j.val = n → ∃ G : MvPolynomial (Fin 10) ℚ,
      G.totalDegree ≤ δ * ((w534134 z).filter (· ≤ j)).card ∧
      aeval η (w728383 m ((w534134 z).filter (· ≤ j))) * d (η j) = aeval η G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro j hjn
    by_cases w261566 : j.val < z
    · have hS : (w534134 z).filter (· ≤ j) = ∅ := by
        ext k
        simp only [w534134, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, not_le]
        intro hk
        by_contra hkj
        push_neg at hkj
        have : k.val ≤ j.val := hkj
        omega
      refine ⟨C (if j = i then 1 else 0), by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
      rw [hS, w728383, Finset.prod_empty, map_one, one_mul, hd j w261566, aeval_C]
      split_ifs <;> simp
    · push_neg at w261566
      set T := (w534134 z).filter (· < j) with w954161
      have w415066 : j ∉ T := by simp [T]
      have w291150 : (w534134 z).filter (· ≤ j) = insert j T := by
        ext k
        simp only [T, w534134, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨w578897, w053627⟩
          rcases lt_or_eq_of_le w053627 with h | h
          · exact Or.inr ⟨w578897, h⟩
          · exact Or.inl h
        · rintro (h | ⟨w578897, w053627⟩)
          · subst h; exact ⟨w261566, le_refl _⟩
          · exact ⟨w578897, le_of_lt w053627⟩
      have hsub : ∀ k : Fin 10, k < j → (w534134 z).filter (· ≤ k) ⊆ T := by
        intro k hkj x hx
        simp only [T, w534134, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, lt_of_le_of_lt hx.2 hkj⟩
      have w213212 : ∀ k : Fin 10, k < j → ∃ G : MvPolynomial (Fin 10) ℚ,
          G.totalDegree ≤ δ * ((w534134 z).filter (· ≤ k)).card ∧
          aeval η (w728383 m ((w534134 z).filter (· ≤ k))) * d (η k) = aeval η G :=
        fun k hk => ih k.val (by rw [← hjn]; exact hk) k rfl
      choose! w239167 w606468 w577628 using w213212
      have hrel := w967165 d η j (m j) (hT j w261566).1.1.1 (hm j w261566)
      refine ⟨-∑ k ∈ Finset.univ.filter (· < j),
        w246276 (pderiv k (m j)) * w246276 (w728383 m (T \ (w534134 z).filter (· ≤ k))) * w239167 k, ?_, ?_⟩
      · rw [totalDegree_neg, w291150, Finset.card_insert_of_notMem w415066]
        refine totalDegree_finsetSum_le fun k hk => ?_
        have hkj : k < j := by simpa using hk
        have h1 := w421308 z δ m hT (T \ (w534134 z).filter (· ≤ k))
          (fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)
        have h2 : δ * (T \ (w534134 z).filter (· ≤ k)).card + δ * ((w534134 z).filter (· ≤ k)).card =
            δ * T.card := by
          rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card (hsub k hkj)]
        have h3 := (w264669 k (m j)).trans (hT j w261566).2.1
        refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        rw [w977181, w977181]
        have h4 := w606468 k hkj
        nlinarith
      · rw [w291150, w728383, Finset.prod_insert w415066, ← w728383, map_mul, mul_comm (aeval η (pderiv j (m j))),
          mul_assoc, hrel, map_neg, map_sum, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k < j := by simpa using hk
        rw [w834794 m (hsub k hkj), map_mul, map_mul, map_mul, w465919, w465919, ← w577628 k hkj]
        ring
  exact fun j => key j.val j rfl

end

end w733392.E.w937173

namespace w733392.E

open MvPolynomial

theorem w321869 : w859153 := by
  classical
  intro F _ _ w871030 _ _ z δ ξ m η d i _ hT hG _ _ hd j
  obtain ⟨G, w417284, w688451⟩ := w937173.w405047 z δ m η d i hT hG.2.2.2.1 hd j
  have hsub : (w534134 z).filter (· ≤ j) ⊆ w534134 z := Finset.filter_subset _ _
  refine ⟨w937173.w246276 (w937173.w728383 m (w534134 z \ (w534134 z).filter (· ≤ j))) * G, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [w937173.w977181]
    have h1 := w937173.w421308 z δ m hT (w534134 z \ (w534134 z).filter (· ≤ j)) Finset.sdiff_subset
    have h2 : δ * (w534134 z \ (w534134 z).filter (· ≤ j)).card + δ * ((w534134 z).filter (· ≤ j)).card =
        δ * (w534134 (n := 10) z).card := by
      rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card hsub]
    have h3 : (w534134 (n := 10) z).card ≤ 10 := by
      simpa using Finset.card_le_univ (w534134 (n := 10) z)
    have h4 : δ * (w534134 (n := 10) z).card ≤ 10 * δ := by nlinarith
    omega
  · show aeval η (w937173.w728383 m (w534134 z)) * d (η j) = _
    rw [w937173.w834794 m hsub, map_mul, map_mul, w937173.w465919, mul_assoc, w688451]

end w733392.E

namespace w733392.E.w937173

open MvPolynomial

noncomputable section

variable {w871030 : Type} [Field w871030] [CharZero w871030]

theorem w444667 : (w733392.v601280 ℤ).totalDegree ≤ 3 := by
  unfold w733392.v601280 w733392.w987438 w733392.w891027
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X_pow]
  · rw [totalDegree_X_pow]; norm_num

def w571252 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  bind₁ (fun i => lam (Fin.castAdd 5 i)) (w733392.v601280 ℤ) * bind₁ (fun i => lam (Fin.natAdd 5 i)) (w733392.v601280 ℤ)

def w938593 (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  v774328 z m * w571252 lam

theorem w528815 (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : w568816 δ lam mu) :
    (w571252 lam).totalDegree ≤ 6 := by
  have h1 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hL.1 i).1.totalDegree_le
  refine (totalDegree_mul _ _).trans ?_
  have a := (w733392.G.w836432 (Fin 5) (Fin 10) (w733392.v601280 ℤ) (fun i => lam (Fin.castAdd 5 i))).2
    (fun i => h1 _)
  have b := (w733392.G.w836432 (Fin 5) (Fin 10) (w733392.v601280 ℤ) (fun i => lam (Fin.natAdd 5 i))).2
    (fun i => h1 _)
  have c := w444667
  omega

theorem w203574 (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hT : w279396 z δ m) :
    (v774328 z m).totalDegree ≤ 10 * δ := by
  have h := w421308 z δ m hT (w534134 z) (subset_refl _)
  have h3 : (w534134 (n := 10) z).card ≤ 10 := by simpa using Finset.card_le_univ (w534134 (n := 10) z)
  have h4 : δ * (w534134 (n := 10) z).card ≤ 10 * δ := by nlinarith
  exact h.trans h4

theorem w907938 (z δ : ℕ) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : w568816 δ lam mu)
    (hT : w279396 z δ m) : (w938593 z lam m).totalDegree ≤ 10 * δ + 6 :=
  (totalDegree_mul _ _).trans (add_le_add (w203574 z δ m hT) (w528815 δ lam mu hL))

theorem w099212 (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030) :
    w916375 z lam m η = aeval η (w938593 z lam m) := by
  unfold w916375 w938593 w571252
  rw [map_mul, map_mul, aeval_bind₁, aeval_bind₁, mul_assoc]
  rfl

theorem w683508 (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030) (d : Derivation ℚ w871030 w871030) (i : Fin 10)
    (hδ : 1 ≤ δ) (hT : w279396 z δ m) (hG : w802876 z δ ξ m η) (hΔ : aeval η (v774328 z m) ≠ 0)
    (hi : i.val < z) (hd : w101243 z η d i) (X : MvPolynomial (Fin 10) ℚ) :
    ∃ A : MvPolynomial (Fin 10) ℚ, A.totalDegree ≤ X.totalDegree + 10 * δ ∧
      aeval η (v774328 z m) * d (aeval η X) = aeval η A := by
  choose w741893 w037417 w140058 using w733392.E.w321869 F w871030 z δ ξ m η d i hδ hT hG hΔ hi hd
  refine ⟨∑ j, pderiv j X * w741893 j, ?_, ?_⟩
  · exact totalDegree_finsetSum_le fun j _ =>
      (totalDegree_mul _ _).trans (add_le_add (w264669 j X) (w037417 j))
  · rw [v113546 d (fun r => d.map_algebraMap r) η X, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← w140058 j]; ring

end

end w733392.E.w937173

namespace w733392.E

open MvPolynomial

theorem w434311 : w854122 := by
  intro F _ _ w871030 _ _ z δ ξ lam mu m η hδ hL hT hG hu
  have hu' : aeval η (w937173.w938593 z lam m) ≠ 0 := by rwa [← w937173.w099212]
  have hΔ : aeval η (v774328 z m) ≠ 0 := by
    intro h; apply hu'; rw [w937173.w938593, map_mul, h, zero_mul]
  have w563258 := w937173.w907938 z δ lam mu m hL hT
  refine ⟨fun k => ⟨⟨0, by simp, by simp⟩, fun φ ψ hφ hψ => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨w979360, h1, rfl⟩ := hφ
    obtain ⟨G2, h2, rfl⟩ := hψ
    exact ⟨⟨w979360 + G2, (totalDegree_add _ _).trans (max_le h1 h2), by rw [map_add, add_div]⟩,
      ⟨-w979360, by rw [totalDegree_neg]; exact h1, by rw [map_neg, neg_div]⟩⟩
  · intro k k' φ ψ hφ hψ
    obtain ⟨w979360, h1, rfl⟩ := hφ
    obtain ⟨G2, h2, rfl⟩ := hψ
    refine ⟨w979360 * G2, (totalDegree_mul _ _).trans ?_, by rw [map_mul, pow_add, div_mul_div_comm]⟩
    rw [Nat.mul_add]; exact add_le_add h1 h2
  · intro k k' hkk' φ hφ
    obtain ⟨G, h1, rfl⟩ := hφ
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkk'
    refine ⟨G * w937173.w246276 (w937173.w938593 z lam m) ^ c, (totalDegree_mul _ _).trans ?_, ?_⟩
    · have := totalDegree_pow (w937173.w246276 (w937173.w938593 z lam m)) c
      rw [w937173.w977181] at this
      have h2 : c * (w937173.w938593 z lam m).totalDegree ≤ c * (30 * δ) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    · rw [map_mul, map_pow, w937173.w465919, ← w937173.w099212, pow_add]
      field_simp
  · intro d i hi hd k φ hφ
    obtain ⟨G, h1, rfl⟩ := hφ
    obtain ⟨w810138, w494995, w302478⟩ := w937173.w683508 z δ ξ m η d i hδ hT hG hΔ hi hd G
    obtain ⟨w228282, w379173, w288890⟩ := w937173.w683508 z δ ξ m η d i hδ hT hG hΔ hi hd
      (w937173.w246276 (w937173.w938593 z lam m))
    rw [w937173.w977181] at w379173
    rw [w937173.w465919, ← w937173.w099212] at w288890
    have w165578 := w937173.w528815 δ lam mu hL
    refine ⟨w937173.w246276 (w937173.w938593 z lam m) * w937173.w246276 (w937173.w571252 lam) * w810138 -
      C (k : ℚ) * G * w937173.w246276 (w937173.w571252 lam) * w228282, ?_, ?_⟩
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        rw [w937173.w977181, w937173.w977181]
        nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        refine (Nat.add_le_add_right (Nat.add_le_add_right (totalDegree_mul _ _) _) _).trans ?_
        rw [w937173.w977181, totalDegree_C]
        nlinarith
    · have hUV : w916375 z lam m η = aeval η (v774328 z m) * aeval η (w937173.w571252 lam) := by
        rw [w937173.w099212, w937173.w938593, map_mul]
      set u := w916375 z lam m η with w428303
      set a := aeval η G
      set Δ' := aeval η (v774328 z m)
      set v := aeval η (w937173.w571252 lam)
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, w937173.w465919,
        w937173.w465919, ← w937173.w099212, aeval_C, ← w302478, ← w288890, Derivation.leibniz_div,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      have w573381 : v ≠ 0 := by intro h; apply hu; rw [hUV, h, mul_zero]
      have w234851 : Δ' ≠ 0 := hΔ
      rcases k with _ | k
      · simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, inv_one, one_pow, one_mul,
          zero_add, mul_zero]
        rw [← w428303, hUV]
        simp only [map_zero, zero_mul, sub_zero]
        field_simp
        ring
      · rw [Nat.add_sub_cancel]
        rw [← w428303, hUV]
        simp only [algebraMap_eq, map_natCast]
        field_simp
        ring

end w733392.E

namespace w733392.E.w937173

open MvPolynomial

noncomputable section

variable {w871030 : Type} [Field w871030] [CharZero w871030]

theorem w542462 (z : ℕ) (η : Fin 10 → w871030) (w : Fin 10) (nu : AddValuation w871030 (WithTop ℤ)) (π : w871030)
    (hP : w733392.G.w932045 (κ := w943568 z η) (η w) nu π) (c : ℚ) (hc : c ≠ 0) :
    nu (algebraMap ℚ w871030 c) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℚ (w943568 z η) w871030]
  exact hP.1 _ ((map_ne_zero_iff _ (algebraMap ℚ (w943568 z η)).injective).mpr hc)

theorem w600876 (z : ℕ) (η : Fin 10 → w871030) (w : Fin 10) (nu : AddValuation w871030 (WithTop ℤ))
    (π : w871030) (hP : w733392.G.w932045 (κ := w943568 z η) (η w) nu π) (c : ℚ) :
    0 ≤ nu (algebraMap ℚ w871030 c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [w542462 z η w nu π hP c hc]

theorem w204464 (z : ℕ) (η : Fin 10 → w871030) (w : Fin 10) (hw : w.val + 1 = z)
    (nu : AddValuation w871030 (WithTop ℤ)) (π : w871030) (hP : w733392.G.w932045 (κ := w943568 z η) (η w) nu π) :
    ∀ x ∈ w608704 z η, 0 ≤ nu x := by
  intro x hx
  have hx' : x ∈ Algebra.adjoin ℚ (η '' w009923 z) := hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j.val < z := hj
    by_cases w462557 : j.val + 1 = z
    · have : j = w := Fin.ext (by omega)
      subst this; exact hP.2.1
    · have hk : η j ∈ w943568 z η :=
        IntermediateField.subset_adjoin ℚ _ ⟨j, show j.val + 1 < z by omega, rfl⟩
      exact w733392.G.w530636.w454708 (κ := w943568 z η) nu hP.1 ⟨η j, hk⟩
  | algebraMap r => exact w600876 z η w nu π hP r
  | add x y _ _ hx hy => exact AddValuation.map_le_add nu hx hy
  | mul x y _ _ hx hy => rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem w768421 (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030) (hG : w802876 z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation w871030 (WithTop ℤ)) (π : w871030)
    (hP : w733392.G.w932045 (κ := w943568 z η) (η w) nu π) (G : MvPolynomial (Fin 10) ℚ) :
    0 ≤ nu (aeval η G) := by
  have hη : ∀ i, 0 ≤ nu (η i) := fun i =>
    w733392.G.w530636.v474436 nu (w608704 z η) (w204464 z η w hw nu π hP) (hG.2.2.1 i)
  induction G using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact w600876 z η w nu π hP a
  | add p q hp hq => rw [map_add]; exact AddValuation.map_le_add nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X, AddValuation.map_mul]; exact add_nonneg hp (hη n)

theorem w599958 (G : MvPolynomial (Fin 10) ℚ) :
    ∃ b : ℤ, b ≠ 0 ∧ ∃ w473129 : MvPolynomial (Fin 10) ℤ, w246276 w473129 = C (b : ℚ) * G ∧
      w473129.totalDegree ≤ G.totalDegree := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) G.coeffs
  have w055743 : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hmem : C ((b : ℤ) : ℚ) * G ∈ Set.range (map (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hc
    rw [coeff_C_mul]
    have hn' : G.coeff n ∈ G.coeffs := by
      refine mem_coeffs_iff.mpr ⟨n, ?_, rfl⟩
      rw [mem_support_iff] at hn ⊢
      rw [coeff_C_mul] at hn
      exact right_ne_zero_of_mul hn
    obtain ⟨r, hr⟩ := hb _ hn'
    refine ⟨r, ?_⟩
    rw [hr, Algebra.smul_def]
    rfl
  obtain ⟨w473129, w808668⟩ := hmem
  refine ⟨b, w055743, w473129, w808668, ?_⟩
  rw [← w977181]
  show (map (algebraMap ℤ ℚ) w473129).totalDegree ≤ _
  rw [w808668]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

end

end w733392.E.w937173

namespace w733392.E

open MvPolynomial

theorem w901404 (h5 : w383368) : w029105 := by
  intro F _ _ w871030 _ _ z δ ξ lam mu m η w hw hδ hL hT hG hu nu π hP φ hφ w018247
  obtain ⟨G, w779249, rfl⟩ := hφ
  have hδ1 : 1 ≤ δ := by omega
  have hu' : aeval η (w937173.w938593 z lam m) ≠ 0 := by rwa [← w937173.w099212]
  have ha0 : aeval η G ≠ 0 := by intro h; apply w018247; rw [h, zero_div]
  obtain ⟨b, w055743, w473129, w808668, w637153⟩ := w937173.w599958 G
  have w973811 : aeval η w473129 = (b : w871030) * aeval η G := by
    rw [← w937173.w465919, w808668, map_mul, aeval_C]; simp
  have w138287 : aeval η w473129 ≠ 0 := by
    rw [w973811]; exact mul_ne_zero (Int.cast_ne_zero.mpr w055743) ha0
  have hnb : nu (b : w871030) = 0 := by
    have := w937173.w542462 z η w nu π hP (b : ℚ) (Int.cast_ne_zero.mpr w055743)
    simpa using this
  have hA := h5 F w871030 z δ (30 * δ * 20) ξ m η w473129 w hw hδ (by omega) hT hG (w637153.trans w779249) w138287 nu π hP
  rw [w973811, AddValuation.map_mul, hnb, zero_add] at hA
  obtain ⟨a, ha⟩ := w733392.G.w530636.v013988 nu ha0
  have w350689 : 0 ≤ a := by
    have := w937173.w768421 z δ ξ m η hG w hw nu π hP G
    rw [ha] at this; exact_mod_cast this
  have w158765 : a ≤ ((δ ^ 24 * (30 * δ * 20) : ℕ) : ℤ) := by rw [ha] at hA; exact_mod_cast hA
  have hB := h5 F w871030 z δ (10 * δ + 6) ξ m η (w937173.w938593 z lam m) w hw hδ (by omega) hT hG
    (w937173.w907938 z δ lam mu m hL hT) hu' nu π hP
  rw [← w937173.w099212] at hB
  obtain ⟨c, hc⟩ := w733392.G.w530636.v013988 nu hu
  have hc1 : 0 ≤ c := by
    have := w937173.w768421 z δ ξ m η hG w hw nu π hP (w937173.w246276 (w937173.w938593 z lam m))
    rw [w937173.w465919, ← w937173.w099212, hc] at this; exact_mod_cast this
  have w009678 : c ≤ ((δ ^ 24 * (10 * δ + 6) : ℕ) : ℤ) := by rw [hc] at hB; exact_mod_cast hB
  have w589096 : nu (w916375 z lam m η ^ 20) = ((20 * c : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hc, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_num
  rw [w733392.G.w530636.v834441 nu ha w589096 (pow_ne_zero _ hu)]
  have w469865 : 600 ≤ δ ^ 2 := by nlinarith
  have n1 : δ ^ 24 * (30 * δ * 20) ≤ δ ^ 27 := by
    have : 30 * δ * 20 ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ * δ ^ 2 by ring]; nlinarith
    calc δ ^ 24 * (30 * δ * 20) ≤ δ ^ 24 * δ ^ 3 := Nat.mul_le_mul_left _ this
      _ = δ ^ 27 := by ring
  have w570428 : 20 * (δ ^ 24 * (10 * δ + 6)) ≤ δ ^ 27 := by
    have : 20 * (10 * δ + 6) ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ * δ ^ 2 by ring]; nlinarith
    calc 20 * (δ ^ 24 * (10 * δ + 6)) = δ ^ 24 * (20 * (10 * δ + 6)) := by ring
      _ ≤ δ ^ 24 * δ ^ 3 := Nat.mul_le_mul_left _ this
      _ = δ ^ 27 := by ring
  have w353704 : (((δ ^ 24 * (30 * δ * 20) : ℕ) : ℤ)) ≤ ((w513320 δ : ℕ) : ℤ) := by
    unfold w513320; exact_mod_cast n1
  have w780395 : 20 * (((δ ^ 24 * (10 * δ + 6) : ℕ) : ℤ)) ≤ ((w513320 δ : ℕ) : ℤ) := by
    unfold w513320; exact_mod_cast w570428
  constructor
  · exact_mod_cast (show -((w513320 δ : ℕ) : ℤ) ≤ a - 20 * c by omega)
  · exact_mod_cast (show a - 20 * c ≤ ((w513320 δ : ℕ) : ℤ) by omega)

end w733392.E

namespace w733392.E.w937173

open MvPolynomial

noncomputable section

variable {w871030 : Type} [Field w871030] [CharZero w871030]

def w235105 (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  L.foldr (fun k q => pderiv k q) p

theorem w326301 (k : Fin 10) (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) :
    w235105 (k :: L) p = pderiv k (w235105 L p) := rfl

theorem w922942 (L : List (Fin 10)) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 10) ℤ) :
    w235105 L (∑ x ∈ s, f x) = ∑ x ∈ s, w235105 L (f x) := by
  induction L with
  | nil => rfl
  | cons k L ih => rw [w326301, ih, map_sum]; rfl

theorem w451999 (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) : (w235105 L p).vars ⊆ p.vars := by
  induction L with
  | nil => exact subset_refl _
  | cons k L ih => exact (w178565 k _).trans ih

def w084405 (L : List (Fin 10)) : Fin 10 →₀ ℕ := L.foldr (fun k s => Finsupp.single k 1 + s) 0

theorem w114139 (L : List (Fin 10)) (k : Fin 10) : w084405 L k = L.count k := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    show (Finsupp.single j 1 + w084405 L : Fin 10 →₀ ℕ) k = _
    rw [Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    by_cases h : j = k <;> simp [h, add_comm]

def w654877 (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) : ℤ :=
  ∏ k : Fin 10, (((β k).descFactorial (L.count k) : ℕ) : ℤ)

theorem w637813 (k : Fin 10) (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) :
    w654877 (k :: L) β = w654877 L β * (((β k - L.count k : ℕ) : ℤ)) := by
  classical
  have h : ∀ j, (((β j).descFactorial ((k :: L).count j) : ℕ) : ℤ) =
      (((β j).descFactorial (L.count j) : ℕ) : ℤ) *
        (if j = k then (((β k - L.count k : ℕ) : ℤ)) else 1) := by
    intro j
    rw [List.count_cons]
    by_cases hj : j = k
    · subst hj; simp [Nat.descFactorial_succ, mul_comm]
    · have : (k == j) = false := by simpa using Ne.symm hj
      simp [this, hj]
  unfold w654877
  rw [Finset.prod_congr rfl (fun j _ => h j), Finset.prod_mul_distrib, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ _)]

theorem w807131 (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) (c : ℤ) :
    w235105 L (monomial β c) = monomial (β - w084405 L) (c * w654877 L β) := by
  induction L with
  | nil =>
    show monomial β c = monomial (β - 0) (c * ∏ k : Fin 10, (((β k).descFactorial 0 : ℕ) : ℤ))
    simp
  | cons k L ih =>
    rw [w326301, ih, pderiv_monomial, w637813]
    have he : β - w084405 L - Finsupp.single k 1 = β - w084405 (k :: L) := by
      ext j
      show β j - w084405 L j - (Finsupp.single k 1 : Fin 10 →₀ ℕ) j = β j - w084405 (k :: L) j
      rw [w114139, w114139, List.count_cons, Finsupp.single_apply]
      by_cases h : k = j
      · subst h; simp; omega
      · have : (k == j) = false := by simpa using h
        simp [h, this]
    rw [he, Finsupp.tsub_apply, w114139]
    congr 1
    ring

def w413709 (d : Fin 10 → Derivation ℚ w871030 w871030) (L : List (Fin 10)) (x : w871030) : w871030 :=
  L.foldr (fun k y => d k y) x

theorem w381864 (d : Fin 10 → Derivation ℚ w871030 w871030) (L : List (Fin 10)) : w413709 d L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons k L ih => show d k (w413709 d L 0) = 0; rw [ih, map_zero]

theorem w788891 (z : ℕ) (η : Fin 10 → w871030) (d : Fin 10 → Derivation ℚ w871030 w871030)
    (w637352 : ∀ i : Fin 10, i.val < z → w101243 z η (d i) i) (lv : w871030)
    (w441061 : ∀ i : Fin 10, i.val < z → d i lv = 0) (L : List (Fin 10)) (hL : ∀ k ∈ L, k.val < z)
    {n : ℕ} (p : Fin n → MvPolynomial (Fin 10) ℤ) (hp : ∀ i, (p i).vars ⊆ w515026 z) :
    w413709 d L (∑ i, aeval η (p i) * lv ^ i.val) = ∑ i, aeval η (w235105 L (p i)) * lv ^ i.val := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    have hk : k.val < z := hL k (by simp)
    show d k (w413709 d L _) = _
    rw [ih (fun j hj => hL j (by simp [hj])), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, w441061 k hk]
    simp only [smul_zero, mul_zero, zero_mul, zero_add, smul_eq_mul]
    rw [w139033 z η (d k) k hk (w637352 k hk) _ ((w451999 L _).trans (hp i)), w326301, mul_comm]

end

end w733392.E.w937173

namespace w733392.E.w937173

theorem w785066 (z δ : ℕ) (hz : z ≤ 10) (hδ : 1024 ≤ δ) :
    w957363 δ + 1 + w802810 z δ 1 * (2 * (δ ^ 2 * w957363 δ) + w802810 z δ 1) + w957363 δ ≤ δ ^ 20000 := by
  have h1 : 1 ≤ δ := by omega
  have hp : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right h1 h
  have w065700 : ∀ a b : ℕ, b = a + 1 → δ ^ a + δ ^ a ≤ δ ^ b := fun a b hb => by
    rw [hb, pow_succ]
    have := Nat.mul_le_mul_left (δ ^ a) (show 2 ≤ δ by omega)
    omega
  have hK : w957363 δ ≤ δ ^ 14 := by
    unfold w957363 w687699
    have : 11 ^ 10 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ this
      _ = δ ^ 14 := by ring
  have w428469 : δ ^ 14 + 1 ≤ δ ^ 15 := by
    have := w065700 14 15 rfl
    have : 1 ≤ δ ^ 14 := Nat.one_le_pow _ _ (by omega)
    omega
  have hK1 : w957363 δ + 1 ≤ δ ^ 15 := by omega
  have w754179 : 10 ≤ δ ^ 15 := le_trans (by omega : 10 ≤ δ) (by simpa using hp 1 15 (by norm_num))
  have hN : w802810 z δ 1 ≤ δ ^ 166 := by
    unfold w802810
    have a1 : (w957363 δ * 1 + 1) ^ z ≤ δ ^ 150 :=
      calc (w957363 δ * 1 + 1) ^ z ≤ (δ ^ 15) ^ z := Nat.pow_le_pow_left (by omega) z
        _ ≤ (δ ^ 15) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = δ ^ 150 := by ring
    have a2 : (w957363 δ * 1 + 1) ^ z * (w957363 δ + 1) ≤ δ ^ 165 :=
      calc _ ≤ δ ^ 150 * δ ^ 15 := Nat.mul_le_mul a1 hK1
        _ = δ ^ 165 := by ring
    have a3 : 10 * (δ ^ 14 * 1 + 1) ^ 10 ≤ δ ^ 165 :=
      calc 10 * (δ ^ 14 * 1 + 1) ^ 10 ≤ δ ^ 15 * (δ ^ 15) ^ 10 :=
            Nat.mul_le_mul w754179 (Nat.pow_le_pow_left (by omega) 10)
        _ = δ ^ 165 := by ring
    have := w065700 165 166 rfl
    omega
  have hM : 2 * (δ ^ 2 * w957363 δ) + w802810 z δ 1 ≤ δ ^ 167 := by
    have w747348 : δ ^ 2 * w957363 δ ≤ δ ^ 16 :=
      calc δ ^ 2 * w957363 δ ≤ δ ^ 2 * δ ^ 14 := Nat.mul_le_mul_left _ hK
        _ = δ ^ 16 := by ring
    have w583709 := w065700 16 17 rfl
    have w462446 := hp 17 166 (by norm_num)
    have w810668 := w065700 166 167 rfl
    omega
  have hE : w802810 z δ 1 * (2 * (δ ^ 2 * w957363 δ) + w802810 z δ 1) ≤ δ ^ 333 :=
    calc _ ≤ δ ^ 166 * δ ^ 167 := Nat.mul_le_mul hN hM
      _ = δ ^ 333 := by ring
  have c1 := hp 15 333 (by norm_num)
  have c2 := hp 14 333 (by norm_num)
  have w915672 := w065700 333 334 rfl
  have w905775 := w065700 334 335 rfl
  have w383179 := hp 335 20000 (by norm_num)
  omega

end w733392.E.w937173

namespace w733392.E.w937173

open MvPolynomial

theorem w603878 (h5 : w008758) (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F) (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (w871030 : Type) [Field w871030]
    [CharZero w871030] (η : Fin 10 → w871030) (d : Fin 10 → Derivation ℚ w871030 w871030)
    (hδ : 1024 ≤ δ) (hS : w960950 (w178212 y q) z δ ξ lam mu m) (hG : w802876 z δ ξ m η)
    (w637352 : ∀ i : Fin 10, i.val < z → w101243 z η (d i) i)
    (w441061 : ∀ i : Fin 10, i.val < z → d i (w140923 lam η 0) = 0) :
    ∃ w495851 : Polynomial ℤ, w495851 ≠ 0 ∧ Polynomial.aeval (y 0) w495851 = 0 ∧ w495851.natDegree ≤ w957363 δ ∧
      ∀ n, (w495851.coeff n).natAbs ≤ w198710 z δ 1 (δ ^ 2) := by
  classical
  obtain ⟨hz, hL, hx, hT, -⟩ := hS
  have hδ2 : 1 ≤ δ ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨b, ⟨i0, w802658⟩, hb, A, -, hrel⟩ := h5 z δ 1 (δ ^ 2) m 1 (lam 0) hz hδ le_rfl hδ2 hT
    (by rw [totalDegree_one]; exact Nat.zero_le _) (hL.1 0).1.totalDegree_le
    (w733392.G.w688363.w127187.trans Nat.one_le_two_pow) (hL.1 0).2
  set lv := aeval η (lam 0) with hlv
  have w759481 : ∀ i : Fin 10, i.val < z → d i lv = 0 := fun i hi => w441061 i hi
  have hsum : ∑ i : Fin (w957363 δ + 1), aeval η (b i) * lv ^ i.val = 0 := by
    have h := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, map_one, one_pow, mul_one] at h
    rw [h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have w261566 : z ≤ j.val := (Finset.mem_filter.mp hj).2
    rw [hG.2.2.2.1 j w261566, mul_zero]
  set U := Finset.univ.biUnion (fun i => (b i).support) with hU
  have w713276 : (b i0).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, support_eq_empty])
  obtain ⟨w564077, w814361⟩ := w713276
  obtain ⟨α, w964850, w385926⟩ := Finset.exists_max_image U (fun β => Finsupp.degree β)
    ⟨w564077, Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, w814361⟩⟩
  obtain ⟨w674330, -, w754828⟩ := Finset.mem_biUnion.mp w964850
  have hmax : ∀ i, ∀ β ∈ (b i).support, α ≤ β → β = α := by
    intro i β hβ hle
    have h1 := w385926 β (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hβ⟩)
    have h2 : Finsupp.degree β = Finsupp.degree α + Finsupp.degree (β - α) := by
      rw [← map_add, add_tsub_cancel_of_le hle]
    have h3 : β - α = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    exact le_antisymm (tsub_eq_zero_iff_le.mp h3) hle
  have w327511 : ∀ k, α k ≠ 0 → k.val < z := by
    intro k hk
    have hkv : k ∈ (b w674330).vars := by
      rw [mem_vars_iff_mem_support]; exact ⟨α, w754828, Finsupp.mem_support_iff.mpr hk⟩
    have := (hb w674330).1 hkv
    simpa [w515026] using this
  set L := (Finsupp.toMultiset α).toList with w842274
  have w725415 : ∀ k, L.count k = α k := by
    intro k; rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  have w917961 : ∀ k ∈ L, k.val < z := by
    intro k hk; apply w327511; rw [← w725415]; exact (List.count_pos_iff.mpr hk).ne'
  have w825371 := w788891 z η d w637352 lv w759481 L w917961 b (fun i => (hb i).1)
  rw [hsum, w381864] at w825371
  have hpd : ∀ i, w235105 L (b i) = C ((b i).coeff α * w654877 L α) := by
    intro i
    conv_lhs => rw [as_sum (b i)]
    rw [w922942, Finset.sum_eq_single α]
    · rw [w807131, show α - w084405 L = 0 by ext k; simp [w114139, w725415]]
      rfl
    · intro β hβ w713276
      have hW : w654877 L β = 0 := by
        by_contra hcon
        apply w713276 (hmax i β hβ ?_)
        intro k
        by_contra hk
        push_neg at hk
        apply hcon
        unfold w654877
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by rw [w725415]; exact hk)]; rfl
      rw [w807131, hW, mul_zero, monomial_zero]
    · intro hα
      rw [w807131, notMem_support_iff.mp hα, zero_mul, monomial_zero]
  have w547309 : w654877 L α ≠ 0 := by
    unfold w654877
    rw [Finset.prod_ne_zero_iff]
    intro k _
    rw [w725415 k, Nat.descFactorial_self]
    exact_mod_cast Nat.factorial_ne_zero _
  have w687996 : ∑ i : Fin (w957363 δ + 1), (((b i).coeff α : ℤ) : w871030) * lv ^ i.val = 0 := by
    simp only [hpd, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_mul, map_mul, map_intCast] at w825371
    have h' : ∑ i : Fin (w957363 δ + 1), (((b i).coeff α : ℤ) : w871030) * ((w654877 L α : ℤ) : w871030) * lv ^ i.val =
        ((w654877 L α : ℤ) : w871030) * ∑ i : Fin (w957363 δ + 1), (((b i).coeff α : ℤ) : w871030) * lv ^ i.val := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [← w825371] at h'
    exact ((mul_eq_zero.mp h'.symm).resolve_left (Int.cast_ne_zero.mpr w547309))
  have w305340 : aeval η (∑ i : Fin (w957363 δ + 1), C (((b i).coeff α : ℤ) : ℚ) * w246276 (lam 0) ^ i.val) = 0 := by
    simp only [map_sum, map_mul, map_pow, aeval_C, w465919, eq_ratCast, Rat.cast_intCast]
    exact w687996
  have w329496 := hG.2.2.2.2.2.2 _ w305340
  have hy0 : aeval ξ (lam 0) = y 0 := by
    rw [hx 0]; exact Fin.append_left y q (0 : Fin 5)
  simp only [map_sum, map_mul, map_pow, aeval_C, w465919, hy0, eq_ratCast, Rat.cast_intCast] at w329496
  refine ⟨∑ i : Fin (w957363 δ + 1), Polynomial.C ((b i).coeff α) * Polynomial.X ^ i.val, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun P : Polynomial ℤ => P.coeff w674330.val) h0
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single w674330 (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm)))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at h
    exact (mem_support_iff.mp w754828) h
  · simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast,
      map_intCast]
    exact w329496
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)
  · intro n
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n < w957363 δ + 1
    · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm)))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      have := (hb ⟨n, hn⟩).2.2 α
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    · rw [Finset.sum_eq_zero (fun j _ => if_neg (fun h' => hn (by rw [h']; exact j.2)))]
      simp

end w733392.E.w937173

namespace w733392.E

theorem w053252 (h5 : w008758) : w708062 := by
  intro F _ _ y q z δ ξ lam mu m w871030 _ _ η d hδ hS hG w637352 w441061
  have hz : z ≤ 10 := hS.1
  obtain ⟨w495851, w255963, hPz, w795580, hcb⟩ :=
    w937173.w603878 h5 F y q z δ ξ lam mu m w871030 η d hδ hS hG w637352 w441061
  have hh := w733392.G.w108599 F w495851 (y 0) w255963 hPz
  set K := w957363 δ with hK
  set E := w802810 z δ 1 * (2 * (δ ^ 2 * K) + w802810 z δ 1) with hE
  have w621252 : w198710 z δ 1 (δ ^ 2) = 2 ^ E := by unfold w198710; rfl
  have hnorm : w733392.G.w535604 w495851 ≤ 2 ^ (K + 1 + E) := by
    unfold w733392.G.w535604
    calc ∑ i ∈ w495851.support, (w495851.coeff i).natAbs ≤ ∑ i ∈ w495851.support, w198710 z δ 1 (δ ^ 2) :=
          Finset.sum_le_sum fun n _ => hcb n
      _ = w495851.support.card * w198710 z δ 1 (δ ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (K + 1) * w198710 z δ 1 (δ ^ 2) := Nat.mul_le_mul_right _
          ((Finset.card_le_card (Polynomial.supp_subset_range_natDegree_succ.trans
            (Finset.range_mono (by omega)))).trans (Finset.card_range _).le)
      _ ≤ 2 ^ (K + 1) * 2 ^ E := by rw [w621252]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (K + 1 + E) := by rw [← pow_add]
  have w587115 : Real.log (w733392.G.w535604 w495851) ≤ ((K + 1 + E : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ w733392.G.w535604 w495851 := w733392.G.w771213.w981403 w495851 w255963
    have h2 : (w733392.G.w535604 w495851 : ℝ) ≤ (2 : ℝ) ^ (K + 1 + E) := by exact_mod_cast hnorm
    have h3 := Real.log_two_lt_d9
    have h4 : (0 : ℝ) ≤ ((K + 1 + E : ℕ) : ℝ) := Nat.cast_nonneg _
    calc Real.log _ ≤ Real.log ((2 : ℝ) ^ (K + 1 + E)) := Real.log_le_log (by linarith) h2
      _ = ((K + 1 + E : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ ((K + 1 + E : ℕ) : ℝ) := by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have w727569 : Real.log (w495851.natDegree : ℝ) ≤ (K : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast w795580)
  have hfin : K + 1 + E + K ≤ v821188 δ := by
    unfold v821188; exact w937173.w785066 z δ hz hδ
  calc v818239 (y 0) ≤ _ := hh
    _ ≤ ((K + 1 + E : ℕ) : ℝ) + (K : ℝ) := add_le_add w587115 w727569
    _ ≤ (v821188 δ : ℝ) := by exact_mod_cast hfin

end w733392.E
