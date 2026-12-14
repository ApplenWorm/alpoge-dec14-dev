import Mathlib
import P.M24674
import P.M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.E

open MvPolynomial w733392.G

namespace w913498

variable {n : ℕ}

theorem w398039 (j : Fin n) (c : Fin n → ℕ) (i : Fin n) : (w381272 j c i).IsHomogeneous 1 := by
  unfold w381272
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).add (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem w074683 (j : Fin n) (c : Fin n → ℕ) (i : Fin n) :
    (w028712 j c i).IsHomogeneous 1 := by
  unfold w028712
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).sub (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem w117332 (i : Fin n) : w061632 (X i : MvPolynomial (Fin n) ℤ) = 1 := by
  rw [X, w688363.w594352]; rfl

theorem w561964 (a : ℤ) (i : Fin n) :
    (C a * X i : MvPolynomial (Fin n) ℤ) = monomial (Finsupp.single i 1) a := by
  rw [X, C_mul_monomial, mul_one]

theorem w602172 (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    w061632 (w381272 j c i) ≤ b + 1 := by
  unfold w381272
  split_ifs
  · calc w061632 (X i + C (c i : ℤ) * X j)
        ≤ w061632 (X i : MvPolynomial (Fin n) ℤ) + w061632 (C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) :=
          w688363.w932969 _ _
      _ ≤ b + 1 := by
          rw [w117332, w561964, w688363.w594352, Int.natAbs_natCast]
          have := hc i; omega
  · rw [w117332]; omega

theorem w775545 (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    w061632 (w028712 j c i) ≤ b + 1 := by
  unfold w028712
  split_ifs
  · have e : (X i - C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) = X i + C (-(c i : ℤ)) * X j := by
      rw [C_neg, neg_mul, sub_eq_add_neg]
    rw [e]
    calc w061632 (X i + C (-(c i : ℤ)) * X j)
        ≤ w061632 (X i : MvPolynomial (Fin n) ℤ) +
            w061632 (C (-(c i : ℤ)) * X j : MvPolynomial (Fin n) ℤ) := w688363.w932969 _ _
      _ ≤ b + 1 := by
          rw [w117332, w561964, w688363.w594352, Int.natAbs_neg, Int.natAbs_natCast]
          have := hc i; omega
  · rw [w117332]; omega

theorem w131738 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (w381272 j c) (bind₁ (w028712 j c) H) = H := by
  have h : (fun i => bind₁ (w381272 j c) (w028712 j c i)) = X := by
    funext i
    unfold w028712
    split_ifs with hi
    · simp [w381272, hi]
    · simp [w381272, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem w308741 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (w028712 j c) (bind₁ (w381272 j c) H) = H := by
  have h : (fun i => bind₁ (w028712 j c) (w381272 j c i)) = X := by
    funext i
    unfold w381272
    split_ifs with hi
    · simp [w028712, hi]
    · simp [w028712, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem w321629 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (w381272 j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (w836432 _ _ H _).2 (fun i => (w398039 j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (w028712 j c) (bind₁ (w381272 j c) H)).totalDegree := by
          rw [w308741]
      _ ≤ _ := (w836432 _ _ _ _).2 (fun i => (w074683 j c i).totalDegree_le)

theorem w545393 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (w028712 j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (w836432 _ _ H _).2 (fun i => (w074683 j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (w381272 j c) (bind₁ (w028712 j c) H)).totalDegree := by
          rw [w131738]
      _ ≤ _ := (w836432 _ _ _ _).2 (fun i => (w398039 j c i).totalDegree_le)

theorem w424179 (f : Fin n → MvPolynomial (Fin n) ℤ) (hf : ∀ i, (f i).IsHomogeneous 1) (D : ℕ)
    (F : MvPolynomial (Fin n) ℤ) :
    homogeneousComponent D (bind₁ f F) = bind₁ f (homogeneousComponent D F) := by
  conv_lhs => rw [← sum_homogeneousComponent F]
  rw [map_sum, map_sum]
  have hk : ∀ k, homogeneousComponent D (bind₁ f (homogeneousComponent k F)) =
      if D = k then bind₁ f (homogeneousComponent k F) else 0 := by
    intro k
    apply homogeneousComponent_of_mem
    have := (homogeneousComponent_isHomogeneous k F).aeval f hf
    rw [one_mul, aeval_eq_bind₁] at this
    exact (mem_homogeneousSubmodule _ _).mpr this
  simp_rw [hk]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at h
    omega

theorem w652511 (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (hF : F.IsHomogeneous D) :
    eval (Pi.single j 1) F = F.coeff (Finsupp.single j D) := by
  rw [eval_eq']
  have key : ∀ d ∈ F.support, F.coeff d * ∏ i, (Pi.single j (1 : ℤ) : Fin n → ℤ) i ^ d i =
      if d = Finsupp.single j D then F.coeff d else 0 := by
    intro d hd
    have w795580 : ∑ i ∈ d.support, d i = D := (hF.degree_eq_sum_deg_support hd).symm
    split_ifs with h
    · rw [Finset.prod_eq_one, mul_one]
      intro i _
      by_cases hij : i = j
      · rw [hij]; simp
      · simp [Pi.single_apply, hij, h, Finsupp.single_apply, Ne.symm hij]
    · obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ d i ≠ 0 := by
        by_contra w713276
        simp only [not_exists, not_and, not_not] at w713276
        apply h
        have hd' : d = Finsupp.single j (d j) := by
          ext i
          by_cases hij : i = j
          · rw [hij]; simp
          · rw [Finsupp.single_apply, if_neg (Ne.symm hij), w713276 i hij]
        have h2 : (Finsupp.single j (d j)).degree = D := by
          rw [← hd']; exact w795580
        rw [Finsupp.degree_single] at h2
        rw [hd', h2]
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp [Pi.single_apply, hij, hi]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    exact h.symm

theorem w410455 (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) :
    F.coeff (Finsupp.single j D) = eval (Pi.single j 1) (homogeneousComponent D F) := by
  rw [w652511 j D _ (homogeneousComponent_isHomogeneous D F), coeff_homogeneousComponent,
    if_pos (Finsupp.degree_single _ _)]

theorem w486947 (x : Fin n → ℤ) (f : Fin n → MvPolynomial (Fin n) ℤ) (p : MvPolynomial (Fin n) ℤ) :
    eval x (bind₁ f p) = eval (fun i => eval x (f i)) p :=
  eval₂Hom_bind₁ _ _ _ _

theorem w921241 (j : Fin n) (c : Fin n → ℕ) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (j' : Fin n) :
    (bind₁ (w381272 j c) F).coeff (Finsupp.single j' D) =
      eval (fun i => eval (Pi.single j' 1) (w381272 j c i)) (homogeneousComponent D F) := by
  rw [w410455, w424179 _ (w398039 j c), w486947]

theorem w822315 (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) :
    (fun i => eval (Pi.single j' 1) (w381272 j c i)) = Pi.single j' 1 := by
  funext i
  unfold w381272
  split_ifs with hi
  · simp [Pi.single_apply, (hi.trans hj).ne, hj.ne]
  · simp

theorem w500038 (j : Fin n) (c : Fin n → ℕ) (i k : Fin n) (hk : k ∈ (w381272 j c i).vars) :
    k = i ∨ k = j := by
  classical
  unfold w381272 at hk
  split_ifs at hk
  · rcases Finset.mem_union.mp (vars_add_subset _ _ hk) with h | h
    · left; simpa [vars_X] using h
    · right
      have := vars_mul _ _ h
      rw [vars_C, Finset.empty_union, vars_X] at this
      simpa using this
  · left; simpa [vars_X] using hk

theorem w685656 (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ)
    (hL : w796539 j' H) : w796539 j' (bind₁ (w381272 j c) H) := by
  classical
  refine ⟨?_, ?_⟩
  · intro k hk
    have := vars_bind₁ (w381272 j c) H hk
    rw [Finset.mem_biUnion] at this
    obtain ⟨i, hi, hk'⟩ := this
    have hi' := hL.1 hi
    simp only [v746011, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    rcases w500038 j c i k hk' with rfl | rfl
    · exact hi'
    · exact hj.le
  · rw [w321629, w921241, w822315 j j' hj c, ← w410455]
    exact hL.2

theorem w559835 (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    pderiv j' (bind₁ (w381272 j c) H) = bind₁ (w381272 j c) (pderiv j' H) := by
  classical
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k ih =>
    have hk : pderiv j' (w381272 j c k) = bind₁ (w381272 j c) (pderiv j' (X k)) := by
      unfold w381272
      by_cases hkj : k = j'
      · subst hkj
        have : ¬ k < j := not_lt.mpr hj.le
        simp [pderiv_X, this]
      · split_ifs with hk
        · simp [pderiv_X, Pi.single_apply, hkj, hj.ne]
        · simp [pderiv_X, Pi.single_apply, hkj]
    simp only [map_mul, pderiv_mul, ih, bind₁_X_right, map_add, hk]

end w913498

open w913498 in
theorem w520021 : w316281 := by
  intro n j c b hc H
  exact ⟨w321629 j c H, w545393 j c H,
    (w836432 _ _ H (w381272 j c)).1 (b + 1) (by omega) (w602172 j c b hc),
    (w836432 _ _ H (w028712 j c)).1 (b + 1) (by omega) (w775545 j c b hc),
    w131738 j c H, w308741 j c H,
    fun j' hj => ⟨w685656 j j' hj c H, w559835 j j' hj c H⟩⟩


namespace w913498

variable {n : ℕ}

noncomputable def v887234 (j : Fin n) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i else if i = j then 1 else 0

def w454046 {L : Type} [Zero L] [One L] (j : Fin n) (x : Fin n → L) : Fin n → L :=
  fun i => if i < j then x i else if i = j then 1 else 0

noncomputable def w829784 {L : Type} [Field L] (j : Fin n) (w702372 : L) (l1 : Fin n → L) :
    MvPolynomial (Fin n) L :=
  C w702372 + ∑ i ∈ Finset.univ.filter (fun i => i < j), C (l1 i) * X i

theorem w941311 {L : Type} [Field L] (j : Fin n) (w702372 : L) (l1 : Fin n → L) (x : Fin n → L) :
    eval x (w829784 j w702372 l1) = w702372 + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * x i := by
  simp [w829784, map_sum]

theorem w045698 {L : Type} [Field L] (j : Fin n) (w702372 : L) (l1 : Fin n → L)
    (hl : w702372 ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) : w829784 j w702372 l1 ≠ 0 := by
  have key : ∃ x, eval x (w829784 j w702372 l1) ≠ 0 := by
    by_cases h0 : w702372 = 0
    · rcases hl with w918091 | ⟨i, hi, hli⟩
      · exact absurd h0 w918091
      · refine ⟨Pi.single i 1, ?_⟩
        rw [w941311, h0, zero_add, Finset.sum_eq_single i]
        · simpa using hli
        · intro k _ hk; simp [Pi.single_apply, hk]
        · intro hni; simp [hi] at hni
    · exact ⟨0, by rw [w941311]; simpa using h0⟩
  obtain ⟨x, hx⟩ := key
  intro h; apply hx; rw [h, map_zero]

theorem w259517 {L : Type} [Field L] (j : Fin n) (w702372 : L) (l1 : Fin n → L) :
    (w829784 j w702372 l1).totalDegree ≤ 1 := by
  unfold w829784
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_C]; omega
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (isHomogeneous_C_mul_X _ _).totalDegree_le

theorem w404248 {L : Type} [Field L] (p : MvPolynomial (Fin n) ℤ) :
    (map (Int.castRingHom L) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem w702192 {L : Type} [CommRing L] (v : Fin n → ℤ) (P : MvPolynomial (Fin n) ℤ) :
    (Int.castRingHom L) (eval v P) = eval (fun i => (v i : L)) (map (Int.castRingHom L) P) := by
  rw [eval_map]
  show (Int.castRingHom L) (eval₂ (RingHom.id ℤ) v P) = _
  rw [eval₂_comp_left, RingHom.comp_id]
  rfl

theorem w901290 {L : Type} [CommRing L] (j : Fin n) (G : MvPolynomial (Fin n) ℤ)
    (hG : G.vars ⊆ v746011 j) (D : ℕ) (x y : Fin n → L) (hxy : ∀ i, i ≤ j → x i = y i) :
    eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
      eval y (map (Int.castRingHom L) (homogeneousComponent D G)) := by
  show eval₂ (RingHom.id L) x _ = eval₂ (RingHom.id L) y _
  apply eval₂_congr
  intro i d hi hd
  apply hxy
  have hd' : G.coeff d ≠ 0 := by
    rw [coeff_map, coeff_homogeneousComponent] at hd
    split_ifs at hd
    · intro h0; apply hd; rw [h0, map_zero]
    · exact absurd (map_zero _) hd
  have w573381 : i ∈ G.vars := (mem_vars_iff_mem_support i).mpr ⟨d, mem_support_iff.mpr hd', hi⟩
  have := hG w573381
  simpa [v746011] using this

theorem w005689 {L : Type} [Field L] (F : MvPolynomial (Fin n) L) (D : ℕ)
    (hF : F.IsHomogeneous D) (a : L) (x : Fin n → L) :
    eval (a • x) F = a ^ D * eval x F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have w795580 : ∑ i, d i = D := by
    rw [hF.degree_eq_sum_deg_support hd]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi; simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w906045 (G : MvPolynomial (Fin n) ℤ) (hG : G ≠ 0) :
    homogeneousComponent G.totalDegree G ≠ 0 := by
  obtain ⟨d, hd, w795580⟩ := Finset.exists_mem_eq_sup G.support (Finset.nonempty_iff_ne_empty.mpr (fun h => hG (support_eq_empty.mp h)))
    (fun s => s.sum fun _ e => e)
  have w223204 : d.degree = G.totalDegree := by
    unfold totalDegree; rw [w795580]; rfl
  intro h0
  have : (homogeneousComponent G.totalDegree G).coeff d = G.coeff d := by
    rw [coeff_homogeneousComponent, if_pos w223204]
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  exact (mem_support_iff.mp hd) this.symm

theorem w832483 (j : Fin n) (i : Fin n) : (v887234 j i).totalDegree ≤ 1 := by
  unfold v887234
  split_ifs
  · rw [totalDegree_X]
  · rw [totalDegree_one]; omega
  · rw [totalDegree_zero]; omega

theorem w875510 {L : Type} [Field L] (j : Fin n) (P : MvPolynomial (Fin n) ℤ) (x : Fin n → L) :
    eval x (map (Int.castRingHom L) (bind₁ (v887234 j) P)) = eval (w454046 j x) (map (Int.castRingHom L) P) := by
  rw [eval_map, eval_map]
  show eval₂Hom (Int.castRingHom L) x (bind₁ (v887234 j) P) = _
  rw [eval₂Hom_bind₁]
  show eval₂ (Int.castRingHom L) _ P = eval₂ (Int.castRingHom L) _ P
  congr 1
  funext i
  simp only [v887234, w454046]
  split_ifs <;> simp

theorem w954616 (j : Fin n) (G : MvPolynomial (Fin n) ℤ) (w736210 : G ≠ 0) (hG : G.vars ⊆ v746011 j)
    (L : Type) [Field L] [CharZero L] (w702372 : L) (l1 : Fin n → L)
    (hl : w702372 ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) :
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
      w702372 + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
      w796539 j (bind₁ (w381272 j c) G) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = G.totalDegree := ⟨_, rfl⟩
  rw [← hD]
  have w235034 : homogeneousComponent D G ≠ 0 := by rw [hD]; exact w906045 G w736210
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have w307765 : map (Int.castRingHom L) (bind₁ (v887234 j) (homogeneousComponent D G)) ≠ 0 := by
    intro hQ
    have w264725 : ∀ x : Fin n → L,
        eval (w454046 j x) (map (Int.castRingHom L) (homogeneousComponent D G)) = 0 := by
      intro x; rw [← w875510, hQ, map_zero]
    have w724990 : (X j : MvPolynomial (Fin n) L) *
        map (Int.castRingHom L) (homogeneousComponent D G) = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, eval_X, map_zero]
      by_cases hx : x j = 0
      · rw [hx, zero_mul]
      · have w890153 : x = (x j) • ((x j)⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
        have e1 : eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
            (x j) ^ D * eval ((x j)⁻¹ • x) (map (Int.castRingHom L) (homogeneousComponent D G)) := by
          conv_lhs => rw [w890153]
          exact w005689 _ D ((homogeneousComponent_isHomogeneous D G).map _) _ _
        rw [e1, w901290 j G hG D _ (w454046 j ((x       j)⁻¹ • x)), w264725, mul_zero, mul_zero]
        intro i hi
        simp only [w454046]
        split_ifs with h1 h2
        · rfl
        · rw [h2]; simp [hx]
        · exact absurd (lt_of_le_of_ne hi h2) h1
    have w932139 : map (Int.castRingHom L) (homogeneousComponent D G) = 0 :=
      (mul_eq_zero.mp w724990).resolve_left (X_ne_zero j)
    apply w235034
    apply map_injective (Int.castRingHom L) (Int.cast_injective (α := L))
    rw [w932139, map_zero]
  have hp0 : map (Int.castRingHom L) (bind₁ (v887234 j) (homogeneousComponent D G)) * w829784 j w702372 l1 ≠ 0 :=
    mul_ne_zero w307765 (w045698 j w702372 l1 hl)
  have hpdeg : (map (Int.castRingHom L) (bind₁ (v887234 j) (homogeneousComponent D G)) *
      w829784 j w702372 l1).totalDegree ≤ D + 1 := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (w259517 j w702372 l1))
    refine (w404248 _).trans ?_
    refine ((w836432 _ _ _ _).2 (w832483 j)).trans ?_
    exact (homogeneousComponent_isHomogeneous D G).totalDegree_le
  obtain ⟨S, w677583⟩ : ∃ S : Finset L, S = (Finset.range (D + 2)).image (Nat.cast : ℕ → L) :=
    ⟨_, rfl⟩
  have hS : S.card = D + 2 := by
    rw [w677583, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have w240261 := schwartz_zippel_totalDegree hp0 S
  obtain ⟨f, hf, hfp⟩ : ∃ f ∈ Fintype.piFinset (fun _ : Fin n => S),
      eval f (map (Int.castRingHom L) (bind₁ (v887234 j) (homogeneousComponent D G)) *
        w829784 j w702372 l1) ≠ 0 := by
    by_contra w713276
    simp only [not_exists, not_and, not_not] at w713276
    rw [Finset.filter_true_of_mem w713276, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hS] at w240261
    have hpos : (0 : NNRat) < ((D + 2 : ℕ) : NNRat) := by positivity
    have h1 : (1 : NNRat) ≤ (((map (Int.castRingHom L) (bind₁ (v887234 j) (homogeneousComponent D G)) *
        w829784 j w702372 l1).totalDegree : ℕ) : NNRat) / ((D + 2 : ℕ) : NNRat) := by
      have w183632 : (((D + 2) ^ n : ℕ) : NNRat) ≠ 0 := by positivity
      push_cast at w240261 w183632 ⊢
      rw [div_self w183632] at w240261
      exact w240261
    rw [one_le_div hpos] at h1
    have h2 : D + 2 ≤ (map (Int.castRingHom L) (bind₁ (v887234 j) (homogeneousComponent D G)) *
        w829784 j w702372 l1).totalDegree := by exact_mod_cast h1
    omega
  have w296595 : ∀ i, ∃ a, a < D + 2 ∧ (a : L) = f i := by
    intro i
    have := Fintype.mem_piFinset.mp hf i
    rw [w677583, Finset.mem_image] at this
    obtain ⟨a, ha, w741467⟩ := this
    exact ⟨a, Finset.mem_range.mp ha, w741467⟩
  choose c0 hc0 hcf using w296595
  rw [map_mul, mul_ne_zero_iff] at hfp
  obtain ⟨w606310, hfl⟩ := hfp
  refine ⟨fun i => if i < j then c0 i else 0, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs
    · have := hc0 i; omega
    · omega
  · intro i hi; dsimp only; rw [if_neg (not_lt.mpr hi)]
  · rw [w941311] at hfl
    convert hfl using 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    dsimp only
    rw [if_pos hi.2, hcf i]
  · refine ⟨?_, ?_⟩
    · intro k hk
      have := vars_bind₁ (w381272 j _) G hk
      rw [Finset.mem_biUnion] at this
      obtain ⟨i, hi, hk'⟩ := this
      have hi' := hG hi
      simp only [v746011, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      rcases w500038 j _ i k hk' with rfl | rfl
      · exact hi'
      · exact le_rfl
    · rw [w321629, ← hD, w921241]
      intro hz
      apply w606310
      rw [w875510]
      have w573381 : w454046 j f = fun i => (((fun i => eval (Pi.single j 1)
          (w381272 j (fun i => if i < j then c0 i else 0) i)) i : ℤ) : L) := by
        funext i
        simp only [w454046, w381272]
        by_cases h1 : i < j
        · simp [h1, Pi.single_apply, h1.ne, hcf i]
        · by_cases h2 : i = j
          · simp [h1, h2, Pi.single_apply]
          · simp [h1, h2, Pi.single_apply]
      rw [w573381, ← w702192, hz, map_zero]

end w913498

open w913498 in
theorem w792406 : w138863 := by
  intro n j G w736210 hG L _ _ w702372 l1 hl
  exact w954616 j G w736210 hG L w702372 l1 hl

end w733392.E
