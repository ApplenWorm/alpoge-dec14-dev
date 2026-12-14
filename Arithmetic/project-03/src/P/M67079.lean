module
public import P.M04981
public import P.M92768

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w265599.w920247

open MvPolynomial w439130.V.w618655 Fintype w439130.w364882.v695077 Matrix

variable {N m : ℕ}

def equations {κ : Type} (f : κ → MvPolynomial (Fin N) ℤ) (b : Fin m → Fin N) :
    κ ⊕ Fin m → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)
  | .inl j => map C (f j)
  | .inr i => X (b i) - C (X i)

def w215121 {ν : Type} (F : ν → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) (D E : ℕ) :
    Matrix (w002308 (Fin N) E) ((ν × w002308 (Fin N) D) ⊕ Unit) (MvPolynomial (Fin m) ℤ) :=
  fun e q => match q with
    | .inl q => (monomial (q.2 : Fin N →₀ ℕ) 1 * F q.1).coeff e
    | .inr _ => if (e : Fin N →₀ ℕ) = 0 then -1 else 0

theorem w129322 {R : Type} [CommRing R] (φ : MvPolynomial (Fin m) ℤ →+* R) (s e : Fin N →₀ ℕ)
    (a : R) (F : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) :
    (monomial s a * map φ F).coeff e = a * φ ((monomial s 1 * F).coeff e) := by
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> simp [coeff_map]

theorem w230449 {ν R : Type} [Fintype ν] [CommRing R] (φ : MvPolynomial (Fin m) ℤ →+* R)
    (F : ν → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)) (D E : ℕ)
    (v : (ν × w002308 (Fin N) D) ⊕ Unit → R) (e : w002308 (Fin N) E) :
    ((w215121 F D E).map φ *ᵥ v) e = (∑ j, v324270 D (fun q => v (.inl q)) j * map φ (F j)).coeff e -
      if (e : Fin N →₀ ℕ) = 0 then v (.inr ()) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, w215121, Fintype.sum_prod_type,
    Finset.univ_unique, Finset.sum_singleton, v324270, Finset.sum_mul, coeff_sum, w129322]
  split_ifs <;> simp [mul_comm, sub_eq_add_neg]

theorem w934934 {R : Type} [CommRing R] {p q : MvPolynomial (Fin N) R} {D g : ℕ}
    (hp : ∀ s ∈ p.support, s ∈ w002308 (Fin N) D) (hq : q.totalDegree ≤ g) {e : Fin N →₀ ℕ}
    (he : e ∉ w002308 (Fin N) (D + g)) : (p * q).coeff e = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  by_contra h
  apply he
  have h1 := hp _ (mem_support_iff.2 (left_ne_zero_of_mul h))
  have h2 := w664966 hq (mem_support_iff.2 (right_ne_zero_of_mul h))
  rw [w058986] at h1 h2 ⊢
  intro i
  have hx' : x.1 + x.2 = e := by simpa using hx
  rw [← hx', Finsupp.add_apply]
  exact Nat.add_le_add (h1 i) (h2 i)

theorem w029658 {R ν : Type} [CommRing R] {D : ℕ} (c : ν × w002308 (Fin N) D → R) (j : ν) :
    ∀ s ∈ (v324270 D c j).support, s ∈ w002308 (Fin N) D := by
  intro s hs
  by_contra h
  apply mem_support_iff.1 hs
  simp only [v324270, coeff_sum, coeff_monomial]
  exact Finset.sum_eq_zero fun t _ => ite_eq_right_iff.2 fun ht => absurd (ht ▸ t.2) h

theorem w955726 {R S σ : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

def v341367 : MvPolynomial (Fin m) ℤ →+* FractionRing (MvPolynomial (Fin m) ℚ) :=
  (algebraMap (MvPolynomial (Fin m) ℚ) _).comp (map (Int.castRingHom ℚ))

theorem w913935 {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N}
    {r : MvPolynomial (Fin m) ℚ} (hr0 : r ≠ 0) (hr : rename b r ∈ w364882.w021699 ℚ f) :
    (1 : MvPolynomial (Fin N) (FractionRing (MvPolynomial (Fin m) ℚ))) ∈ Ideal.span (Set.range fun j =>
      map (v341367 (m := m)) (equations f b j)) := by
  classical
  set k := FractionRing (MvPolynomial (Fin m) ℚ)
  set τ : Fin m → k := fun i => algebraMap (MvPolynomial (Fin m) ℚ) k (X i) with hτ
  set J := Ideal.span (Set.range fun j => map (v341367 (m := m)) (equations f b j))
  have hinr : ∀ i, X (b i) - C (τ i) ∈ J := fun i =>
    Ideal.subset_span ⟨.inr i, by simp [equations, v341367, τ] <;> rfl⟩
  have hind : ∀ p : MvPolynomial (Fin m) k, rename b p - C (aeval τ p) ∈ J := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, map_add, map_add, add_sub_add_comm]; exact J.add_mem hp hq
    | mul_X p i hp =>
      have : rename b (p * X i) - C (aeval τ (p * X i)) =
          (rename b p - C (aeval τ p)) * X (b i) + C (aeval τ p) * (X (b i) - C (τ i)) := by
        simp only [map_mul, rename_X, aeval_X]; ring
      rw [this]
      exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ (hinr i))
  have w411111 : map (algebraMap ℚ k) (rename b r) ∈ J := by
    have h1 := Ideal.mem_map_of_mem (map (algebraMap ℚ k) : MvPolynomial (Fin N) ℚ →+* _) hr
    rw [w364882.w021699, Ideal.map_span] at h1
    refine (Ideal.span_le.2 ?_) h1
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨.inl j, ?_⟩
    show map v341367 (map C (f j)) = map (algebraMap ℚ k) (map (Int.castRingHom ℚ) (f j))
    rw [MvPolynomial.map_map, MvPolynomial.map_map]
    rw [RingHom.ext_int (v341367.comp C) ((algebraMap ℚ k).comp (Int.castRingHom ℚ))]
  have w709234 : aeval τ r = algebraMap (MvPolynomial (Fin m) ℚ) k r := by
    have : (aeval τ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] k).toRingHom = algebraMap (MvPolynomial (Fin m) ℚ) k := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        rw [eq_ratCast (algebraMap ℚ k), ← RingHom.comp_apply, eq_ratCast ((algebraMap _ k).comp C)]
      · simp [τ]
    exact DFunLike.congr_fun this r
  have w713276 : aeval τ r ≠ 0 := by
    rw [w709234]; exact fun h => hr0 (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) k (by rw [h, map_zero]))
  have hC : C (aeval τ r) ∈ J := by
    have h2 := hind (map (algebraMap ℚ k) r)
    rw [aeval_map_algebraMap, ← map_rename] at h2
    have := J.sub_mem w411111 h2
    rwa [sub_sub_cancel] at this
  have : (1 : MvPolynomial (Fin N) k) = C (aeval τ r)⁻¹ * C (aeval τ r) := by
    rw [← map_mul, inv_mul_cancel₀ w713276, map_one]
  rw [this]
  exact J.mul_mem_left _ hC

theorem w148041 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

theorem w037814 {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N} {g : ℕ}
    (hg : m ≤ g) (hf : ∀ j, v992012 g (f j)) (j : κ ⊕ Fin m) : (equations f b j).totalDegree ≤ g := by
  rcases j with j | i
  · exact (w955726 _ _).trans (hf j).1
  · have h1 : (X (b i) - C (X i) : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp)
    have : 1 ≤ g := by have := i.2; omega
    exact h1.trans this

theorem w022237 {κ : Type} {f : κ → MvPolynomial (Fin N) ℤ} {b : Fin m → Fin N} {g D E : ℕ}
    (hf : ∀ j, v992012 g (f j)) (e : w002308 (Fin N) E) (q : ((κ ⊕ Fin m) × w002308 (Fin N) D) ⊕ Unit) :
    v992012 (g + 2) (w215121 (equations f b) D E e q) := by
  have L := w951798 (Fin m) (Fin m)
  have hC : ∀ (a : ℤ), a.natAbs ≤ 2 ^ g → v992012 (g + 2) (C a : MvPolynomial (Fin m) ℤ) := fun a ha =>
    w148041 (by omega) ((L g g 0 0).2.2.2.1 a ha)
  have h0 : v992012 (g + 2) (0 : MvPolynomial (Fin m) ℤ) := (L (g + 2) 0 0 0).2.1
  rcases q with ⟨j | i, s⟩ | _
  · simp only [w215121, equations]
    rw [coeff_monomial_mul']
    split_ifs
    · rw [one_mul, coeff_map]
      exact hC _ (w775949 (hf j) _)
    · exact h0
  · simp only [w215121, equations]
    rw [coeff_monomial_mul']
    split_ifs
    · rw [one_mul, coeff_sub, coeff_X', coeff_C]
      have hX : v992012 (g + 1) (X i : MvPolynomial (Fin m) ℤ) := w148041 (by omega) ((L 1 1 0 0).2.2.1 i)
      have h1 : v992012 (g + 1) (1 : MvPolynomial (Fin m) ℤ) := by
        have := (L (g + 1) (g + 1) 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        simpa using this
      have w918091 : v992012 (g + 1) (0 : MvPolynomial (Fin m) ℤ) := (L (g + 1) 0 0 0).2.1
      have hA : v992012 (g + 1) (if Finsupp.single (b i) 1 = (e : Fin N →₀ ℕ) - (s : Fin N →₀ ℕ) then (1 : MvPolynomial (Fin m) ℤ) else 0) := by
        split_ifs <;> assumption
      have hB : v992012 (g + 1) (if (0 : Fin N →₀ ℕ) = (e : Fin N →₀ ℕ) - (s : Fin N →₀ ℕ) then (X i : MvPolynomial (Fin m) ℤ) else 0) := by
        split_ifs <;> assumption
      rw [sub_eq_add_neg]
      exact (L (g + 1) (g + 1) _ _).2.2.2.2.2.1 hA ((L (g + 1) (g + 1) _ 0).2.2.2.2.1 hB)
    · exact h0
  · simp only [w215121]
    split_ifs
    · simpa using hC (-1) (by simp [Nat.one_le_two_pow])
    · exact h0

theorem w169921 {G : ℕ → ℕ} (hG : w767388 G) {g N m c : ℕ} (h : N + m + c ≤ g) :
    m + (G g + g + 1) ^ N + ((c + m) * (G g + 1) ^ N + 1) ≤ G^[7] g := by
  have h1 : G g ≤ G^[1] g := le_rfl
  have hg1 : g ≤ G^[1] g := hG.w016201 1 g
  have h2 : G g + g ≤ G^[2] g := hG.v707039 h1 hg1
  have h3 : G g + g + 1 ≤ G^[3] g := (hG.v269580 _).trans_le (hG.v073861 h2)
  have hN : N ≤ G^[3] g := (by omega : N ≤ g).trans (hG.w016201 3 g)
  have h4 : (G g + g + 1) ^ N ≤ G^[4] g := hG.v049081 h3 hN
  have w110434 : (G g + 1) ^ N ≤ G^[4] g := (Nat.pow_le_pow_left (by omega) N).trans h4
  have hc : c + m ≤ G^[4] g := (by omega : c + m ≤ g).trans (hG.w016201 4 g)
  have h5 : (c + m) * (G g + 1) ^ N ≤ G^[5] g := hG.v904578 hc w110434
  have w911673 : (c + m) * (G g + 1) ^ N + 1 ≤ G^[6] g := (hG.v269580 _).trans_le (hG.v073861 h5)
  have w095809 : m + (G g + g + 1) ^ N ≤ G^[6] g :=
    hG.up (hG.v707039 ((by omega : m ≤ g).trans (hG.w016201 4 g)) h4) (by norm_num)
  exact hG.up (hG.v707039 w095809 w911673) (by norm_num)

public theorem w848909 : w171121 := by
  intro G hG lin g N m κ _ f b hcard hf ⟨r, hr0, hr⟩
  classical
  set k := FractionRing (MvPolynomial (Fin m) ℚ)
  set F := equations f b with w517647
  set w331580 : κ ⊕ Fin m → MvPolynomial (Fin N) k := fun j => map (v341367 (m := m)) (F j) with w715245
  have w921596 : ∀ j, (F j).totalDegree ≤ g := w037814 (by omega) hf
  have w695094 : ∀ j, (w331580 j).totalDegree ≤ g := fun j => (w955726 _ _).trans (w921596 j)
  obtain ⟨a, -, c, hc, w744135⟩ := lin.2.2.2.2.1 g k (Fin N) (κ ⊕ Fin m) w331580 1 1
    (by simp only [Fintype.card_fin, Fintype.card_sum]; omega) w695094 (by simp)
    ⟨0, by simpa using w913935 hr0 hr⟩
  simp only [one_pow, mul_one, totalDegree_one, zero_add] at hc w744135
  set D := G g with hD
  obtain ⟨⟨Q, hQ⟩, w153896⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (Fin m) ℚ)) (Finset.univ.biUnion fun j => (c j).support.image fun e => (c j).coeff e)
  have hint : ∀ j e, IsLocalization.IsInteger (MvPolynomial (Fin m) ℚ) (Q • (c j).coeff e) := by
    intro j e
    by_cases he : e ∈ (c j).support
    · exact w153896 _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ he⟩)
    · rw [notMem_support_iff.1 he, smul_zero]; exact ⟨0, map_zero _⟩
  choose y hy using hint
  set c' : κ ⊕ Fin m → MvPolynomial (Fin N) (MvPolynomial (Fin m) ℚ) :=
    fun j => ∑ e ∈ (c j).support, monomial e (y j e) with hc'
  have w421098 : ∀ j, (c' j).totalDegree ≤ D := by
    intro j
    refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun e he => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    exact (le_totalDegree he).trans (w744135 j)
  have w468614 : ∀ j, map (algebraMap _ k) (c' j) = C (algebraMap _ k Q) * c j := by
    intro j
    conv_rhs => rw [← support_sum_monomial_coeff (c j)]
    simp only [hc', map_sum, map_monomial, Finset.mul_sum, C_mul_monomial, hy, Algebra.smul_def]
  have w612022 : ∀ j, map (algebraMap _ k) (map (w364882.w110843 ℚ) (F j)) = w331580 j := by
    intro j
    simp only [w715245, MvPolynomial.map_map]
    rfl
  have hident : ∑ j, c' j * map (w364882.w110843 ℚ) (F j) = C Q := by
    apply map_injective _ (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) k)
    simp only [map_sum, map_mul, w468614, w612022, map_C, mul_assoc, ← Finset.mul_sum, ← hc, mul_one]
  set v : ((κ ⊕ Fin m) × w002308 (Fin N) D) ⊕ Unit → MvPolynomial (Fin m) ℚ :=
    fun q => match q with
      | .inl q => w029893 D c' q
      | .inr _ => Q with w573381
  have w013595 : v324270 D (fun q => v (.inl q)) = c' := w154515 w421098
  have w441061 : (w215121 F D (D + g)).map (w364882.w110843 ℚ) *ᵥ v = 0 := by
    funext e
    rw [w230449, Pi.zero_apply, w013595, hident, coeff_C]
    split_ifs with h1 h2 h2
    · simp [w573381]
    · exact absurd h1.symm h2
    · exact absurd h2 (Ne.symm h1)
    · simp
  have w740289 : w364882.v721114 (G^[7] g) (w215121 F D (D + g)) := by
    refine ⟨?_, fun e q => w148041 ?_ (w022237 hf e q)⟩
    · simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, w244493,
        Fintype.card_unit]
      exact w169921 hG hcard
    · exact (hG.w188650 g).trans (hG.w324033 (i := 1) (by norm_num) le_rfl)
  obtain ⟨M', B, hB, hAB, w990920⟩ := lin.1 (G^[7] g) (Fin m) _ _ (w215121 F D (D + g)) w740289
  obtain ⟨z, hz⟩ := w990920 ℚ trivial (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit v w441061
  have w307765 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  obtain ⟨l, hl⟩ : ∃ l, B (.inr ()) l ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h := congrFun hz (.inr ())
    simp [Matrix.mulVec, dotProduct, hcon, w573381] at h
    exact w307765 h.symm
  refine ⟨B (.inr ()) l, hl, w148041 ?_ (hB.2 _ _), ?_⟩
  · rw [← Function.iterate_succ_apply' G 7 g]
    exact hG.w324033 (by norm_num) le_rfl
  set w : ((κ ⊕ Fin m) × w002308 (Fin N) D) ⊕ Unit → MvPolynomial (Fin m) ℤ := fun q => B q l with hw
  have w088162 : ∀ e, (w215121 F D (D + g) *ᵥ w) e = 0 := fun e => by
    have := congrFun (congrFun hAB e) l
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hw] using this
  set P := ∑ j, v324270 D (fun q => w (.inl q)) j * F j with w799076
  have hP : P = C (w (.inr ())) := by
    refine MvPolynomial.ext _ _ fun e => ?_
    rw [coeff_C]
    by_cases he : e ∈ w002308 (Fin N) (D + g)
    · have h1 := w230449 (RingHom.id _) F D (D + g) w ⟨e, he⟩
      simp only [RingHom.coe_id, Matrix.map_id, MvPolynomial.map_id] at h1
      rw [w088162] at h1
      have h2 := sub_eq_zero.1 h1.symm
      rw [← w799076] at h2
      rw [h2]
      by_cases h0 : e = 0 <;> simp [h0, eq_comm]
    · have h0 : e ≠ 0 := fun h => he (h ▸ w058986.2 fun i => Nat.zero_le _)
      rw [ite_eq_right_iff.2 fun h => absurd h.symm h0, w799076, coeff_sum]
      exact Finset.sum_eq_zero fun j _ => w934934 (w029658 _ j) (w921596 j) he
  let ψ : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℤ) →+* MvPolynomial (Fin N) ℤ :=
    eval₂Hom (rename b).toRingHom X
  have w225531 : ∀ a, ψ (C a) = rename b a := fun a => eval₂Hom_C _ _ _
  have w837078 : ∀ j, ψ (F (.inl j)) = f j := by
    intro j
    show eval₂ (rename b).toRingHom X (map C (f j)) = f j
    rw [eval₂_map, RingHom.ext_int ((rename b).toRingHom.comp C) C, eval₂_eta]
  have w183767 : ∀ i, ψ (F (.inr i)) = 0 := by
    intro i
    show eval₂ (rename b).toRingHom X (X (b i) - C (X i)) = 0
    simp
  rw [← w225531, ← hP, w799076, map_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [map_mul]
  rcases j with j | i
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, (w837078 j).symm⟩)
  · rw [w183767 i, mul_zero]; exact zero_mem _

end w439130.w611278.w960669.w265599.w920247
