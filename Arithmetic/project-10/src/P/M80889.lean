module
public import P.M34407

@[expose] public section

namespace w439130.V.w618655
open MvPolynomial
open scoped Polynomial

private theorem w721988 {R : Type*} [CommRing R] {ι : Type*} (L : ι → R[X]) (b : ι → R)
    (hL : ∀ i, (L i).natDegree ≤ 1) (hb : ∀ i, (L i).coeff 1 = b i) (s : Finset ι) (m : ι → ℕ) :
    (∏ i ∈ s, L i ^ m i).natDegree ≤ ∑ i ∈ s, m i ∧
      (∏ i ∈ s, L i ^ m i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, b i ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (L j ^ m j).natDegree ≤ m j :=
      (Polynomial.natDegree_pow_le_of_le _ (hL j)).trans (by simp)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    have hc := Polynomial.coeff_pow_of_natDegree_le (m := m j) (hL j)
    rw [mul_one] at hc
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, hc, hb, ih.2]

private theorem w640925 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*}
    (Q : MvPolynomial ι R) (w : ι → S) (a : ι → R) {d : ℕ} (hd : Q.totalDegree ≤ d) :
    (aeval (fun i => Polynomial.C (algebraMap R S (a i)) * Polynomial.X +
      Polynomial.C (w i)) Q).natDegree ≤ d ∧
    (aeval (fun i => Polynomial.C (algebraMap R S (a i)) * Polynomial.X +
      Polynomial.C (w i)) Q).coeff d =
        algebraMap R S (eval a (homogeneousComponent d Q)) := by
  classical
  set L : ι → S[X] := fun i =>
    Polynomial.C (algebraMap R S (a i)) * Polynomial.X + Polynomial.C (w i)
  have key := fun e : ι →₀ ℕ => w721988 L (fun i => algebraMap R S (a i))
    (fun i => Polynomial.natDegree_linear_le) (fun i => by simp [L]) e.support e
  have w795580 : ∀ e ∈ Q.support, ∑ i ∈ e.support, e i ≤ d := fun e he => (le_totalDegree he).trans hd
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_, ?_⟩
  · exact Polynomial.natDegree_mul_le.trans (by simpa using (key e).1.trans (w795580 e he))
  rw [Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [Finsupp.degree_apply] at h
    subst h
    rw [(key e).2, MvPolynomial.eval_monomial, map_mul, Finsupp.prod, map_prod]
    simp
  · have hlt : ∑ i ∈ e.support, e i < d :=
      lt_of_le_of_ne (w795580 e he) (by rwa [Finsupp.degree_apply] at h)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((key e).1.trans_lt hlt), mul_zero]


private theorem w321573 {R ι : Type*} [CommRing R]
    {Q : MvPolynomial ι R} (hQ : Q ≠ 0) : homogeneousComponent Q.totalDegree Q ≠ 0 := by
  obtain ⟨e, he, hed⟩ := Finset.exists_mem_eq_sup Q.support (support_nonempty.mpr hQ)
    fun s => s.sum fun _ k => k
  intro h0
  have w795580 : e.degree = Q.totalDegree := by rw [Finsupp.degree_apply]; exact hed.symm
  have hc := congrArg (fun p : MvPolynomial ι R => p.coeff e) h0
  simp only [coeff_homogeneousComponent, w795580, ite_true] at hc
  exact mem_support_iff.mp he (by simpa using hc)

private theorem w145116 {F ι : Type*} [Field F] [CharZero F] [Finite ι]
    {Q : MvPolynomial ι F} (hQ : Q ≠ 0) : ∃ a : ι → ℕ, (∀ i, a i ≤ Q.totalDegree) ∧
      eval (fun i => (a i + 1 : F)) (homogeneousComponent Q.totalDegree Q) ≠ 0 := by
  classical
  by_contra! h
  set d := Q.totalDegree
  let S : ι → Finset F := fun _ => (Finset.range (d + 1)).image fun m : ℕ => (m + 1 : F)
  have hS : ∀ i, (S i).card = d + 1 := fun i => by
    rw [Finset.card_image_of_injective _ fun m n hmn => by simpa using hmn, Finset.card_range]
  refine w321573 hQ
    (eq_zero_of_eval_zero_at_prod_finset _ S (fun i => ?_) fun x hx => ?_)
  · rw [hS i, Nat.lt_succ_iff]
    exact (degreeOf_le_totalDegree (homogeneousComponent d Q) i).trans
      (homogeneousComponent_isHomogeneous d Q).totalDegree_le
  · choose m hm w978027 using fun i => Finset.mem_image.mp (hx i)
    have := h m fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hm i))
    rwa [show x = fun i => (m i + 1 : F) from funext fun i => (w978027 i).symm]

private theorem w744713 {R γ ι : Type*} [CommRing R] (cc : γ → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) (i : ι) :
    aeval (Sum.elim (fun j => C (cc j)) X) (pderiv (Sum.inr i) P) =
      pderiv i (aeval (Sum.elim (fun j => C (cc j)) X : γ ⊕ ι → MvPolynomial ι R) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with j | j
    · simp [hp]
    · simp only [map_mul, Derivation.leibniz, pderiv_X]
      simp [Pi.single_apply, apply_ite, hp]

private theorem w633062 {R γ ι : Type*} [CommRing R] [Nontrivial R] (cc : γ → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (aeval (Sum.elim (fun j => C (cc j)) X : γ ⊕ ι → MvPolynomial ι R) P).totalDegree ≤
      P.totalDegree := by
  classical
  have h1 : ∀ v, (Sum.elim (fun j => C (cc j)) X v : MvPolynomial ι R).totalDegree ≤ 1 := by
    rintro (j | j)
    · simp
    · exact (totalDegree_X j).le
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun e he => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun v _ => ?_).trans (le_totalDegree he))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e v) (h1 v))


private theorem w924115 {F K : Type*} [Field F] [Field K] [Algebra F K]
    {A : Subalgebra F K} {x : K} (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

private theorem w585541 {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    (A : Subalgebra F K) (Q : MvPolynomial ι F) (w : ι → A) (a : ι → F) (t : K)
    (ha : eval a (homogeneousComponent Q.totalDegree Q) ≠ 0)
    (ht : aeval (fun i => (w i : K) + algebraMap F K (a i) * t) Q = 0) : IsIntegral A t := by
  set u := eval a (homogeneousComponent Q.totalDegree Q)
  set R : Polynomial A := aeval (fun i => Polynomial.C (algebraMap F A (a i)) * Polynomial.X +
    Polynomial.C (w i)) Q with w726349
  obtain ⟨w795580, hcoeff⟩ := w640925 Q w a le_rfl
  rw [← w726349] at w795580 hcoeff
  have hR : R.natDegree = Q.totalDegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero w795580
    (by rw [hcoeff]; exact (map_ne_zero_iff _ (algebraMap F A).injective).mpr ha)
  refine ⟨Polynomial.C (algebraMap F A u⁻¹) * R,
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_, ?_⟩
  · rw [Polynomial.leadingCoeff, hR, hcoeff, ← map_mul, inv_mul_cancel₀ ha, map_one]
  · have w000881 : Polynomial.aeval t R = aeval (fun i => (w i : K) + algebraMap F K (a i) * t) Q := by
      rw [w726349, ← AlgHom.restrictScalars_apply F, ← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f : ι → K => aeval f Q) (funext fun i => ?_)
      simp only [AlgHom.restrictScalars_apply, map_add, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, ← IsScalarTower.algebraMap_apply]
      rw [add_comm]
      rfl
    rw [← Polynomial.aeval_def, map_mul, w000881, ht, mul_zero]

private theorem w707222 {F K : Type*} [Field F] [Field K] [Algebra F K]
    (B : Subalgebra F K) {s : Set K} (hs : ∀ y ∈ s, IsIntegral B y) {x : K}
    (hx : IsIntegral (Algebra.adjoin F s) x) : IsIntegral B x := by
  let C := integralClosure B K
  have hle : Algebra.adjoin F s ≤ C.restrictScalars F := Algebra.adjoin_le fun y hy => hs y hy
  obtain ⟨p, hp, hpx⟩ := hx
  let ψ : Algebra.adjoin F s →+* C := (Subalgebra.inclusion hle).toRingHom
  have w660189 : IsIntegral C x := ⟨p.map ψ, hp.map ψ, by rw [Polynomial.eval₂_map]; exact hpx⟩
  exact isIntegral_trans (R := B) (A := C) x w660189


private theorem w420331 {R K γ ι : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (cc : γ → R) (z : ι → K) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval z (aeval (Sum.elim (fun j => C (cc j)) X : γ ⊕ ι → MvPolynomial ι R) P) =
      aeval (Sum.elim (fun j => algebraMap R K (cc j)) z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => rcases v with j | j <;> simp [hp]

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, w573381⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, w573381⟩

private theorem w767388.v190449 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem w767388.w016201 {G : ℕ → ℕ} (hG : w767388 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG.v190449 _)

private theorem w767388.w496146 {G : ℕ → ℕ} (hG : w767388 G) {m n : ℕ} (hmn : m ≤ n)
    (b : ℕ) : G^[m] b ≤ G^[n] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Function.iterate_add_apply]
  exact hG.1.iterate m (hG.w016201 k b)

private theorem w902101 {G : ℕ → ℕ} (hG : w767388 G) (w571516 : v074912.w353828 G)
    (E : w198150) {h m n : ℕ} {u v : E.K} (hu : w854558 h E.y u) (w573381 : w854558 h E.y v)
    (hm : m ≤ 2 ^ G h) (hn : n ≤ 2 ^ G h) : w854558 (G^[5] h) E.y (m * u - n * v) := by
  have hu1 := w968506 (hG.v190449 h) hu
  have hv1 := w968506 (hG.v190449 h) w573381
  have hint : ∀ k : ℕ, k ≤ 2 ^ G h → w854558 (G (G h)) E.y (k : E.K) := fun k hk => by
    simpa using (w571516 E (G h) u u hu1 hu1).2.2.2.2.2 k (by simpa using hk)
  have w952903 := (w571516 E _ _ _ (hint m hm) (w968506 (hG.v190449 _) hu1)).2.1
  have w867565 := (w571516 E _ _ _ (hint n hn) (w968506 (hG.v190449 _) hv1)).2.1
  rw [sub_eq_add_neg]
  exact (w571516 E _ _ _ (w968506 (hG.v190449 _) w952903) (w571516 E _ _ _ w867565 w867565).2.2.1).1


private def w236291 (E : w198150) {γ ι : Type} [Fintype ι] (c : γ → E.K) (z : ι → E.K)
    (e : ℕ) : Prop :=
  ∃ (r : ℕ) (f : Fin r → E.K), r ≤ Fintype.card ι ∧
    (∀ k, f k ∈ Submodule.span ℤ (Set.range z)) ∧ (∀ k, w854558 e E.y (f k)) ∧
    AlgebraicIndependent (gen c) f ∧ ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range f)) (z i)

private theorem w206350 {G : ℕ → ℕ} (hG : w767388 G) (E : w198150)
    {γ ι : Type} [Fintype ι] (c : γ → E.K) (z : ι → E.K) (h m : ℕ)
    (hz : ∀ i, w854558 h E.y (z i)) (hind : AlgebraicIndependent (gen c) z) :
    w236291 E c z (G^[m] h) := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨Fintype.card ι, z ∘ e, le_rfl, fun k => Submodule.subset_span ⟨e k, rfl⟩,
    fun k => w968506 (hG.w016201 m h) (hz (e k)), hind.comp e e.injective,
    fun i => w924115 (Algebra.subset_adjoin ⟨e.symm i, by simp⟩)⟩

private theorem w589466 {G : ℕ → ℕ} (hG : w767388 G) (w571516 : v074912.w353828 G)
    (w886360 : v074912.w016549 G) (E : w198150) {γ : Type} [Fintype γ] (c : γ → E.K) (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] (z : ι → E.K) (h : ℕ), Fintype.card ι ≤ n → E.w889322 h c →
      E.w889322 h z → w236291 E c z (G^[5 * n] h) := by
  induction n with
  | zero =>
    intro ι _ z h hn _ hz
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hn)
    exact w206350 hG E c z h _ hz.2.2 algebraicIndependent_empty_type
  | succ n ih =>
    intro ι _ z h hn hc hz
    by_cases hind : AlgebraicIndependent (gen c) z
    · exact w206350 hG E c z h _ hz.2.2 hind
    classical
    obtain ⟨P, hPb, hP0, i0, w513159⟩ := w886360 E h γ ι c z hc hz hind
    let cc : γ → gen c := fun j => ⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
    let Q : MvPolynomial ι (gen c) := aeval (Sum.elim (fun j => C (cc j)) X) P
    have hQz : ∀ R : MvPolynomial (γ ⊕ ι) ℤ,
        aeval z (aeval (Sum.elim (fun j => C (cc j)) X) R : MvPolynomial ι (gen c)) =
          aeval (Sum.elim c z) R := fun R => w420331 cc z R
    have hQ : Q ≠ 0 := fun h0 => w513159 (by
      rw [← hQz, w744713]
      simp [Q, h0])
    obtain ⟨a, w437290, ha⟩ := w145116 hQ
    have w795580 : Q.totalDegree ≤ G h := (w633062 cc P).trans hPb.1
    have hb : ∀ i, a i + 1 ≤ 2 ^ G h := fun i =>
      (Nat.succ_le_succ ((w437290 i).trans w795580)).trans Nat.lt_two_pow_self
    have w055743 : ((a i0 + 1 : ℕ) : E.K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    let z' : {i // i ≠ i0} → E.K := fun i =>
      ((a i0 + 1 : ℕ) : E.K) * z i - ((a i + 1 : ℕ) : E.K) * z i0
    let A := Algebra.adjoin (gen c) (Set.range z')
    let t := z i0 / ((a i0 + 1 : ℕ) : E.K)
    have hinv : ((a i0 + 1 : ℕ) : E.K)⁻¹ ∈ A := by
      simpa using A.algebraMap_mem ((a i0 + 1 : ℕ) : gen c)⁻¹
    let w : ι → A := fun i => if hi : i = i0 then 0 else
      ⟨((a i0 + 1 : ℕ) : E.K)⁻¹ * z' ⟨i, hi⟩, A.mul_mem hinv (Algebra.subset_adjoin ⟨_, rfl⟩)⟩
    have hw : ∀ i, (w i : E.K) + algebraMap (gen c) E.K ((a i + 1 : ℕ) : gen c) * t = z i := by
      intro i
      by_cases hi : i = i0
      · subst hi
        simp [w, t]
        field_simp
      · simp [w, hi, z', t]
        field_simp
        ring
    have ht : IsIntegral A t :=
      w585541 A Q w (fun i => ((a i + 1 : ℕ) : gen c)) t
        (by simpa using ha) (by simp_rw [hw]; rw [hQz]; exact hP0)
    have w338755 : ∀ i, IsIntegral A (z i) := fun i => by
      rw [← hw i]
      exact (w924115 (w i).2).add ((w924115 (A.algebraMap_mem _)).mul ht)
    have hcard : Fintype.card {i // i ≠ i0} ≤ n :=
      Nat.lt_succ_iff.mp
        ((Fintype.card_subtype_lt (p := fun i => i ≠ i0) (x := i0) (by simp)).trans_le hn)
    have hmono := hG.w016201 5 h
    obtain ⟨r, f, hr, w477261, hsize, w797988, hint⟩ := ih _ z' (G^[5] h) hcard
      ⟨hc.1.trans hmono, hc.2.1.trans hmono, fun l => w968506 hmono (hc.2.2 l)⟩
      ⟨hz.1.trans hmono, (Fintype.card_subtype_le _).trans (hz.2.1.trans hmono),
        fun i => w902101 hG w571516 E (hz.2.2 i) (hz.2.2 i0) (hb i0) (hb i)⟩
    refine ⟨r, f, hr.trans (Fintype.card_subtype_le _), fun k => ?_, fun k => ?_, w797988,
      fun i => w707222 _ ?_ (w338755 i)⟩
    · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => ?_) (w477261 k)
      simp only [z', ← nsmul_eq_mul]
      exact sub_mem (nsmul_mem (Submodule.subset_span (Set.mem_range_self _)) _)
        (nsmul_mem (Submodule.subset_span (Set.mem_range_self _)) _)
    · rw [show 5 * (n + 1) = 5 * n + 5 by ring, Function.iterate_add_apply]
      exact hsize k
    · rintro _ ⟨i, rfl⟩
      exact hint i


theorem v074912.w138827 : v074912.w862428 := by
  intro G G' w513829 w571516 w886360 E g γ ι _ _ c z hc hz
  have hG := w513829.1
  obtain ⟨r, f, hr, w477261, hsize, hind, hint⟩ :=
    w589466 hG w571516 w886360 E c (Fintype.card ι) ι z g le_rfl hc hz
  choose ℓ hℓ using fun k => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (w477261 k)
  have hf : (fun k => ∑ i, (ℓ k i : E.K) * z i) = f := funext fun k => by
    rw [← hℓ k]
    simp [zsmul_eq_mul]
  have h5 : 5 * Fintype.card ι ≤ G^[99] g :=
    calc 5 * Fintype.card ι ≤ 5 * g := Nat.mul_le_mul_left 5 hz.2.1
      _ ≤ (g + 2) ^ 2 := by nlinarith [Nat.le_mul_self g]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
      _ ≤ G^[99] g := hG.w496146 (by norm_num : 1 ≤ 99) g
  have hbound : G^[5 * Fintype.card ι] g ≤ G' g :=
    (hG.w496146 h5 g).trans (by simpa [w126701] using w513829.2 g)
  have hg : g ≤ G' g := (hG.w016201 _ g).trans hbound
  subst hf
  refine ⟨r, ℓ, ⟨hc.1.trans hg, ?_, fun k => w968506 hbound (hsize k)⟩, hind, hint⟩
  rw [Fintype.card_fin]
  exact hr.trans (hz.2.1.trans hg)

end w439130.V.w618655
