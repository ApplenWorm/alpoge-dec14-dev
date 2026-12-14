module
public import P.M00268
public import P.M69226
public import P.M14313
public import P.M03634

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w357961 w357961.w560388.w846893 w121505

variable {𝒞 : Cone} {d₀ d' : ℕ}

private theorem w047440 {c c' : Bool} {t : w121505 𝒞 d₀ d'}
    (h : w761997 c t) (hc : c' ≠ c) : ¬ w761997 c' t := by
  rcases t with ⟨c'', _ | _⟩ | _ <;>
    (simp_all only [ne_eq, w761997]; try exact fun h' => hc h'.symm)

private def w614688 (t : w121505 𝒞 d₀ d') : v973332 (w651953 𝒞 d₀ d') :=
  ⟨(t, 0), by simp [w651953]⟩

private def w801678 (K : Type) [CommRing K] (c : Bool) :
    Polynomial (v129527 K (w651953 𝒞 d₀ d')) :=
  Polynomial.X ^ d' + ∑ k : Fin d', Polynomial.C (X (w614688 (w572915 c k)) *
    X (w614688 (den c)) ^ (d' - 1 - (k : ℕ))) * Polynomial.X ^ (k : ℕ)

private def w817437 {K : Type} [CommRing K] (c : Bool) (D : ℕ)
    (H : Polynomial (v129527 K (w651953 𝒞 d₀ d'))) : Polynomial (v129527 K (w651953 𝒞 d₀ d')) :=
  ∑ k ∈ Finset.range (D + 1),
    Polynomial.C (H.coeff k * X (w614688 (den c)) ^ (D - k)) * Polynomial.X ^ k

private theorem w917248 {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {c : Polynomial R} (hc : c.Monic) (d : ℕ) (h : Polynomial R) :
    w880696 (c.map f) d (h.map f) = f (w880696 c d h) := by
  unfold w880696
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [w410636, w167703, Matrix.of_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private theorem w999769 {R : Type*} [CommRing R] {c : Polynomial R}
    (hc : c.Monic)
    {d : ℕ} (hd : c.natDegree = d) (h : Polynomial R) :
    w880696 c d h = (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hc).basis
      (AdjoinRoot.mk c h)).det := by
  subst hd
  have hM : w410636 c c.natDegree h =
      Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hc).basis (AdjoinRoot.mk c h) := by
    refine Matrix.ext fun i j => ?_
    erw [Algebra.leftMulMatrix_eq_repr_mul]
    erw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
    rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X]
    beta_reduce
    rw [← map_pow, ← map_mul, AdjoinRoot.modByMonicHom_mk, mul_comm]
    rfl
  rw [w880696, hM]
  rfl

private theorem w518188 {L : Type*} [Field L] [IsAlgClosed L] {n : Type*}
    [Fintype n] [DecidableEq n] {d : ℕ} (hn : Fintype.card n = d) (A : Matrix n n L)
    (r : Fin d → L)
    (hA : A.charpoly = ∏ σ, (Polynomial.X - Polynomial.C (r σ))) (h : Polynomial L) :
    (Polynomial.aeval A h).det = ∏ σ, h.eval (r σ) := by
  have hsplit : Polynomial.C h.leadingCoeff *
      (h.roots.map fun β => Polynomial.X - Polynomial.C β).prod = h :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree)
  obtain ⟨a, s, rfl⟩ : ∃ (a : L) (s : Multiset L), h = Polynomial.C a *
      (s.map fun β => Polynomial.X - Polynomial.C β).prod := ⟨_, _, hsplit.symm⟩
  have hβ : ∀ β : L, (A - Polynomial.aeval A (Polynomial.C β)).det =
      ∏ σ, (r σ - β) := by
    intro β
    have h1 := Matrix.eval_charpoly A β
    rw [hA, Polynomial.eval_prod] at h1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
    rw [Polynomial.aeval_C, show algebraMap L (Matrix n n L) β = Matrix.scalar n β from rfl,
      show A - Matrix.scalar n β = -(Matrix.scalar n β - A) by abel, Matrix.det_neg, ← h1, hn,
      show (fun σ => r σ - β) = fun σ => -(β - r σ) by funext σ; ring, Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin]
  clear hsplit
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Polynomial.aeval_C,
      Polynomial.eval_C, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show algebraMap L (Matrix n n L) a = Matrix.scalar n a from rfl, Matrix.scalar_apply,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, hn]
  | cons β s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, map_mul, Matrix.det_mul, ih,
      map_sub, Polynomial.aeval_X, hβ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private theorem w970102 {K : Type*} [Field K] {d : ℕ} (r : Fin d → K)
    (h : Polynomial K) :
    w880696 (∏ σ, (Polynomial.X - Polynomial.C (r σ))) d h = ∏ σ, h.eval (r σ) := by
  apply (algebraMap K (AlgebraicClosure K)).injective
  have w295639 : (∏ σ, (Polynomial.X - Polynomial.C (r σ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C (r σ)
  rw [← w917248 _ w295639, map_prod]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  set c' := ∏ σ, (Polynomial.X - Polynomial.C (algebraMap K (AlgebraicClosure K) (r σ)))
  have hc' : c'.Monic := Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have hd : c'.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp
  rw [w999769 hc' hd, ← AdjoinRoot.aeval_eq,
    ← Polynomial.aeval_algHom_apply,
    w518188 (by simp [hd]) _ (fun σ => algebraMap K (AlgebraicClosure K) (r σ))]
  · simp only [Polynomial.eval_map, Polynomial.eval₂_hom]
  · rw [← AdjoinRoot.powerBasis'_gen hc', charpoly_leftMulMatrix,
      AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hc'.ne_zero, hc'.leadingCoeff, inv_one,
      map_one, mul_one]

private theorem w659183 (𝒞 : Cone) (d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ) (p : ℕ)
    [Fact p.Prime] (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth) (hP : 𝒞.w103428 p g e b P)
    (c : Bool) : ∃ H : Polynomial (v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d')),
      H.natDegree ≤ p * w921811 d₀ d' g e a ∧
      (∀ k, ∀ v ∈ (H.coeff k).vars, v232321 c v.1.1) ∧
      ∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p (w121505 𝒞 d₀ d') S)
        (ρ : WittVector p S),
        (∀ i, w335304 x
          (w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0) →
        IsUnit ((x (den c)).coeff 0) →
        ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)).eval ρ = 0 →
        (x (den c)).coeff 0 ^ (p * w921811 d₀ d' g e a) * w521261 g a b a₀ c P x ρ =
          (H.map (ev (w080701.w702044 p) _ x).toRingHom).eval (ρ.coeff 0) := by
  obtain ⟨H, w795580, w573381, hH⟩ := w820191 c (p * w921811 d₀ d' g e a)
    (w328949 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (w080701.w702044 p) p g a b a₀ c P)
    (fun u => w795822 𝒞 d₀ d' g e b a p a₀ c P hP u) w645444
  refine ⟨H, w795580, w573381, fun S _ _ x ρ w775088 hu hρ => ?_⟩
  rw [hH x (ρ.coeff 0) hu.ne_zero, w304066 hP x ρ w775088 hu hρ]

private theorem w849074 {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) (i : ℕ) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else if i = d then 1 else 0 := by
  classical
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : i < d
  · rw [dite_eq_left h, ite_eq_right (Nat.ne_of_lt h), zero_add, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right]
      intro hik
      exact hk (Fin.ext hik.symm)
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    · simp only [add_zero]
    · intro k _
      rw [ite_eq_right]
      intro hk
      exact h (hk ▸ k.2)

private theorem w236758 (K : Type) [CommRing K] (c : Bool) :
    (w801678 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c).Monic := by
  unfold w801678
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem w774794 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x : w300491 p (w121505 𝒞 d₀ d') S) {c : Bool} {t : w121505 𝒞 d₀ d'}
    (h : w761997 c t) : w923613 x t = x t * Ring.inverse (x (den c)) := by
  unfold w923613
  cases c
  · rw [ite_eq_right (w047440 h (by decide)), ite_eq_left h]
  · rw [ite_eq_left h]

private theorem w638804 {p : ℕ} [Fact p.Prime] {S : Type} [Field S]
    [Algebra (w080701.w702044 p) S] (c : Bool) (x : w300491 p (w121505 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S) (hu : IsUnit ((x (den c)).coeff 0))
    (hs : (w026991 c).map (w335304 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ))) :
    (w801678 (w080701.w702044 p) c).map
        (ev (w080701.w702044 p) (w651953 𝒞 d₀ d') x).toRingHom =
      ∏ σ, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0 * (x (den c)).coeff 0)) := by
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
  have w143865 : (x (den c)).coeff 0 ≠ 0 := hu.ne_zero
  have hw : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ w143865
  have hinv : (Ring.inverse (x (den c))).coeff 0 = ((x (den c)).coeff 0)⁻¹ := by
    have h1 : (Ring.inverse (x (den c))).coeff 0 * (x (den c)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, Ring.inverse_mul_cancel _ hw, WittVector.one_coeff_zero]
    exact eq_inv_of_mul_eq_one_left h1
  have hφ : ∀ t,
      (ev (w080701.w702044 p) (w651953 𝒞 d₀ d') x).toRingHom (X (w614688 t)) =
        (x t).coeff 0 := by
    intro t
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
    rfl
  set q := ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)).map
    (WittVector.constantCoeff (p := p) (R := S)) with hq
  have w982762 : q = ∏ σ, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0)) := by
    rw [hq, hs, Polynomial.map_prod]
    simp [Polynomial.map_sub, WittVector.constantCoeff_apply]
  have w577688 : q.natDegree = d' := by
    rw [w982762, Polynomial.natDegree_prod_of_monic _ _ (fun σ _ => Polynomial.monic_X_sub_C _)]
    simp
  have w269974 : ∀ s : Finset (Fin d'),
      (∏ σ ∈ s, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0))).scaleRoots
          ((x (den c)).coeff 0) =
        ∏ σ ∈ s, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0 * (x (den c)).coeff 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.one_scaleRoots]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Polynomial.mul_scaleRoots_of_noZeroDivisors, ih, Polynomial.X_sub_C_scaleRoots]
  rw [← w269974 Finset.univ, ← w982762]
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, w577688, hq, Polynomial.coeff_map,
    Polynomial.coeff_map]
  unfold w801678 w026991
  rw [w849074, w849074]
  by_cases h : i < d'
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [map_mul, map_pow, hφ]
    rw [w335304, MvPolynomial.eval₂Hom_X',
      w774794 x (c := c) (t := w572915 c ⟨i, h⟩) rfl,
      WittVector.constantCoeff_apply, WittVector.mul_coeff_zero, hinv]
    have he : d' - i = (d' - 1 - i) + 1 := by omega
    rw [he, pow_succ]
    field_simp
  · rw [dite_eq_right h, dite_eq_right h]
    split_ifs with h2
    · subst h2
      simp
    · simp

private theorem w600377 {K S : Type} [CommRing K] [CommRing S]
    (φ : v129527 K (w651953 𝒞 d₀ d') →+* S)
    (c : Bool) {D : ℕ} {H : Polynomial (v129527 K (w651953 𝒞 d₀ d'))} (hD : H.natDegree ≤ D)
    (r : S) :
    ((w817437 c D H).map φ).eval (r * φ (X (w614688 (den c)))) =
      φ (X (w614688 (den c))) ^ D * (H.map φ).eval r := by
  unfold w817437
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (n := D + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hD)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul,
    map_pow, Polynomial.coeff_map]
  have hp : φ (X (w614688 (den c))) ^ D =
      φ (X (w614688 (den c))) ^ (D - k) * φ (X (w614688 (den c))) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [hp, mul_pow]
  ring

private theorem w699223 {K : Type} [CommRing K] (c : Bool) (D : ℕ)
    (H : Polynomial (v129527 K (w651953 𝒞 d₀ d')))
    (hH : ∀ k, ∀ v ∈ (H.coeff k).vars, v232321 c v.1.1) :
    ∀ v ∈ (w880696 (w801678 K c) d' (w817437 c D H)).vars, v232321 c v.1.1 := by
  set A := MvPolynomial.supported K {v : v973332 (w651953 𝒞 d₀ d') | v232321 c v.1.1} with hA
  set ι : A →+* v129527 K (w651953 𝒞 d₀ d') := A.val.toRingHom with hι
  have hX : ∀ t : w121505 𝒞 d₀ d', v232321 c t → (X (w614688 t) : v129527 K _) ∈ A :=
    fun t ht => by
      rcases subsingleton_or_nontrivial K with hK | hK
      · rw [Subsingleton.elim (X (w614688 t) : v129527 K (w651953 𝒞 d₀ d')) 0]
        exact A.zero_mem
      · exact MvPolynomial.X_mem_supported.2 ht
  have hC : ∀ a ∈ A, Polynomial.C a ∈ Polynomial.lifts ι :=
    fun a ha => Polynomial.C_mem_lifts ι ⟨a, ha⟩
  have hm : w801678 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈ Polynomial.lifts ι := by
    unfold w801678
    refine Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts ι _)
      (Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ (hC _ (A.mul_mem
        (hX (w572915 c k) rfl) (A.pow_mem (hX (den c) rfl) _))) (Polynomial.X_pow_mem_lifts ι _))
  have hh : w817437 c D H ∈ Polynomial.lifts ι := by
    unfold w817437
    refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _
      (hC _ (A.mul_mem ?_ (A.pow_mem (hX (den c) rfl) _))) (Polynomial.X_pow_mem_lifts ι _)
    exact MvPolynomial.mem_supported.2 fun v w573381 => hH k v w573381
  obtain ⟨q', hq', -, w295639⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hm (w236758 K c)
  obtain ⟨h', hh'⟩ := (Polynomial.mem_lifts _).1 hh
  have key : w880696 (w801678 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c) d'
      (w817437 c D H) ∈ A := by
    rw [← hq', ← hh', w917248 ι w295639]
    exact (w880696 q' d' h').2
  intro v w573381
  exact MvPolynomial.mem_supported.1 key w573381

private theorem w884843 (𝒞 : Cone) (d₀ d' g e b a k : ℕ) (a₀ : 𝒞.θ) (p : ℕ)
    [Fact p.Prime] (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth) (hP : 𝒞.w103428 p g e b P)
    (c : Bool) : ∃ R : v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d'),
      w647004 (d₀ := d₀) (d' := d') p g a b
        (2 * w921811 d₀ d' g e a * d' + k) a₀ c P R ∧
        ∀ v ∈ R.vars, v232321 c v.1.1 := by
  set a₁ := w921811 d₀ d' g e a with ha₁
  obtain ⟨H, w795580, w878389, hH⟩ := w659183 𝒞 d₀ d' g e b a a₀ p P hP c
  rw [← ha₁] at w795580 hH
  refine ⟨w880696 (w801678 (w080701.w702044 p) c) d' (w817437 c (p * a₁) H) *
    X (w614688 (den c)) ^ (p * k), ?_, ?_⟩
  · intro S _ _ x ρ w775088 hu hs
    set φ := (ev (w080701.w702044 p) (w651953 𝒞 d₀ d') x).toRingHom with hφ
    have hn : φ (X (w614688 (den c))) = (x (den c)).coeff 0 := by
      rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
      rfl
    have w432456 : ∀ σ,
        ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)).eval (ρ σ) = 0 := by
      intro σ
      rw [hs, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
    have h1 : (ev (w080701.w702044 p) (w651953 𝒞 d₀ d') x)
        (w880696 (w801678 (w080701.w702044 p) c) d' (w817437 c (p * a₁) H) *
          X (w614688 (den c)) ^ (p * k)) =
        φ (w880696 (w801678 (w080701.w702044 p) c) d' (w817437 c (p * a₁) H)) *
          φ (X (w614688 (den c))) ^ (p * k) := by
      rw [← map_pow, ← map_mul]
      rfl
    rw [h1, hn, ← w917248 φ (w236758 _ c), w638804 c x ρ hu hs,
      w970102]
    have h2 : ∀ σ,
        ((w817437 c (p * a₁) H).map φ).eval ((ρ σ).coeff 0 * (x (den c)).coeff 0) =
        (x (den c)).coeff 0 ^ (p * a₁) * ((x (den c)).coeff 0 ^ (p * a₁) *
          w521261 g a b a₀ c P x (ρ σ)) := by
      intro σ
      rw [← hn, w600377 φ c w795580, hn, hH S x (ρ σ) w775088 hu (w432456 σ)]
    simp_rw [h2]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · classical
    intro v w573381
    rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ w573381) with h | h
    · exact w699223 c _ H w878389 v h
    · have h' := MvPolynomial.vars_pow _ _ h
      rw [MvPolynomial.vars_X, Finset.mem_singleton] at h'
      subst h'
      rfl

private theorem w219424 :
    Primrec₂ fun N a : ℕ => 2 * w921811 N N N N a * N := by
  have w081924 : ∀ {f h : ℕ × ℕ → ℕ}, Primrec f → Primrec h → Primrec fun x => f x + h x :=
    fun hf hh => Primrec.nat_add.comp hf hh
  have hmul : ∀ {f h : ℕ × ℕ → ℕ}, Primrec f → Primrec h → Primrec fun x => f x * h x :=
    fun hf hh => Primrec.nat_mul.comp hf hh
  change Primrec fun x : ℕ × ℕ => 2 * w921811 x.1 x.1 x.1 x.1 x.2 * x.1
  unfold w921811
  repeat (first | exact Primrec.fst | exact Primrec.snd | exact Primrec.const _ |
    refine w081924 ?_ ?_ | refine hmul ?_ ?_)

theorem w484947 : w663747 := by
  refine ⟨fun N a => 2 * w921811 N N N N a * N, fun _ _ => 0,
    w219424.to_comp, (Primrec₂.const 0).to_comp, ?_⟩
  intro 𝒞 N d₀ d' g e b a a₀ h₀ h' hg he _ p _ _ _ P hP c
  have hle : 2 * w921811 d₀ d' g e a * d' ≤ 2 * w921811 N N N N a * N :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2
      (w439123 h₀ h' hg he le_rfl)) h'
  obtain ⟨R, hR, w573381⟩ := w884843 𝒞 d₀ d' g e b a
    (2 * w921811 N N N N a * N - 2 * w921811 d₀ d' g e a * d') a₀ p P hP c
  rw [Nat.add_sub_cancel' hle] at hR
  exact w830617 hR w573381

end w439130.w611278
