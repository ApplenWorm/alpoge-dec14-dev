import Mathlib

open Polynomial

namespace w947660

variable {R : Type*} [CommRing R]

private theorem w893794 (I : Ideal R) {a : R} (ha : a ∈ I) : a ∈ I ^ 1 := by
  rwa [pow_one]

private theorem w646425 (I : Ideal R) (r : R) : r ∈ I ^ 0 := by
  rw [pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

noncomputable def w329218 (I : Ideal R) (n : ℕ) : Submodule R ↥(reesAlgebra I) :=
  Submodule.comap (reesAlgebra I).val.toLinearMap
    (LinearMap.range (Polynomial.monomial (R := R) n))

theorem w197931 (I : Ideal R) (n : ℕ) (p : ↥(reesAlgebra I)) :
    p ∈ w329218 I n ↔ ∃ r ∈ I ^ n, (p : R[X]) = Polynomial.monomial n r := by
  have hmem : p ∈ w329218 I n ↔ ∃ r : R, Polynomial.monomial n r = (p : R[X]) := Iff.rfl
  rw [hmem]
  constructor
  · rintro ⟨r, hr⟩
    have hp : (p : R[X]).coeff n ∈ I ^ n := (mem_reesAlgebra_iff I _).mp p.2 n
    have w639332 : (Polynomial.monomial n r : R[X]).coeff n = r := by simp
    rw [← hr, w639332] at hp
    exact ⟨r, hp, hr.symm⟩
  · rintro ⟨r, -, hpr⟩
    exact ⟨r, hpr.symm⟩

theorem w756753 (I : Ideal R) (n : ℕ) (p : ↥(reesAlgebra I)) :
    p ∈ w329218 I n ↔ ∀ i, i ≠ n → (p : R[X]).coeff i = 0 := by
  have key : p ∈ w329218 I n ↔ ∃ r : R, Polynomial.monomial n r = (p : R[X]) := Iff.rfl
  rw [key]
  constructor
  · rintro ⟨r, hr⟩ i hi
    rw [← hr, Polynomial.coeff_monomial, if_neg (Ne.symm hi)]
  · intro h
    refine ⟨(p : R[X]).coeff n, ?_⟩
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simp
    · simp [Polynomial.coeff_monomial, Ne.symm hi, h i hi]

theorem w654836 (I : Ideal R) : (1 : ↥(reesAlgebra I)) ∈ w329218 I 0 := by
  show ((1 : ↥(reesAlgebra I)) : R[X]) ∈ LinearMap.range (Polynomial.monomial (R := R) 0)
  refine LinearMap.mem_range.2 ⟨1, ?_⟩
  simp

theorem w573492 (I : Ideal R) {m n : ℕ} {p q : ↥(reesAlgebra I)}
    (hp : p ∈ w329218 I m) (hq : q ∈ w329218 I n) :
    p * q ∈ w329218 I (m + n) := by
  have key : ∀ (k : ℕ) (x : ↥(reesAlgebra I)),
      x ∈ w329218 I k ↔ ∃ r : R, Polynomial.monomial k r = (x : R[X]) :=
    fun _ _ => Iff.rfl
  obtain ⟨a, ha⟩ := (key m p).1 hp
  obtain ⟨b, hb⟩ := (key n q).1 hq
  refine (key (m + n) (p * q)).2 ⟨a * b, ?_⟩
  have hpq : ((p * q : ↥(reesAlgebra I)) : R[X]) = (p : R[X]) * (q : R[X]) := rfl
  rw [hpq, ← ha, ← hb, Polynomial.monomial_mul_monomial]

instance w445135 (I : Ideal R) : SetLike.GradedMonoid (w329218 I) where
  one_mem := w654836 I
  mul_mem := @fun _ _ _ _ hp hq => w573492 I hp hq

theorem w093706 (I : Ideal R) : iSupIndep (w329218 I) := by
  intro n
  rw [Submodule.disjoint_def]
  intro p hp hp'
  have hcoeff : ∀ i, i ≠ n → (p : R[X]).coeff i = 0 :=
    (w756753 I n p).1 hp
  have w441061 : (⨆ (j : ℕ) (_ : j ≠ n), w329218 I j) ≤
      LinearMap.ker ((Polynomial.lcoeff R n).comp ((reesAlgebra I).val.toLinearMap)) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    have hx' := (w756753 I j x).1 hx n (Ne.symm hj)
    simpa [LinearMap.mem_ker, Polynomial.lcoeff_apply] using hx'
  have hpn : (p : R[X]).coeff n = 0 := by
    have h := w441061 hp'
    simpa [LinearMap.mem_ker, Polynomial.lcoeff_apply] using h
  have hp0 : (p : R[X]) = 0 := by
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simpa using hpn
    · simpa using hcoeff i hi
  exact Subtype.ext (by simpa using hp0)

private theorem w449832 (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ((p : R[X])).coeff i ∈ I ^ i := p.2 i

private theorem w099921 (I : Ideal R) {n : ℕ} {r : R} (hr : r ∈ I ^ n) :
    (⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩ : ↥(reesAlgebra I))
      ∈ w329218 I n := by
  refine (w756753 I n _).2 fun i hi => ?_
  show (Polynomial.monomial n r : R[X]).coeff i = 0
  rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]

theorem w240719 (I : Ideal R) : (⨆ n : ℕ, w329218 I n) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun p => ?_
  have w107972 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  have hsum : p = ∑ i ∈ (p : R[X]).support,
      (⟨Polynomial.monomial i ((p : R[X]).coeff i),
        reesAlgebra.monomial_mem.mpr (w449832 I p i)⟩ : ↥(reesAlgebra I)) :=
    w107972 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)
  rw [hsum]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i
    (w099921 I (w449832 I p i))

theorem w162292 (I : Ideal R) : DirectSum.IsInternal (w329218 I) := by
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (w329218 I)).2
    ⟨w093706 I, w240719 I⟩

private noncomputable def w399716 (I : Ideal R) :
    DirectSum ℕ (fun n => ↥(w329218 I n)) ≃ ↥(reesAlgebra I) :=
  Equiv.ofBijective (DirectSum.coeAddMonoidHom (w329218 I)) (w162292 I)

private theorem w518142 (I : Ideal R) :
    Function.LeftInverse (DirectSum.coeAddMonoidHom (w329218 I))
      ⇑(w399716 I).symm :=
  fun x => (w399716 I).apply_symm_apply x

private theorem w066686 (I : Ideal R) :
    Function.RightInverse (DirectSum.coeAddMonoidHom (w329218 I))
      ⇑(w399716 I).symm :=
  fun x => (w399716 I).symm_apply_apply x

noncomputable instance w788800 (I : Ideal R) :
    GradedAlgebra (w329218 I) where
  __ := w445135 I
  decompose' := ⇑(w399716 I).symm
  left_inv := w518142 I
  right_inv := w066686 I

theorem w348420 (I : Ideal R) (r : R) :
    algebraMap R ↥(reesAlgebra I) r ∈ w329218 I 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (w654836 I)

noncomputable def w796347 (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ↥(reesAlgebra I) :=
  ⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩

@[simp] theorem w070371 (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ((w796347 I n r hr : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial n r := rfl

theorem w123965 (I : Ideal R) {n : ℕ} {r : R} (hr : r ∈ I ^ n) :
    w796347 I n r hr ∈ w329218 I n := by
  rw [w197931]
  exact ⟨r, hr, w070371 I n r hr⟩

noncomputable def w448822 (I : Ideal R) (a : R) (ha : a ∈ I) : ↥(reesAlgebra I) :=
  w796347 I 1 a (w893794 I ha)

@[simp] theorem w840312 (I : Ideal R) (a : R) (ha : a ∈ I) :
    ((w448822 I a ha : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 a := rfl

theorem w441303 (I : Ideal R) {a : R} (ha : a ∈ I) :
    w448822 I a ha ∈ w329218 I 1 :=
  w123965 I (w893794 I ha)

noncomputable def w288251 (I : Ideal R) (a : ↥I) : ↥(reesAlgebra I) :=
  w448822 I (a : R) a.2

@[simp] theorem w113668 (I : Ideal R) (a : ↥I) :
    ((w288251 I a : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 (a : R) := rfl

theorem w096646 (I : Ideal R) (a : ↥I) : w288251 I a ∈ w329218 I 1 :=
  w441303 I a.2

private noncomputable def w950374 (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ↥(reesAlgebra I) :=
  w796347 I i ((p : R[X]).coeff i) (w449832 I p i)

private theorem w692883 (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ((w950374 I p i : ↥(reesAlgebra I)) : R[X])
      = Polynomial.monomial i ((p : R[X]).coeff i) := rfl

private theorem w040268 (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    w950374 I p i ∈ w329218 I i := by
  refine (w756753 I i _).2 fun j hj => ?_
  rw [w692883, Polynomial.coeff_monomial, if_neg (Ne.symm hj)]

private theorem w877799 (I : Ideal R) (p : ↥(reesAlgebra I)) :
    p = ∑ i ∈ (p : R[X]).support, w950374 I p i := by
  have w107972 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  exact w107972 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)

private theorem w623352 (I : Ideal R) :
    ∀ (n : ℕ) (r : R), r ∈ I ^ (n + 1) →
      ∀ x : ↥(reesAlgebra I), (x : R[X]) = Polynomial.monomial (n + 1) r →
        x ∈ Ideal.span (Set.range (w288251 I)) := by
  intro n
  induction n with
  | zero =>
    intro r hr x hx
    have hr' : r ∈ I := by simpa using hr
    have hxe : x = w288251 I ⟨r, hr'⟩ := Subtype.ext (hx.trans rfl)
    rw [hxe]
    exact Ideal.subset_span (Set.mem_range_self _)
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on'
      (C := fun s _ => ∀ x : ↥(reesAlgebra I),
        (x : R[X]) = Polynomial.monomial (n + 1 + 1) s →
          x ∈ Ideal.span (Set.range (w288251 I))) ?_ ?_ hr
    · intro m hm a ha x hx
      have hy : w796347 I (n + 1) m hm ∈ Ideal.span (Set.range (w288251 I)) :=
        ih m hm (w796347 I (n + 1) m hm) rfl
      have w734129 : ((w796347 I (n + 1) m hm * w288251 I ⟨a, ha⟩ : ↥(reesAlgebra I)) : R[X])
          = Polynomial.monomial (n + 1 + 1) (m * a) := by
        show (Polynomial.monomial (n + 1) m : R[X]) * Polynomial.monomial 1 a
            = Polynomial.monomial (n + 1 + 1) (m * a)
        rw [Polynomial.monomial_mul_monomial]
      have hxe : x = w796347 I (n + 1) m hm * w288251 I ⟨a, ha⟩ :=
        Subtype.ext (hx.trans w734129.symm)
      rw [hxe]
      exact Ideal.mul_mem_right _ _ hy
    · intro s hs t ht hs' ht' x hx
      have w387345 : s ∈ I ^ (n + 1 + 1) := by rw [pow_succ]; exact hs
      have htm : t ∈ I ^ (n + 1 + 1) := by rw [pow_succ]; exact ht
      have hxe : x = w796347 I (n + 1 + 1) s w387345
          + w796347 I (n + 1 + 1) t htm := by
        refine Subtype.ext ?_
        show (x : R[X]) = Polynomial.monomial (n + 1 + 1) s + Polynomial.monomial (n + 1 + 1) t
        rw [hx]
        exact map_add (Polynomial.monomial (R := R) (n + 1 + 1)) s t
      rw [hxe]
      exact add_mem (hs' _ rfl) (ht' _ rfl)

theorem w767624 (I : Ideal R) :
    (HomogeneousIdeal.irrelevant (w329218 I)).toIdeal ≤
      Ideal.span (Set.range (w288251 I)) := by
  intro p hp
  have hp1 : p ∈ HomogeneousIdeal.irrelevant (w329218 I) := hp
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hp1
  have hsum : p = ∑ i ∈ (p : R[X]).support, w950374 I p i := w877799 I p
  have w367975 : (GradedRing.proj (w329218 I) 0)
        (∑ i ∈ (p : R[X]).support, w950374 I p i)
      = ∑ i ∈ (p : R[X]).support, (GradedRing.proj (w329218 I) 0) (w950374 I p i) :=
    map_sum (GradedRing.proj (w329218 I) 0) (fun i => w950374 I p i)
      ((p : R[X]).support)
  have w342668 : ∑ i ∈ (p : R[X]).support,
      (GradedRing.proj (w329218 I) 0) (w950374 I p i) = 0 := by
    rw [← w367975, ← hsum]
    exact hp1
  have w240005 : ∑ i ∈ (p : R[X]).support,
      (GradedRing.proj (w329218 I) 0) (w950374 I p i)
      = (GradedRing.proj (w329218 I) 0) (w950374 I p 0) := by
    refine Finset.sum_eq_single 0 (fun i _ hi => ?_) (fun h0 => ?_)
    · rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne (w329218 I) (w040268 I p i) hi
    · have hc : (p : R[X]).coeff 0 = 0 :=
        not_not.mp (fun h => h0 (Polynomial.mem_support_iff.mpr h))
      have hz : w950374 I p 0 = 0 := by
        refine Subtype.ext ?_
        show Polynomial.monomial 0 ((p : R[X]).coeff 0) = (0 : R[X])
        rw [hc, map_zero]
      rw [hz, map_zero]
  have w333658 : w950374 I p 0 = 0 := by
    have h1 : (GradedRing.proj (w329218 I) 0) (w950374 I p 0) = 0 := by
      rw [← w240005]
      exact w342668
    rw [GradedRing.proj_apply,
      DirectSum.decompose_of_mem_same (w329218 I) (w040268 I p 0)] at h1
    exact h1
  rw [hsum]
  refine sum_mem fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [w333658]
    exact zero_mem _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact w623352 I k ((p : R[X]).coeff (k + 1))
      (w449832 I p (k + 1)) (w950374 I p (k + 1))
      (w692883 I p (k + 1))

private theorem w912394 (I : Ideal R) :
    ∀ (n : ℕ) (r : R), r ∈ I ^ n →
      ∃ x : ↥(reesAlgebra I), x ∈ Algebra.adjoin R (Set.range (w288251 I)) ∧
        (x : R[X]) = Polynomial.monomial n r := by
  intro n
  induction n with
  | zero =>
    intro r _
    refine ⟨algebraMap R ↥(reesAlgebra I) r, Subalgebra.algebraMap_mem _ r, ?_⟩
    rw [Polynomial.monomial_zero_left, Polynomial.C_eq_algebraMap]
    rfl
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro a ha b hb
      obtain ⟨x, hx, hxv⟩ := ih a ha
      refine ⟨x * w288251 I ⟨b, hb⟩,
        mul_mem hx (Algebra.subset_adjoin ⟨⟨b, hb⟩, rfl⟩), ?_⟩
      have hcoe : ((x * w288251 I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X])
          = (x : R[X]) * ((w288251 I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X]) := rfl
      have hg : ((w288251 I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 b := rfl
      rw [hcoe, hxv, hg, Polynomial.monomial_mul_monomial]
    · rintro u v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
      refine ⟨x + y, add_mem hx hy, ?_⟩
      have w698290 : ((x + y : ↥(reesAlgebra I)) : R[X]) = (x : R[X]) + (y : R[X]) := rfl
      rw [w698290, hxv, hyv, map_add]

theorem w392955 (I : Ideal R) :
    Algebra.adjoin R (Set.range (w288251 I)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p => ?_
  have w107972 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  have hsum : p = ∑ i ∈ (p : R[X]).support,
      (⟨Polynomial.monomial i ((p : R[X]).coeff i),
        reesAlgebra.monomial_mem.mpr (w449832 I p i)⟩ : ↥(reesAlgebra I)) :=
    w107972 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)
  rw [hsum]
  refine sum_mem fun i _ => ?_
  obtain ⟨x, hx, hxv⟩ :=
    w912394 I i ((p : R[X]).coeff i)
      (w449832 I p i)
  have hxe : x = (⟨Polynomial.monomial i ((p : R[X]).coeff i),
      reesAlgebra.monomial_mem.mpr (w449832 I p i)⟩ : ↥(reesAlgebra I)) :=
    Subtype.ext hxv
  subst hxe
  exact hx

private theorem w490034 (I : Ideal R) (m : ℕ) (r : R)
    (hr : r ∈ I ^ (m + 1)) :
    ∃ q ∈ Ideal.span (Set.range (w288251 I)), (q : R[X]) = Polynomial.monomial (m + 1) r := by
  rw [pow_succ] at hr
  refine Submodule.mul_induction_on hr ?_ ?_
  · intro x hx a ha
    refine ⟨w796347 I m x hx * w288251 I ⟨a, ha⟩,
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _)), ?_⟩
    show ((w796347 I m x hx : ↥(reesAlgebra I)) : R[X])
        * ((w288251 I ⟨a, ha⟩ : ↥(reesAlgebra I)) : R[X])
        = Polynomial.monomial (m + 1) (x * ((⟨a, ha⟩ : ↥I) : R))
    rw [w070371, w113668, Polynomial.monomial_mul_monomial]
  · rintro x y ⟨qx, w255491, hx⟩ ⟨w115766, w566506, hy⟩
    refine ⟨qx + w115766, Ideal.add_mem _ w255491 w566506, ?_⟩
    show ((qx : ↥(reesAlgebra I)) : R[X]) + ((w115766 : ↥(reesAlgebra I)) : R[X])
        = Polynomial.monomial (m + 1) (x + y)
    rw [hx, hy, map_add]

theorem w010416 (I : Ideal R) {n : ℕ} (hn : 0 < n) {r : R}
    (hr : r ∈ I ^ n) :
    w796347 I n r hr ∈ Ideal.span (Set.range (w288251 I)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨q, hq, hcoe⟩ := w490034 I m r hr
  have w221290 : w796347 I (m + 1) r hr = q :=
    Subtype.ext (by
      show Polynomial.monomial (m + 1) r = (q : R[X])
      exact hcoe.symm)
  rw [w221290]
  exact hq

noncomputable def w652371 (I : Ideal R) (a : ↥I) : ↥(w329218 I 1) :=
  ⟨w288251 I a, w096646 I a⟩

private theorem w452958 (I : Ideal R) (a b : ↥I) :
    w652371 I (a + b) = w652371 I a + w652371 I b := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 1 ((a : R) + (b : R)) : R[X])
      = Polynomial.monomial 1 (a : R) + Polynomial.monomial 1 (b : R)
  rw [map_add]

private theorem w440438 (I : Ideal R) (r : R) (a : ↥I) :
    w652371 I (r • a) = r • w652371 I a := by
  have key : (Polynomial.monomial 1 ((r • a : ↥I) : R) : R[X])
      = r • (Polynomial.monomial 1 ((a : ↥I) : R) : R[X]) := by
    simp [Polynomial.smul_monomial]
  exact Subtype.ext (Subtype.ext key)

noncomputable def w997278 (I : Ideal R) : ↥I →ₗ[R] ↥(w329218 I 1) where
  toFun := w652371 I
  map_add' := w452958 I
  map_smul' := fun r a => w440438 I r a

noncomputable def w671912 (I : Ideal R) (r : R) : ↥(w329218 I 0) :=
  ⟨w796347 I 0 r (w646425 I r),
    w123965 I (w646425 I r)⟩

private theorem w002116 (I : Ideal R) : w671912 I 1 = 1 := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (1 : R) : R[X]) = _
  exact Polynomial.monomial_zero_one

private theorem w449972 (I : Ideal R) (r s : R) :
    w671912 I (r * s) = w671912 I r * w671912 I s := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (r * s) : R[X])
      = (Polynomial.monomial 0 r : R[X]) * (Polynomial.monomial 0 s : R[X])
  exact (Polynomial.monomial_mul_monomial 0 0 r s).symm

private theorem w008046 (I : Ideal R) : w671912 I 0 = 0 := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (0 : R) : R[X]) = 0
  rw [map_zero]

private theorem w237896 (I : Ideal R) (r s : R) :
    w671912 I (r + s) = w671912 I r + w671912 I s := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (r + s) : R[X])
      = (Polynomial.monomial 0 r : R[X]) + (Polynomial.monomial 0 s : R[X])
  exact map_add (Polynomial.monomial (R := R) 0) r s

noncomputable def w195026 (I : Ideal R) : R →+* ↥(w329218 I 0) where
  toFun := w671912 I
  map_one' := w002116 I
  map_mul' := w449972 I
  map_zero' := w008046 I
  map_add' := w237896 I

@[simp] theorem w222406 (I : Ideal R) (r : R) :
    ((w195026 I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  show (Polynomial.monomial 0 r : R[X]) = Polynomial.C r
  simp

theorem w254378 (I : Ideal R) :
    Function.Injective (w195026 I) := by
  intro r s h
  have h1 := congrArg (fun x : ↥(w329218 I 0) => ((x : ↥(reesAlgebra I)) : R[X])) h
  have h2 : (Polynomial.monomial 0 r : R[X]) = Polynomial.monomial 0 s := h1
  have h3 : (Polynomial.monomial 0 r : R[X]).coeff 0 = (Polynomial.monomial 0 s : R[X]).coeff 0 :=
    congrArg (fun p : R[X] => p.coeff 0) h2
  simpa using h3

theorem w004366 (I : Ideal R) :
    Function.Surjective (w195026 I) := by
  rintro ⟨x, hx⟩
  have w734129 : ∀ i, i ≠ 0 → ((x : ↥(reesAlgebra I)) : R[X]).coeff i = 0 :=
    (w756753 I 0 x).1 hx
  refine ⟨((x : ↥(reesAlgebra I)) : R[X]).coeff 0, Subtype.ext (Subtype.ext ?_)⟩
  show (Polynomial.monomial 0 (((x : ↥(reesAlgebra I)) : R[X]).coeff 0) : R[X])
      = ((x : ↥(reesAlgebra I)) : R[X])
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]
    exact (w734129 i hi).symm

theorem w643251 (I : Ideal R) :
    Function.Bijective (w195026 I) :=
  ⟨w254378 I, w004366 I⟩

noncomputable def w538680 (I : Ideal R) : R ≃+* ↥(w329218 I 0) :=
  RingEquiv.ofBijective (w195026 I) (w643251 I)

@[simp] theorem w709474 (I : Ideal R) (r : R) :
    w538680 I r = w195026 I r := rfl

theorem w346961 (I : Ideal R) (r : R) :
    ((w538680 I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  simp only [w709474, w222406]

end w947660
