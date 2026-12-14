module
public import P.M62118

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open w357961 w357961.w560388.w846893 MvPolynomial

section Witt

variable {p : ℕ} [Fact p.Prime] {σ A B : Type} [CommRing A] [CommRing B]

private theorem w812213 (f : A →+* B) (y : w300491 p σ A) (G : MvPolynomial σ ℤ) :
    aeval (w300491.map f y) G = WittVector.map f (aeval y G) := by
  have := DFunLike.congr_fun (comp_aeval y (WittVector.map (p := p) f).toIntAlgHom) G
  rw [AlgHom.comp_apply] at this
  exact this.symm

private theorem w122654 {k : Type} [Field k] [Algebra k A] [Algebra k B] {dep : σ → ℕ}
    (f : A →ₐ[k] B) (y : w300491 p σ A) (Q : v129527 k dep) :
    ev k dep (w300491.map (f : A →+* B) y) Q = f (ev k dep y Q) := by
  have := DFunLike.congr_fun (comp_aeval (fun v : v973332 dep => (y v.1.1).coeff v.1.2) f) Q
  simpa [ev, w300491.map, WittVector.map_coeff] using this.symm

private theorem w003304 {𝒞 : Cone} {y : w300491 p (𝒞.θ ⊕ 𝒞.η) A} (hy : 𝒞.w884527 y)
    (f : A →+* B) : 𝒞.w884527 (w300491.map f y) := by
  obtain ⟨hI, α, hα⟩ := hy
  refine ⟨fun G hG => by rw [w812213, hI G hG, map_zero], α, ?_⟩
  rw [w812213, WittVector.map_coeff]
  exact hα.map f

end Witt

private theorem w704981 {σ R M : Type} [CommSemiring R] [AddCommMonoid M]
    {w : σ → M} {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w 0) (F : Polynomial R) :
    (Polynomial.aeval φ F).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [smul_eq_C_mul]
  simpa using (isWeightedHomogeneous_C w (F.coeff i)).mul (hφ.pow i)

private theorem w996116 {k A : Type} [Field k] [DecidableEq k] [CommRing A]
    [Algebra k A] {s : Finset k} {ω : k} (hω : ω ∈ s) {r : A}
    (hr : Polynomial.aeval r (Lagrange.nodal s id) = 0) :
    Polynomial.aeval r (Lagrange.basis s id ω) * (r - algebraMap k A ω) = 0 := by
  have h : Lagrange.basis s id ω * (Polynomial.X - Polynomial.C ω) =
      Polynomial.C (Lagrange.nodalWeight s id ω) * Lagrange.nodal s id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hω, ← Lagrange.nodal_erase_eq_nodal_div hω,
      Lagrange.nodal_eq_mul_nodal_erase hω, id]
    ring
  simpa [hr] using congrArg (Polynomial.aeval r) h

section Cone

variable {𝒞 : Cone} {k : Type} [Field k] {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}

private theorem w033355 {A : Type} [CommRing A] [Algebra k A]
    {z : 𝒞.θ ⊕ 𝒞.η → A} {ω : k} (h : aeval z root = algebraMap k A ω) :
    ∀ G ∈ 𝒞.w878996 root ω, aeval z G = 0 := by
  refine fun G hG => (Ideal.span_le.mpr ?_ : 𝒞.w878996 root ω ≤ RingHom.ker (aeval z)) hG
  rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_C,
    ← algebraMap_int_eq, aeval_map_algebraMap, h, sub_self]

private theorem w893364 {q : Polynomial ℤ} (w403134 : Polynomial.aeval root q ∈ 𝒞.I)
    {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (y : w300491 p (𝒞.θ ⊕ 𝒞.η) A)
    (hy : ∀ G ∈ 𝒞.I, aeval y G = 0) :
    Polynomial.aeval (aeval (fun l => (y l).coeff 0) root) q = 0 := by
  have h := Polynomial.aeval_algHom_apply
    (WittVector.constantCoeff (p := p) (R := A)).toIntAlgHom (aeval y root) q
  rw [Polynomial.aeval_algHom_apply (aeval y) root q, hy _ w403134, map_zero] at h
  rw [← w692738]
  exact h

end Cone

theorem w663689 : w766978 := by
  classical
  intro 𝒞 p _ k _ _ root q g w c w432456 hq w403134 hsep w114966 D _ x hx
  have w912812 : q.map (Int.castRingHom k) ≠ 0 := (hq.map _).ne_zero
  set s := (q.map (Int.castRingHom k)).roots.toFinset with hs
  have w146819 : Lagrange.nodal s id = q.map (Int.castRingHom k) := by
    rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, hs, Multiset.toFinset_val,
      (Polynomial.nodup_roots hsep).dedup]
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map _)
      IsAlgClosed.card_roots_eq_natDegree
  have hmem : ∀ z : k, z ∈ s ↔ Polynomial.aeval z q = 0 := by
    intro z
    rw [hs, Multiset.mem_toFinset, Polynomial.mem_roots w912812, Polynomial.IsRoot.def,
      ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]
  choose P hPdeg w229202 w239323 using fun ω : s =>
    w114966 ω ((hmem ω).mp ω.2) {j // aeval (fun l => (x j l).coeff 0) root = (ω : k)}
      (fun j => x j.1) (fun j => hx j.1) fun j =>
        w033355 (j.2.trans (Algebra.algebraMap_self_apply _).symm)
  set ρ : v129527 k 𝒞.depth := rename (v545052 𝒞) (map (Int.castRingHom k) root) with hρ
  have w678663 : ∀ (A : Type) [CommRing A] [Algebra k A] (y : w300491 p (𝒞.θ ⊕ 𝒞.η) A),
      ev k 𝒞.depth y ρ = aeval (fun l => (y l).coeff 0) root := fun A _ _ y => by
    rw [hρ, w343774, ← algebraMap_int_eq, aeval_map_algebraMap]
  have w013895 : ρ.IsWeightedHomogeneous (fun v => 𝒞.v668546 v.1.1 * p ^ v.1.2) 0 :=
    w765534 p fun d hd =>
      w432456 fun h => hd (by rw [coeff_map, h, map_zero])
  have key : ∀ (A : Type) [CommRing A] [Algebra k A] (y : w300491 p (𝒞.θ ⊕ 𝒞.η) A), 𝒞.w884527 y →
      (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) *
          ev k _ y (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) =
        (aeval y (𝒞.W f)).coeff 0 ^ (p * g) *
          ev k _ y (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f')) ∧
      ∀ f (t : WittVector p A), t.coeff 0 = 1 →
        ev k _ (fun l => t ^ 𝒞.v668546 l * y l)
            (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) =
          ev k _ y (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) := by
    intro A _ _ y hy
    set r := aeval (fun l => (y l).coeff 0) root with w125413
    have hr : Polynomial.aeval r (Lagrange.nodal s id) = 0 := by
      rw [w146819, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
      exact w893364 w403134 y hy.1
    have w107972 : ∀ y' : w300491 p (𝒞.θ ⊕ 𝒞.η) A,
        (fun l => (y' l).coeff 0) = (fun l => (y l).coeff 0) → ∀ f,
        ev k _ y' (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) =
        ∑ ω : s, Polynomial.aeval r (Lagrange.basis s id ω) * ev k _ y' (P ω f) := by
      intro y' hy' f
      simp only [map_sum, map_mul, ← Polynomial.aeval_algHom_apply, w678663, hy', ← w125413]
    have w225853 : ∀ ω : s, ∀ a : A,
        Ideal.Quotient.mk (Ideal.span {r - algebraMap k A ω}) a = 0 →
        Polynomial.aeval r (Lagrange.basis s id ω) * a = 0 := by
      intro ω a ha
      obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      rw [mul_left_comm, w996116 ω.2 hr, mul_zero]
    have hquot : ∀ ω : s,
        (∀ f f', Ideal.Quotient.mk (Ideal.span {r - algebraMap k A ω})
          ((aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P ω f) -
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P ω f')) = 0) ∧
        ∀ f (t : WittVector p A), t.coeff 0 = 1 →
          Ideal.Quotient.mk (Ideal.span {r - algebraMap k A ω})
            (ev k _ (fun l => t ^ 𝒞.v668546 l * y l) (P ω f) - ev k _ y (P ω f)) = 0 := by
      intro ω
      set I := Ideal.span {r - algebraMap k A ω}
      set π := Ideal.Quotient.mkₐ k I
      have w513829 : ∀ G ∈ 𝒞.w878996 root (ω : k),
          aeval (fun l => (w300491.map (π : A →+* A ⧸ I) y l).coeff 0) G = 0 := by
        refine w033355 ?_
        rw [← w692738, w812213, WittVector.map_coeff, w692738, ← w125413,
          ← π.commutes]
        exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
      obtain ⟨h1, h2⟩ := w239323 ω _ (w300491.map (π : A →+* A ⧸ I) y) (w003304 hy _) w513829
      refine ⟨fun f f' => ?_, fun f t ht => ?_⟩
      · have := h1 f f'
        rw [w812213, w812213, WittVector.map_coeff, WittVector.map_coeff, w122654,
          w122654] at this
        rw [← Ideal.Quotient.mkₐ_eq_mk k, map_sub, map_mul, map_mul, map_pow, map_pow]
        exact sub_eq_zero.mpr this
      · have := h2 f (WittVector.map (π : A →+* A ⧸ I) t)
          (by rw [WittVector.map_coeff, ht, map_one])
        have w167635 : (fun l => WittVector.map (π : A →+* A ⧸ I) t ^ 𝒞.v668546 l *
            w300491.map (π : A →+* A ⧸ I) y l) =
            w300491.map (π : A →+* A ⧸ I) (fun l => t ^ 𝒞.v668546 l * y l) := by
          funext l
          simp [w300491.map]
        rw [w167635, w122654, w122654] at this
        rw [← Ideal.Quotient.mkₐ_eq_mk k, map_sub]
        exact sub_eq_zero.mpr this
    refine ⟨fun f f' => ?_, fun f t ht => ?_⟩
    · rw [w107972 y rfl, w107972 y rfl, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      linear_combination w225853 ω _ ((hquot ω).1 f f')
    · have w378092 : (fun l => (t ^ 𝒞.v668546 l * y l).coeff 0) = fun l => (y l).coeff 0 :=
        funext fun l => w859663 ht _ _
      rw [w107972 _ w378092, w107972 y rfl]
      refine Finset.sum_congr rfl fun ω _ => ?_
      linear_combination w225853 ω _ ((hquot ω).2 f t ht)
  refine ⟨fun f => ∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f,
    fun f => ?_, fun f => ?_, fun j => ?_, fun A _ _ y hy => (key A y hy).1,
    fun A _ _ y hy => (key A y hy).2⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun ω _ => ?_
    simpa using (w704981 w013895 _).mul (hPdeg ω f).1
  · refine Finset.sup_le fun d hd => ?_
    obtain ⟨ω, -, hd⟩ := Finset.mem_biUnion.mp (support_sum hd)
    exact (le_weightedTotalDegree _ hd).trans
      ((w879753 (w704981
        (w062036 _) _) _).trans (hPdeg ω f).2.2)
  · set r := aeval (fun l => (x j l).coeff 0) root
    have hj : r ∈ s := (hmem _).mpr (w893364 w403134 (x j) (hx j).1)
    obtain ⟨f, hf⟩ := w229202 ⟨r, hj⟩ ⟨j, rfl⟩
    refine ⟨f, ?_⟩
    have w000881 : ∀ ω : s, ev _ _ (x j) (Polynomial.aeval ρ (Lagrange.basis s id ω)) =
        (Lagrange.basis s id ω).eval r := fun ω => by
      rw [← Polynomial.aeval_algHom_apply, w678663]
      exact congrFun (Polynomial.coe_aeval_eq_eval _) _
    rw [map_sum, Finset.sum_eq_single ⟨r, hj⟩ ?_ (by simp)]
    · have h1 : (Lagrange.basis s id (⟨r, hj⟩ : s)).eval r = 1 :=
        Lagrange.eval_basis_self (Set.injOn_id _) hj
      rw [map_mul, w000881, h1, one_mul]
      exact hf
    · intro ω _ hω
      have h0 : (Lagrange.basis s id ω).eval r = 0 :=
        Lagrange.eval_basis_of_ne (v := id) (j := r) (Subtype.coe_injective.ne hω) hj
      rw [map_mul, w000881, h0, zero_mul]

end w439130.w611278.w451509
