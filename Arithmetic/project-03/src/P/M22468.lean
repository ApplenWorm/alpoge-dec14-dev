module
public import P.M22492

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669

open MvPolynomial v160468

namespace w881748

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

private theorem w641975 {σ S : Type} [CommRing S] (I : Ideal S) (x : σ → S)
    (G : MvPolynomial σ ℤ) :
    Ideal.Quotient.mk I (aeval x G) = aeval (fun l => Ideal.Quotient.mk I (x l)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

private theorem w640723 {σ k S : Type} [Field k] [CommRing S] [Algebra k S] (I : Ideal S)
    (x : σ → S) (G : MvPolynomial σ k) :
    Ideal.Quotient.mk I (aeval x G) = aeval (fun l => Ideal.Quotient.mk I (x l)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

variable {𝒞 : Cone} {g : ℕ} {𝓗 : w303889 𝒞 g} {k : Type} [Field k]

private theorem w867756 {p : ℕ} {S : Type} [CommRing S] (I : Ideal S) {x : 𝒞.θ ⊕ 𝒞.η → S}
    {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → S} (hδ : w477103 p 𝒞.I x δ) :
    w477103 p 𝒞.I (fun l => Ideal.Quotient.mk I (x l)) fun G => Ideal.Quotient.mk I (δ G) := by
  refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, fun G hG => by dsimp only; rw [hδ.2 G hG, map_zero]⟩
  · try dsimp only
    rw [hδ.1.map_add, map_sub, map_add, map_mul, map_one, w339130]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w641975]
    try rfl
  · try dsimp only
    rw [hδ.1.map_mul, map_add, map_mul, map_mul, map_pow, map_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w641975]
    try rfl

private theorem w265307 {S : Type} [CommRing S] (I : Ideal S) {x v : 𝒞.θ ⊕ 𝒞.η → S}
    (w573381 : w303889.v864413 𝒞 x v) :
    w303889.v864413 𝒞 (fun l => Ideal.Quotient.mk I (x l)) fun l => Ideal.Quotient.mk I (v l) :=
  fun G hG => by
    have := congrArg (Ideal.Quotient.mk I) (w573381 G hG)
    simp only [map_sum, map_mul, w641975, map_zero] at this
    exact this

private def w840925 {ι : Type} (E : ι → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) (P : ι → 𝓗.w109972 k) :
    𝓗.w109972 k where
  Label := Σ ω, (P ω).Label
  const l f e := E l.1 * (P l.1).const l.2 f e
  lin l f e c := E l.1 * (P l.1).lin l.2 f e c

private theorem w712329 {ι : Type} (E : ι → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)
    (P : ι → 𝓗.w109972 k) {S : Type} [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S)
    (ξ : 𝒞.θ → S) (l : (w840925 E P).Label) (f : 𝒞.Φ) (e : 𝓗.E) :
    (w840925 E P).v080867 x ξ l f e = aeval x (E l.1) * (P l.1).v080867 x ξ l.2 f e := by
  simp only [w303889.w109972.v080867, w840925, map_mul, mul_add, Finset.mul_sum, mul_assoc]

private theorem w194121 (𝓗 : w303889 𝒞 g) (p : ℕ) [IsAlgClosed k] [DecidableEq k]
    {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {q : Polynomial ℤ} (b : ℕ)
    (w432456 : root.IsWeightedHomogeneous 𝒞.v668546 0) (hq : q.Monic)
    (w403134 : Polynomial.aeval root q ∈ 𝒞.I) (hsep : (q.map (Int.castRingHom k)).Separable)
    (w998640 : ∀ ω : k, Polynomial.aeval ω q = 0 → ∃ P : 𝓗.w109972 k, w193769 𝓗 root p b ω P) :
    ∃ P : 𝓗.w109972 k,
      (∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.v668546 (p * (𝒞.k₁ + 1) + b) ∧
        ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.v668546 (p * 𝒞.k₁ + b)) ∧
      (∀ (S : Type) [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.v606273 x → P.w431858 p x) ∧
      ∀ x : 𝒞.θ ⊕ 𝒞.η → k, 𝓗.v606273 x → ∀ f E₀, aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ,
        LinearIndependent k fun j l => P.v080867 x ξ l f (E₀ j) := by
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
  choose P hP using fun ω : s => w998640 ω ((hmem ω).mp ω.2)
  set E : s → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k := fun ω =>
    Polynomial.aeval (map (Int.castRingHom k) root) (Lagrange.basis s id ω) with w903910
  have hE : ∀ {S : Type} [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S) (ω : s),
      aeval x (E ω) = Polynomial.aeval (aeval x root) (Lagrange.basis s id ω) := by
    intro S _ _ x ω
    rw [w903910, ← Polynomial.aeval_algHom_apply, ← algebraMap_int_eq, aeval_map_algebraMap]
  have w950536 : ∀ ω, (E ω).IsWeightedHomogeneous 𝒞.v668546 0 := fun ω =>
    w704981 (fun d hd => w432456 fun h => hd (by rw [coeff_map, h, map_zero])) _
  have w307691 : ∀ {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S), (∀ G ∈ 𝒞.I, aeval x G = 0) →
      Polynomial.aeval (aeval x root) q = 0 := fun x hx => by
    rw [Polynomial.aeval_algHom_apply]; exact hx _ w403134
  refine ⟨w840925 E P, fun l f e => ?_, fun S _ _ x hx => ?_, fun x hx f E₀ w713276 ξ => ?_⟩
  · obtain ⟨h1, h2⟩ := (hP l.1).weight l.2 f e
    refine ⟨?_, fun c => ?_⟩ <;> dsimp only [w840925]
    · simpa only [zero_add] using (w950536 l.1).mul h1
    · simpa only [zero_add] using (w950536 l.1).mul (h2 c)
  · have hr : Polynomial.aeval (aeval x root) (Lagrange.nodal s id) = 0 := by
      rw [w146819, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]; exact w307691 x hx.1
    have w225853 : ∀ (ω : s) (a : S),
        Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S ω}) a = 0 →
        aeval x (E ω) * a = 0 := by
      intro ω a ha
      obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      rw [hE, mul_left_comm, w996116 ω.2 hr, mul_zero]
    have hL : ∀ ω : s, (P ω).w431858 p
        fun l => Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S ω}) (x l) := by
      intro ω
      refine (hP ω).w727006 _ _ ⟨fun G hG => ?_, ?_⟩ ?_
      · exact (w641975 _ x G).symm.trans (by rw [hx.1 G hG, map_zero])
      · obtain ⟨α, hα⟩ := hx.2
        exact ⟨α, (w641975 _ x _) ▸ hα.map _⟩
      · exact (w641975 _ x root).symm.trans ((Ideal.Quotient.eq.mpr
          (Ideal.mem_span_singleton_self _)).trans (Ideal.Quotient.mk_algebraMap _ _ _))
    have w107972 : ∀ (ω : s) (ξ : 𝒞.θ → S) l f e,
        Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S ω}) ((P ω).v080867 x ξ l f e) =
          (P ω).v080867 (fun l => Ideal.Quotient.mk _ (x l)) (fun c => Ideal.Quotient.mk _ (ξ c))
            l f e := by
      intro ω ξ l f e
      simp only [w303889.w109972.v080867, map_add, map_sum, map_mul, w640723]
    refine ⟨fun l f e => ?_, fun δ hδ l f f' e => ?_, fun ξ l f e E₀ => ?_,
      fun v w573381 a f E₀ hu w476996 w808970 l => ?_⟩
    · have key : ∑ c, aeval x ((w840925 E P).lin l f e c) * x (.inl c) ^ p =
          aeval x (E l.1) * ∑ c, aeval x ((P l.1).lin l.2 f e c) * x (.inl c) ^ p := by
        simp only [w840925, map_mul, Finset.mul_sum, mul_assoc]
      rw [key]
      refine w225853 l.1 _ ?_
      simp only [map_sum, map_mul, map_pow, w640723]
      exact (hL l.1).euler l.2 f e
    · have h := (hL l.1).cross _ (w867756 _ hδ) l.2 f f' e
      rw [w712329, w712329]
      have h' : Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1})
          (aeval x (𝒞.W f') ^ p * (P l.1).v080867 x (fun c => δ (X (.inl c))) l.2 f e -
            aeval x (𝒞.W f) ^ p * (P l.1).v080867 x (fun c => δ (X (.inl c))) l.2 f' e) = 0 := by
        rw [map_sub, map_mul, map_mul, map_pow, map_pow, w641975, w641975, w107972, w107972,
          sub_eq_zero]
        exact h
      linear_combination w225853 l.1 _ h'
    · have h := (hL l.1).cramer (fun c => Ideal.Quotient.mk _ (ξ c)) l.2 f e E₀
      simp only [w712329]
      have h' : Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1})
          (aeval x (𝓗.D E₀) ^ p * (P l.1).v080867 x ξ l.2 f e -
            ∑ j, 𝓗.v412643 x E₀ e j ^ p * (P l.1).v080867 x ξ l.2 f (E₀ j)) = 0 := by
        simp only [map_sub, map_mul, map_pow, map_sum, w641975, w107972, w303889.v412643]
        rw [sub_eq_zero]
        simp only [w303889.v412643] at h
        exact h
      rw [show ∑ j, 𝓗.v412643 x E₀ e j ^ p * (aeval x (E l.1) * (P l.1).v080867 x ξ l.2 f (E₀ j)) =
          aeval x (E l.1) * ∑ j, 𝓗.v412643 x E₀ e j ^ p * (P l.1).v080867 x ξ l.2 f (E₀ j) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      linear_combination w225853 l.1 _ h'
    · have h := (hL l.1).flat _ (w265307 _ w573381) a f E₀ (by
          have := hu.map (Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1}))
          simp only [map_mul, w641975] at this ⊢
          exact this) (fun e => Ideal.Quotient.mk _ (w476996 e)) (fun e' => by
          have := congrArg (Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1}))
            (w808970 e')
          simp only [w303889.v137121, map_sum, map_mul, w641975, map_zero] at this ⊢
          exact this) l.2
      have key : ∑ e, ∑ c, w476996 e ^ p * aeval x ((w840925 E P).lin l f e c) * v (.inl c) ^ p =
          aeval x (E l.1) *
            ∑ e, ∑ c, w476996 e ^ p * aeval x ((P l.1).lin l.2 f e c) * v (.inl c) ^ p := by
        simp only [w840925, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [key]
      refine w225853 l.1 _ ?_
      simp only [map_sum, map_mul, map_pow, w640723]
      exact h
  · have hj : aeval x root ∈ s := (hmem _).mpr (w307691 x hx.1)
    have w619460 := (hP ⟨_, hj⟩).rank x hx rfl f E₀ w713276 ξ
    have h1 : Polynomial.aeval (aeval x root) (Lagrange.basis s id ((⟨_, hj⟩ : s) : k)) = 1 := by
      rw [Polynomial.coe_aeval_eq_eval]; exact Lagrange.eval_basis_self (Set.injOn_id _) hj
    have w573381 : ∀ j l, (w840925 E P).v080867 x ξ ⟨⟨_, hj⟩, l⟩ f (E₀ j) =
        (P ⟨_, hj⟩).v080867 x ξ l f (E₀ j) := fun j l => by
      refine (w712329 E P x ξ ⟨⟨_, hj⟩, l⟩ f (E₀ j)).trans ?_
      show aeval x (E ⟨_, hj⟩) * (P ⟨_, hj⟩).v080867 x ξ l f (E₀ j) = _
      rw [hE, h1, one_mul]
    refine LinearIndependent.of_comp (LinearMap.funLeft k k
      (Sigma.mk (β := fun ω : s => (P ω).Label) ⟨_, hj⟩ :
        (P ⟨_, hj⟩).Label → (w840925 E P).Label)) ?_
    convert w619460 using 1
    funext j l
    exact w573381 j l

end w881748

public theorem w067325 : w881748 := by
  classical
  intro 𝒞 g 𝓗 b p₀ hroots p _ hp
  obtain ⟨root, q, w432456, hq, w403134, w264725⟩ := hroots
  obtain ⟨hΔ, hsep, w374571⟩ := w264725 p hp
  exact w881748.w194121 𝓗 p b w432456 hq w403134 hsep fun ω hω => by
    obtain ⟨𝒮, 𝒜, π, h, ℒ, P₀, P, hk, hcol⟩ := w374571 ω hω
    exact w881748.w439195 𝓗 π h P₀ P hΔ hk hcol

end w439130.w611278.w960669
