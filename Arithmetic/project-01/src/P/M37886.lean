import P.M89221
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace w341306

namespace w853855

theorem gen {A B : Type} [CommRing A] [CommRing B] {t : Finset A} (ht : Algebra.adjoin ℤ (t : Set A) = ⊤)
    (f : A →+* B) (S : Subring B) (h : ∀ x ∈ t, f x ∈ S) (a : A) : f a ∈ S := by
  have m : a ∈ Algebra.adjoin ℤ (t : Set A) := by rw [ht]; exact Algebra.mem_top
  induction m using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => rw [eq_intCast (algebraMap ℤ A) r, map_intCast]; exact intCast_mem S r
  | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy

theorem v688444 {A K : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
    [IsFractionRing A K] (x : K) (h : ∀ O : ValuationSubring K, (∀ a, algebraMap A K a ∈ O) → x ∈ O) :
    ∃ a, algebraMap A K a = x := by
  have h1 : x ∈ (integralClosure (Subring.closure (Set.range (algebraMap A K))) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => h V.1 fun a => V.2 ⟨a, rfl⟩
  let φ : A →+* Subring.closure (Set.range (algebraMap A K)) :=
    (algebraMap A K).codRestrict _ fun a => Subring.subset_closure ⟨a, rfl⟩
  have hs : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    have le : Subring.closure (Set.range (algebraMap A K)) ≤ (algebraMap A K).range :=
      Subring.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩)
    obtain ⟨a, rfl⟩ := le hy
    exact ⟨a, rfl⟩
  have h2 : IsIntegral (Subring.closure (Set.range (algebraMap A K))) x := h1
  obtain ⟨p, pm, w855738⟩ := h2
  obtain ⟨q, rfl, -, w693447⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective φ hs p)) pm
  have e : (algebraMap (Subring.closure (Set.range (algebraMap A K))) K).comp φ = algebraMap A K :=
    RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, e] at w855738
  exact IsIntegrallyClosed.algebraMap_eq_of_integral ⟨q, w693447, w855738⟩

theorem lift {A K : Type} [CommRing A] [Field K] [Algebra A K] {n : ℕ} (inj : Function.Injective (algebraMap A K))
    (γ : GL (Fin n) K) (h : ∀ i j, ∃ a, algebraMap A K a = γ.val i j)
    (h' : ∀ i j, ∃ a, algebraMap A K a = (γ⁻¹).val i j) : ∃ g : GL (Fin n) A, g.val.map (algebraMap A K) = γ.val := by
  choose M hM using h
  choose M' hM' using h'
  have e1 : (Matrix.of M).map (algebraMap A K) = γ.val := Matrix.ext hM
  have e2 : (Matrix.of M').map (algebraMap A K) = (γ⁻¹).val := Matrix.ext hM'
  have m768693 : ∀ N N' : Matrix (Fin n) (Fin n) A, N.map (algebraMap A K) = N'.map (algebraMap A K) → N = N' :=
    fun N N' e => Matrix.ext fun i j => inj (congrFun (congrFun e i) j)
  refine ⟨⟨Matrix.of M, Matrix.of M', m768693 _ _ ?_, m768693 _ _ ?_⟩, e1⟩
  · rw [Matrix.map_mul, e1, e2, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Units.mul_inv γ
  · rw [Matrix.map_mul, e1, e2, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Units.inv_mul γ

theorem v044035 (w582664 : w711768) (w855738 : w449748) (w537118 : w840555) (sh : w564828) (w731930 : w423808) (n d : ℕ) (hd : 3 ≤ d)
    (A K Ω : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [w785716 : Algebra.FiniteType ℤ A] [Field K]
    [CharZero K] [Algebra A K] [IsFractionRing A K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] :
    ∃ T : Finset (MvPolynomial (Fin n) A), ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d →
      w209013 F → ∃ F₀ ∈ T, ∃ g : GL (Fin n) A, F = subst g.val F₀ := by
  classical
  obtain ⟨t, ht⟩ := w785716.out
  have inj := IsFractionRing.injective A K
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have fg : (⊤ : IntermediateField ℚ K).FG := by
    refine ⟨t.image (algebraMap A K), top_le_iff.1 fun x _ => ?_⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A x
    have m : ∀ c, algebraMap A K c ∈ IntermediateField.adjoin ℚ ((t.image (algebraMap A K) : Finset K) : Set K) :=
      gen ht (algebraMap A K)
        (IntermediateField.adjoin ℚ ((t.image (algebraMap A K) : Finset K) : Set K)).toSubfield.toSubring
        fun y hy => IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy))
    exact div_mem (m a) (m b)
  have good : ∀ F : MvPolynomial (Fin n) A, w209013 F → ∀ O : ValuationSubring K,
      (∀ a, algebraMap A K a ∈ O) → w966096 O (map (algebraMap A K) F) := by
    intro F hF O h
    let ψ : A →+* O := (algebraMap A K).codRestrict O h
    have e : O.subtype.comp ψ = algebraMap A K := RingHom.ext fun _ => rfl
    exact ⟨map ψ F, by rw [map_map, e], ((w582664 n A F).2.2.2.2.2.1 _ ψ).2.2.2.2 hF⟩
  obtain ⟨ι, hι⟩ : ∃ ι : A →+* Ω, (algebraMap K Ω).comp (algebraMap A K) = ι := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := w855738 n d hd Ω (t.image ι)
  have cls : ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d → w209013 F →
      ∃ g : GL (Fin n) Ω, subst g.val (map ι F) ∈ s := by
    intro F h1 h2
    let φ : A →+* Subring.closure ((t.image ι : Finset Ω) : Set Ω) := ι.codRestrict _
      (gen ht ι _ fun y hy => Subring.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy)))
    have e : (Subring.subtype _).comp φ = ι := RingHom.ext fun _ => rfl
    obtain ⟨g, hg⟩ := hs (map φ F) (h1.map φ) (((w582664 n A F).2.2.2.2.2.1 _ φ).2.2.2.2 h2)
    rw [map_map, e] at hg
    exact ⟨g, hg⟩
  have key : ∀ G : MvPolynomial (Fin n) Ω, ∃ u : Set (MvPolynomial (Fin n) A), u.Finite ∧
      ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d → w209013 F → ∀ g : GL (Fin n) Ω,
        subst g.val (map ι F) = G → ∃ F₀ ∈ u, ∃ g : GL (Fin n) A, F = subst g.val F₀ := by
    intro G
    obtain ⟨u, u1, w780697, w991243⟩ := w731930 n d K Ω (algebraMap A K '' (t : Set A)) (map (algebraMap A K) ''
      {F : MvPolynomial (Fin n) A | F.IsHomogeneous d ∧ w209013 F ∧
        ∃ g : GL (Fin n) Ω, subst g.val (map ι F) = G}) hd (w537118 K fg) (t.finite_toSet.image _)
      (by
        rintro _ ⟨F, ⟨h1, h2, -⟩, rfl⟩
        exact ⟨h1.map _, fun O h => good F h2 O (gen ht _ O.toSubring fun y hy => h ⟨y, hy, rfl⟩)⟩)
      (by
        rintro _ ⟨F, ⟨-, -, g, hg⟩, rfl⟩ _ ⟨F', ⟨-, -, g', hg'⟩, rfl⟩
        refine ⟨g * g'⁻¹, ?_⟩
        rw [map_map, map_map, hι, Units.val_mul, ← (w582664 n Ω (map ι F)).2.1, hg, ← hg', (w582664 n Ω (map ι F')).2.1,
          Units.mul_inv, (w582664 n Ω (map ι F')).1])
    refine ⟨_, w780697.preimage (map_injective (algebraMap A K) inj).injOn, fun F h1 h2 g hg => ?_⟩
    obtain ⟨F₀, m, γ, e⟩ := w991243 _ ⟨F, ⟨h1, h2, g, hg⟩, rfl⟩
    obtain ⟨F₁, ⟨w456038, w475049, -⟩, rfl⟩ := u1 m
    have hγ : ∀ i j (O : ValuationSubring K), (∀ a, algebraMap A K a ∈ O) → γ.val i j ∈ O ∧ (γ⁻¹).val i j ∈ O :=
      fun i j O h => sh n d K O _ γ hd (w456038.map _) (good F₁ w475049 O h) (by rw [← e]; exact good F h2 O h) i j
    obtain ⟨g₀, e1⟩ := lift inj γ (fun i j => v688444 _ fun O h => (hγ i j O h).1)
      fun i j => v688444 _ fun O h => (hγ i j O h).2
    refine ⟨F₁, m, g₀, map_injective (algebraMap A K) inj ?_⟩
    rw [((w582664 n A F₁).2.2.2.2.2.1 K (algebraMap A K)).1, e1]
    exact e
  choose u u1 w780697 using key
  refine ⟨(s.finite_toSet.biUnion fun G _ => u1 G).toFinset, fun F h1 h2 => ?_⟩
  obtain ⟨g, hg⟩ := cls F h1 h2
  obtain ⟨F₀, m, r⟩ := w780697 _ F h1 h2 g rfl
  exact ⟨F₀, (Set.Finite.mem_toFinset _).2 (Set.mem_biUnion (Finset.mem_coe.2 hg) m), r⟩

end w853855

theorem w370629 : w711768 → w449748 → w840555 → w564828 → w423808 → v690086.w730643 :=
  fun w582664 w855738 w537118 sh w731930 n d hd A _ _ _ _ _ =>
    w853855.v044035 w582664 w855738 w537118 sh w731930 n d hd A (FractionRing A) (AlgebraicClosure (FractionRing A))

end w341306
