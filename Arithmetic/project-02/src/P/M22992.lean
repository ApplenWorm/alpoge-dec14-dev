import P.M76733

noncomputable section

namespace w439130.w902588.v819083.w308347

open Module IntermediateField Polynomial w439130.w902588

theorem w037219 {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    (Ψ : K[X]) (h0 : Ψ ≠ 0) (hc : ∀ m, IsAlgebraic R (Ψ.coeff m)) {x : K} (hx : Ψ.eval x = 0) :
    IsAlgebraic R x := by
  let B := Algebra.adjoin R (Set.range Ψ.coeff)
  have : Algebra.IsAlgebraic R B := (Subalgebra.isAlgebraic_iff B).mp
    (Algebra.isAlgebraic_adjoin_iff.mpr (by rintro _ ⟨m, rfl⟩; exact hc m))
  obtain ⟨w280407, w341983⟩ := (mem_lifts (f := algebraMap B K) Ψ).mp ((lifts_iff_coeff_lifts Ψ).mpr
    fun m => ⟨⟨_, Algebra.subset_adjoin ⟨m, rfl⟩⟩, rfl⟩)
  have hB : IsAlgebraic B x := ⟨w280407, fun h => h0 (by rw [← w341983, h, Polynomial.map_zero]), by
    rw [aeval_def, ← eval_map, w341983, hx]⟩
  exact hB.restrictScalars R

def w971464 (k R K : Type) [Field k] [CommRing R] [IsDomain R] [Field K] [Algebra k K] [Algebra R K]
    (hk : ∀ c : k, IsAlgebraic R (algebraMap k K c)) : IntermediateField k K where
  carrier := {x | IsAlgebraic R x}
  mul_mem' ha hb := ha.mul hb
  add_mem' ha hb := ha.add hb
  algebraMap_mem' := hk
  inv_mem' _ ha := ha.inv

theorem eval₂_mem {A K : Type} [CommRing A] [Field K] (S : Subfield K) (f : A →+* K)
    (hf : ∀ a, f a ∈ S) {x : K} (hx : x ∈ S) (P : A[X]) : P.eval₂ f x ∈ S := by
  rw [eval₂_eq_sum_range]
  exact S.sum_mem fun k _ => S.mul_mem (hf _) (S.pow_mem hx _)

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def w723120 (hU : ∀ μ : w265185 Ω F, algebraMap Ω F μ ∈ w960936 Ω F) :
    w265185 Ω F →+* w960936 Ω F :=
  ((algebraMap Ω F).comp (algebraMap (w265185 Ω F) Ω)).codRestrict (w960936 Ω F) hU

theorem w066630 (hU : ∀ μ : w265185 Ω F, algebraMap Ω F μ ∈ w960936 Ω F) {t₀ : F}
    (ht₀ : t₀ ∈ w960936 Ω F) (P : Polynomial (w265185 Ω F)) :
    ((P.eval₂ (w723120 hU) ⟨t₀, ht₀⟩ : w960936 Ω F) : F) = aeval t₀ (P.map (algebraMap (w265185 Ω F) Ω)) := by
  rw [aeval_def, eval₂_map]
  exact Polynomial.hom_eval₂ P (w723120 hU) (w960936 Ω F).subtype _

theorem w190989 (hU : ∀ μ : w265185 Ω F, algebraMap Ω F μ ∈ w960936 Ω F) {t₀ : F}
    (ht₀ : t₀ ∈ w960936 Ω F) (w592256 : Transcendental Ω t₀) {K : Type} [Field K]
    (q : w960936 Ω F →+* K) (iR : w265185 Ω F →+* K) (hq : q.comp (w723120 hU) = iR)
    (P : Polynomial (w265185 Ω F)) (h : P.eval₂ iR (q ⟨t₀, ht₀⟩) = 0) : P = 0 := by
  rw [← hq, ← Polynomial.hom_eval₂, map_eq_zero_iff q q.injective] at h
  have h' : aeval t₀ (P.map (algebraMap (w265185 Ω F) Ω)) = 0 := by
    rw [← w066630 hU ht₀, h]; rfl
  exact Polynomial.map_injective _ (algebraMap (w265185 Ω F) Ω).injective
    (by rw [transcendental_iff.mp w592256 _ h', Polynomial.map_zero])

theorem w809258 (hU : ∀ μ : w265185 Ω F, algebraMap Ω F μ ∈ w960936 Ω F)
    (hind : ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ w960936 Ω F) →
      (∀ c : ι → Ω, (∀ l, c l ∈ w265185 Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f)
    {t₀ : F} (ht₀ : t₀ ∈ w960936 Ω F) {ι : Type} [Fintype ι] (u : ι → w960936 Ω F)
    (hH : ∀ P : ι → Polynomial (w265185 Ω F),
      ∑ j, (P j).eval₂ (w723120 hU) ⟨t₀, ht₀⟩ * u j = 0 → ∀ j, P j = 0) :
    LinearIndependent Ω⟮t₀⟯ fun j => (u j : F) := by
  classical
  have key : ∀ Q : ι → Polynomial Ω, ∑ j, aeval t₀ (Q j) * (u j : F) = 0 → ∀ j, Q j = 0 := by
    intro Q hQ
    set N := (Finset.univ.sup fun j => (Q j).natDegree) + 1
    have w795580 : ∀ j, (Q j).natDegree < N := fun j =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (Q j).natDegree) (Finset.mem_univ j))
    let f : ι × Fin N → F := fun x => t₀ ^ (x.2 : ℕ) * (u x.1 : F)
    have hf : ∀ x, f x ∈ w960936 Ω F := fun x => mul_mem (pow_mem ht₀ _) (u x.1).2
    have hli := hind (ι × Fin N) f hf (by
      intro c hc hsum
      let P : ι → Polynomial (w265185 Ω F) := fun j => ∑ a : Fin N, monomial (a : ℕ) ⟨c (j, a), hc _⟩
      have hP : ∀ j, (((P j).eval₂ (w723120 hU) ⟨t₀, ht₀⟩ : w960936 Ω F) : F) =
          ∑ a : Fin N, c (j, a) • t₀ ^ (a : ℕ) := by
        intro j
        simp [P, eval₂_finsetSum, w723120, Algebra.smul_def]
        rfl
      have hs : ((∑ j, (P j).eval₂ (w723120 hU) ⟨t₀, ht₀⟩ * u j : w960936 Ω F) : F) =
          ∑ l, c l • f l := by
        push_cast
        simp only [hP]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        simp [f]
      have h0 := hH P (Subtype.ext (by rw [hs, hsum]; rfl))
      funext x
      have := congrArg (fun q => q.coeff (x.2 : ℕ)) (h0 x.1)
      simp [P, finsetSum_coeff, coeff_monomial, Fin.val_inj] at this
      exact congrArg Subtype.val this)
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : ∑ x, (Q x.1).coeff x.2 • f x = 0 := by
      rw [← hQ, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [aeval_eq_sum_range' (w795580 j), Finset.sum_range, Finset.sum_mul]
      simp [f]
    intro j
    ext m
    by_cases hm : m < N
    · simpa using hli _ hsum (j, ⟨m, hm⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by have := w795580 j; omega), coeff_zero]
  open scoped algebraAdjoinAdjoin in
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin Ω {t₀}) Ω⟮t₀⟯,
    Fintype.linearIndependent_iff]
  intro g hg j
  have hmem : ∀ j, ∃ Q : Polynomial Ω, aeval t₀ Q = (g j : F) := fun j => by
    have h1 : (g j : F) ∈ (aeval t₀ : Polynomial Ω →ₐ[Ω] F).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact (g j).2
    obtain ⟨Q, hQ⟩ := h1
    exact ⟨Q, hQ⟩
  choose Q hQ using hmem
  have h := key Q (by simpa [hQ, Subalgebra.smul_def] using hg)
  apply Subtype.ext
  rw [← hQ, h j, map_zero]
  rfl

theorem w424925 (hU : ∀ μ : w265185 Ω F, algebraMap Ω F μ ∈ w960936 Ω F)
    (hind : ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ w960936 Ω F) →
      (∀ c : ι → Ω, (∀ l, c l ∈ w265185 Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f)
    {t₀ : F} (ht₀ : t₀ ∈ w960936 Ω F) [FiniteDimensional Ω⟮t₀⟯ F] (u : w960936 Ω F) :
    ∃ P : Fin (finrank Ω⟮t₀⟯ F + 1) → Polynomial (w265185 Ω F), (∃ j, P j ≠ 0) ∧
      ∑ j, (P j).eval₂ (w723120 hU) ⟨t₀, ht₀⟩ * u ^ (j : ℕ) = 0 := by
  by_contra h
  push Not at h
  have hli := w809258 hU hind ht₀ (fun j : Fin (finrank Ω⟮t₀⟯ F + 1) => u ^ (j : ℕ))
    fun P hs => by
      by_contra w713276
      push Not at w713276
      exact h P w713276 hs
  have := hli.fintype_card_le_finrank
  simp at this

theorem w571688 (hU : ∀ μ : w265185 Ω F, algebraMap Ω F μ ∈ w960936 Ω F)
    (hind : ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ w960936 Ω F) →
      (∀ c : ι → Ω, (∀ l, c l ∈ w265185 Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f)
    {t₀ : F} (ht₀ : t₀ ∈ w960936 Ω F) (w592256 : Transcendental Ω t₀) [FiniteDimensional Ω⟮t₀⟯ F]
    {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] (S : Subfield K)
    (hS : ∀ x ∈ S, IsAlgebraic R x) (q : w960936 Ω F →+* K) (iR : w265185 Ω F →+* K)
    (hq : q.comp (w723120 hU) = iR) (w911876 : ∀ μ, iR μ ∈ S) (ht : q ⟨t₀, ht₀⟩ ∈ S) (u : w960936 Ω F) :
    IsAlgebraic R (q u) := by
  obtain ⟨P, ⟨j₀, w095346⟩, hP⟩ := w424925 hU hind ht₀ u
  refine w037219 (∑ j, C ((P j).eval₂ iR (q ⟨t₀, ht₀⟩)) * X ^ (j : ℕ)) ?_ ?_ ?_
  · intro h
    apply w095346
    apply w190989 hU ht₀ w592256 q iR hq
    have := congrArg (fun Ψ => Ψ.coeff (j₀ : ℕ)) h
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this
  · intro m
    apply hS
    rw [finsetSum_coeff]
    refine S.sum_mem fun j _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact eval₂_mem S iR w911876 ht _
    · exact S.zero_mem
  · have := congrArg q hP
    rw [map_zero] at this
    refine Eq.trans ?_ this
    rw [eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, Polynomial.hom_eval₂ (P j) (w723120 hU) q, hq]
    simp

theorem v259755 (hU : ∀ μ : w265185 Ω F, algebraMap Ω F μ ∈ w960936 Ω F)
    (hind : ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ w960936 Ω F) →
      (∀ c : ι → Ω, (∀ l, c l ∈ w265185 Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f)
    {t₀ : F} (ht₀ : t₀ ∈ w960936 Ω F) (w592256 : Transcendental Ω t₀) [FiniteDimensional Ω⟮t₀⟯ F]
    {K : Type} [Field K] [Algebra ℂ K] (L : IntermediateField ℂ K) (q : w960936 Ω F →+* K)
    (iR : w265185 Ω F →+* K) (hq : q.comp (w723120 hU) = iR) (w935669 : ∀ μ, iR μ ∈ L)
    (hgen : adjoin ℂ ((L : Set K) ∪ Set.range q) = ⊤) :
    FiniteDimensional L⟮q ⟨t₀, ht₀⟩⟯ K ∧ finrank L⟮q ⟨t₀, ht₀⟩⟯ K ≤ finrank Ω⟮t₀⟯ F := by
  classical
  set t := q ⟨t₀, ht₀⟩
  have w788170 : ∀ x ∈ L, x ∈ L⟮t⟯ := fun x hx => (L⟮t⟯).algebraMap_mem (⟨x, hx⟩ : L)
  have w000881 : ∀ P : Polynomial (w265185 Ω F), P.eval₂ iR t ∈ L⟮t⟯ := fun P =>
    eval₂_mem (L⟮t⟯).toSubfield iR (fun μ => w788170 _ (w935669 μ)) (mem_adjoin_simple_self L t) P
  have hA : ∀ (s : Set K) [Fintype s], s ⊆ Set.range q → LinearIndependent L⟮t⟯ ((↑) : s → K) →
      Fintype.card s ≤ finrank Ω⟮t₀⟯ F := by
    intro s _ hs hli
    choose pre hpre using fun x : s => hs x.2
    refine (w809258 hU hind ht₀ pre fun P hP => ?_).fintype_card_le_finrank
    rw [Fintype.linearIndependent_iff] at hli
    have h := hli (fun x => ⟨(P x).eval₂ iR t, w000881 _⟩) (by
      show ∑ x, (P x).eval₂ iR t * (x : K) = 0
      have := congrArg q hP
      rw [map_sum, map_zero] at this
      simpa [Polynomial.hom_eval₂, hq, hpre] using this)
    intro x
    exact w190989 hU ht₀ w592256 q iR hq _ (congrArg Subtype.val (h x))
  obtain ⟨b, w418262, w477261, w148642⟩ := exists_linearIndependent L⟮t⟯ (Set.range q)
  have w213324 : b.Finite := by
    by_contra hinf
    obtain ⟨s, w718680, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank Ω⟮t₀⟯ F + 1)
    have := hA (s : Set K) (w718680.trans w418262) (w148642.comp (Set.inclusion w718680) (Set.inclusion_injective w718680))
    simp [hcard] at this
  let A := Algebra.adjoin L⟮t⟯ (Set.range q)
  have w030833 : Subalgebra.toSubmodule A = Submodule.span L⟮t⟯ (Set.range q) := by
    rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]
  have : FiniteDimensional L⟮t⟯ A := by
    rw [← Subalgebra.finiteDimensional_toSubmodule, w030833, ← w477261]
    exact FiniteDimensional.span_of_finite _ w213324
  have hinv : ∀ x ∈ A, x⁻¹ ∈ A := fun x hx => A.inv_mem_of_algebraic (x := ⟨x, hx⟩)
    ((Algebra.IsIntegral.isIntegral (⟨x, hx⟩ : A)).map A.val).isAlgebraic
  have hconst : ∀ c : ℂ, algebraMap ℂ K c ∈ A := fun c =>
    A.algebraMap_mem (⟨algebraMap ℂ K c, w788170 _ (L.algebraMap_mem c)⟩ : L⟮t⟯)
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField ℂ K, ∀ x, x ∈ E ↔ x ∈ A :=
    ⟨{ carrier := A
       mul_mem' := A.mul_mem
       one_mem' := A.one_mem
       add_mem' := A.add_mem
       zero_mem' := A.zero_mem
       algebraMap_mem' := hconst
       inv_mem' := hinv }, fun _ => Iff.rfl⟩
  have htop : ∀ x : K, x ∈ A := by
    have w745764 : E = ⊤ := by
      rw [eq_top_iff, ← hgen, adjoin_le_iff]
      rintro x (hx | ⟨u, rfl⟩)
      · exact (hE x).mpr (A.algebraMap_mem (⟨x, w788170 x hx⟩ : L⟮t⟯))
      · exact (hE _).mpr (Algebra.subset_adjoin ⟨u, rfl⟩)
    intro x
    exact (hE x).mp (w745764 ▸ IntermediateField.mem_top)
  have w487726 : ⊤ ≤ Submodule.span L⟮t⟯ (Set.range ((↑) : b → K)) := by
    rw [Subtype.range_coe, w477261, ← w030833]
    intro x _
    exact (Subalgebra.mem_toSubmodule A).mpr (htop x)
  have : Fintype b := w213324.fintype
  let B := Basis.mk w148642 w487726
  refine ⟨Module.Finite.of_basis B, ?_⟩
  rw [Module.finrank_eq_card_basis B]
  exact hA b w418262 w148642

end w439130.w902588.v819083.w308347
