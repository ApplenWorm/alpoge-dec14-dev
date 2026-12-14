module
public import P.M01726
public import P.M49039
public import P.M03213
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 Fintype
open scoped Nat

variable {g M : ℕ}
private theorem w827759 {τ τ' K : Type} [CommRing K] {e : τ' → τ} (he : Function.Injective e) {y : τ → K}
    {x : K} {a b : ℕ} (hab : a ≤ b) (h : w854558 a (fun i => y (e i)) x) : w854558 b y x := by
  classical
  obtain ⟨H, w152520, w954584, w878389⟩ := h
  have hinj : Function.Injective (Option.map e) := Option.map_injective he
  refine ⟨rename (Option.map e) H, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact fun h0 => w152520 (rename_injective _ hinj (h0.trans (map_zero _).symm))
  · exact (totalDegree_rename_le _ H).trans (w954584.1.trans hab)
  · rw [support_rename_of_injective hinj,
      Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hinj h]
    simp only [coeff_rename_mapDomain _ hinj]
    exact w954584.2.trans (Nat.pow_le_pow_right two_pos hab)
  · rw [aeval_rename]
    have hy : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x fun i => y (e i) := by
      funext o
      cases o <;> rfl
    rw [hy]
    exact w878389

private theorem w956542 {τ : Type} (y : τ → w660187 g) (hM : 0 < M) {b : ℕ} (hb : 8 * M ^ 2 ≤ b) :
    w854558 b y (w918602 g M (.inl none)) := by
  classical
  set k := 8 * M ^ 2 with hk
  have w532320 : k ≠ 0 := by positivity
  have w432456 : w794249 M ^ k = 1 := by
    have h := (Complex.isPrimitiveRoot_exp k w532320).pow_eq_one
    rw [w794249]
    push_cast [hk] at h ⊢
    exact h
  have w713276 : (Finsupp.single (none : Option τ) k) ≠ 0 := Finsupp.single_ne_zero.2 w532320
  have hsupp : (X none ^ k - 1 : MvPolynomial (Option τ) ℤ).support = {Finsupp.single none k, 0} := by
    ext m
    simp only [mem_support_iff, coeff_sub, coeff_X_pow, coeff_one, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : Finsupp.single none k = m
    · subst h1
      simp [w713276, w713276.symm]
    · by_cases h2 : (0 : Option τ →₀ ℕ) = m
      · subst h2
        simp [h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  refine ⟨X none ^ k - 1, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.support) h0
    simp only [hsupp, support_zero] at this
    exact Finset.insert_ne_empty _ _ this
  · refine (totalDegree_sub _ _).trans ?_
    simp only [totalDegree_X_pow, totalDegree_one]
    omega
  · rw [hsupp, Finset.sum_pair w713276]
    calc _ = 2 := by simp [coeff_X_pow, coeff_one, w713276, w713276.symm]
      _ ≤ 2 ^ b := Nat.le_self_pow (by omega) 2
  · simp only [map_sub, map_pow, aeval_X, map_one, Option.elim, w918602, Sum.elim_inl]
    rw [AlgHom.commutes, ← map_pow, w432456, map_one, sub_self]

theorem w426699 (h : w688208 g M) :
    (∃ f : Frame g M, w725268 M f ≠ 0) ∧ ∃ E : Fin g → w935068 g M, w829896 M E ≠ 0 := by
  obtain ⟨t, ht⟩ := w208607 (g := g)
  obtain ⟨x₀, w705225, w662807⟩ := w959643 (g := g) ht 1
  obtain ⟨σ, hσ, hστ⟩ := h.2 _ ht
  let ev : w666587 g M →+* ℂ :=
    (w439130.w056416.w999892.v080867 x₀).toRingHom.comp (w666587 g M).val.toRingHom
  have w446167 : ev (w890875 M σ) ≠ 0 := by
    change w439130.w056416.w999892.v080867 x₀ (w890875 M σ).1 ≠ 0
    rw [w890875, SubmonoidClass.coe_finsetProd, map_prod]
    rw [w941579] at hστ
    convert hστ using 1
    refine Finset.prod_congr rfl fun s _ => ?_
    change (w252331 M (σ s)).1 x₀ = _
    rw [w025360, w662807, w705225, one_mul]
  have key : ∀ {ι : Type} (v : ι → w666587 g M),
      w890875 M σ ∈ (Ideal.span (Set.range v)).radical → ∃ i, (v i : w034115 g) ≠ 0 := by
    intro ι v hx
    by_contra w573381
    push Not at w573381
    have hle : Ideal.span (Set.range v) ≤ RingHom.ker ev :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp [ev, w573381 i])
    exact w446167 ((RingHom.ker_isPrime ev).radical_le_iff.2 hle hx)
  exact ⟨key _ (h.1 σ hσ).1, key _ (h.1 σ hσ).2⟩

theorem w403386 : w288960 := by
  intro G G' hL g M s w926297 hs hR
  obtain ⟨hg2, hM, -, -, -, -, -, hTR, -⟩ := w926297
  have hG : w767388 G := hL.1
  obtain ⟨⟨f, hf⟩, ⟨E, hE⟩⟩ := w426699 hTR
  obtain ⟨c, hy⟩ := w755943 hM hf hE
  have hMs : M ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have hgs : g ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have h2s : 2 ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have h1 : 1 ≤ G^[1] s := hG.up (i := 0) (by simp only [Function.iterate_zero, id]; omega) (by norm_num)
  have hMg : M ^ g ≤ G^[1] s := hG.v049081 hMs hgs
  have hgg : g * g ≤ G^[1] s := hG.v904578 hgs hgs
  have w436837 : Fintype.card (w935068 g M) ≤ G^[2] s := by
    have : Fintype.card (w935068 g M) = M ^ g * M ^ g := by simp [w935068]
    rw [this]
    exact hG.v904578 hMg hMg
  have w691372 : Fintype.card (w574215 g) ≤ g * g :=
    (Fintype.card_subtype_le _).trans (by simp)
  have hBI : Fintype.card (w594081 g) ≤ G^[2] s := by
    rw [Fintype.card_option]
    exact hG.v707039 (w691372.trans hgg) h1
  have w617340 : Fintype.card (Frame g M) ≤ G^[3] s := by
    rw [Fintype.card_fun]
    exact hG.v049081 w436837 hBI
  have w793207 : Fintype.card (Fin g → w935068 g M) ≤ G^[3] s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.v049081 w436837 (hG.up hgs (by norm_num))
  have w274481 : Fintype.card (w935068 g M) ≤ G^[3] s := hG.up w436837 (by norm_num)
  have hτ : Fintype.card (w594081 g ⊕ Fin (g + 1)) ≤ G^[3] s := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact hG.v707039 hBI (hG.v707039 (hG.up hgs (by norm_num)) (hG.up h1 (by norm_num)))
  have hι : Fintype.card (Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M)) ⊕
      w935068 g M) ≤ G^[7] s := by
    simp only [Fintype.card_sum, Fintype.card_option]
    have h4 := hG.v707039 w617340 w793207
    have h5 := hG.v707039 (hG.up w274481 (by norm_num)) h4
    have w911673 := hG.v707039 h5 (hG.up h1 (by norm_num))
    exact hG.v707039 w911673 (hG.up w274481 (by norm_num))
  have w432456 : 8 * M ^ 2 ≤ G^[3] s :=
    hG.v904578 ((by norm_num : 8 ≤ 1000).trans (hG.w397981 s)) (hG.up (hG.v049081 hMs h2s) (by norm_num))
  have hsG : s ≤ G' s := hL.le (i := 0) (by simp) (by norm_num)
  refine ⟨w594081 g ⊕ Fin (g + 1), inferInstance, _, hy, hL.le hτ (by norm_num), hL.le hι (by norm_num), ?_⟩
  rintro ((_ | o) | a)
  · exact w956542 _ hM (hL.le w432456 (by norm_num))
  · exact w827759 Sum.inl_injective hsG (w679110 hR f o)
  · exact w827759 Function.injective_id hsG (w199340 hR f c a)

end w439130.w611278.w808686
