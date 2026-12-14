module
public import P.M49856

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Polynomial

open Classical in
private theorem w530831 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (w362772 j₀ t).map f = w362772 j₀ (f t) := by
  unfold w362772
  split_ifs <;> ext <;> simp [map_ofNat]

open Classical in
private theorem w844610 {R S : Type} [Field R] [Field S] [Algebra R S]
    (j₀ : ℤ) : (w362772 j₀ (0 : R)).baseChange S = w362772 j₀ (0 : S) := by
  rw [baseChange, w530831, map_zero]

open Classical in
private theorem w419275 {K : Type} [Field K] [CharZero K] {j₀ : ℤ}
    (hj : j₀ = 0 ∨ j₀ = 1728) : (w362772 j₀ (0 : K)).Δ ≠ 0 := by
  rcases hj with rfl | rfl <;>
    simp [w362772, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]

open Classical in
private theorem w408175 {F : Type} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h
  rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 h with hy | hy
  · left
    subst h hy
    rfl
  · right
    subst h hy
    rfl

open Classical in
private theorem w363941 {p : ℕ} (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

open Classical in
private theorem w568180 (hB : w293809) (hR : w231652) {j₀ : ℤ}
    {p : ℕ} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime) (h5 : 5 ≤ p) :
    ((w362772 j₀ (0 : ℚ)).preΨ p).Separable := by
  have := Fact.mk hp
  set W := w362772 j₀ (0 : ℚ) with hW
  obtain ⟨e, ⟨hinj, -⟩, -⟩ := hB ℚ W p (w419275 hj) (by omega)
  set w702044 := AlgebraicClosure ℚ
  have : CharZero w702044 := (RingHom.charZero_iff (algebraMap ℚ w702044).injective).1 inferInstance
  set f := (W.baseChange w702044).preΨ p with hf
  have w375141 : f = (W.preΨ p).map (algebraMap ℚ w702044) := map_preΨ _ _ _
  have hp0 : ((p : ℤ) : w702044) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have w029106 : f ≠ 0 := preΨ_ne_zero _ hp0
  have w795580 : f.natDegree = (p ^ 2 - 1) / 2 := by
    rw [hf, natDegree_preΨ _ hp0]
    have : ¬ Even (p : ℤ) := by
      rw [Int.not_even_iff_odd]
      exact_mod_cast hodd
    simp [this]
  have hΔ : (W.baseChange w702044).Δ ≠ 0 := by
    rw [hW, w844610]
    exact w419275 hj
  have w432456 : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (e v).xRep 0 ∈ f.roots.toFinset := by
    intro v w573381
    have w713276 : e v ≠ 0 := fun h => w573381 (hinj (h.trans (map_zero e).symm))
    have w225853 : p • e v = 0 := by rw [← map_nsmul, w363941, map_zero]
    have := (hR w702044 (W.baseChange w702044) (e v) p hΔ hodd (by exact_mod_cast hp0) w713276).1 w225853
    rw [Multiset.mem_toFinset, mem_roots w029106]
    exact this
  set s := (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0
  have hs : s.card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp
  have w423081 : ∀ b ∈ s.image (fun v => (e v).xRep 0),
      (s.filter (fun a => (e a).xRep 0 = b)).card ≤ 2 := by
    intro b hb
    obtain ⟨v, w573381, rfl⟩ := Finset.mem_image.1 hb
    have w961853 : v ≠ 0 := (Finset.mem_erase.1 w573381).1
    have hsub : s.filter (fun a => (e a).xRep 0 = (e v).xRep 0) ⊆ {v, -v} := by
      intro u hu
      obtain ⟨hus, w960908⟩ := Finset.mem_filter.1 hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.1 hus).1
      have w713276 : ∀ z : Fin 2 → ZMod p, z ≠ 0 → e z ≠ 0 :=
        fun z hz h => hz (hinj (h.trans (map_zero e).symm))
      rcases w408175 (w713276 u hu0) (w713276 v w961853) w960908 with h | h
      · simp [hinj h]
      · rw [← map_neg] at h
        simp [hinj h]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have w725415 := Finset.card_le_mul_card_image s 2 w423081
  have w102701 : (s.image (fun v => (e v).xRep 0)).card ≤ f.roots.toFinset.card := by
    refine Finset.card_le_card fun b hb => ?_
    obtain ⟨v, w573381, rfl⟩ := Finset.mem_image.1 hb
    exact w432456 v (Finset.mem_erase.1 w573381).1
  have h1 := Multiset.toFinset_card_le f.roots
  have h2 := card_roots' f
  have heq : f.roots.toFinset.card = f.roots.card := by omega
  have w622330 := Multiset.toFinset_card_eq_card_iff_nodup.1 heq
  have hsep := (nodup_roots_iff_of_splits w029106 (IsAlgClosed.splits f)).1 w622330
  rw [w375141] at hsep
  exact (separable_map (algebraMap ℚ w702044)).1 hsep

open Classical in
private theorem w633681 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (n : ℤ) :
    (w362772 j₀ (0 : K)).preΨ n =
      ((w362772 j₀ (0 : ℚ)).preΨ n).map (algebraMap ℚ K) := by
  rw [← map_preΨ, ← baseChange, w844610]

open Classical in
private theorem v341076 (hB : w293809) (hR : w231652)
    {K : Type} [Field K] [CharZero K] {j₀ : ℤ} {p : ℕ}
    {P : (w362772 j₀ (0 : K)).toAffine.Point} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime)
    (h5 : 5 ≤ p) (hP : addOrderOf P = p) :
    ((w362772 j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0) ≠ 0 := by
  have w713276 : P ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  have w225853 : p • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hx := (hR K _ P p (w419275 hj) hodd (by exact_mod_cast hp.ne_zero)
    w713276).1 w225853
  have hsep : ((w362772 j₀ (0 : K)).preΨ p).Separable := by
    rw [w633681]
    exact (w568180 hB hR hj hp h5).map
  exact hsep.eval₂_derivative_ne_zero (RingHom.id K) hx

open Classical in
private noncomputable def w445631 {E : Type} [Field E] {W : WeierstrassCurve E} :
    W.toAffine.Point → Finset E
  | .zero => ∅
  | .some x y _ => {x, y}

open Classical in
private theorem w303945 {K : Type} [Field K] (W : WeierstrassCurve K)
    (M : IntermediateField K (AlgebraicClosure K))
    (T : (W.baseChange (AlgebraicClosure K)).toAffine.Point)
    (hT : ∀ z ∈ w445631 T, z ∈ M) :
    ∃ Q : (W.baseChange M).toAffine.Point, Affine.Point.map (W' := W) M.val Q = T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · have hx : x ∈ M := hT x (by simp [w445631])
    have hy : y ∈ M := hT y (by simp [w445631])
    exact ⟨.some ⟨x, hx⟩ ⟨y, hy⟩
      ((Affine.baseChange_nonsingular (W := W) (f := M.val) M.val.injective ⟨x, hx⟩
        ⟨y, hy⟩).1 h),
      rfl⟩

open Classical in
private theorem w753154 {x : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx hn).ne
  · exact hx
  · exact absurd h (one_lt_pow₀ hx hn).ne'

open Classical in
private theorem w736395 (hB : w293809) (hS : w574547)
    {K : Type} [Field K] [NumberField K] {j₀ : ℤ} {p : ℕ}
    {P : (w362772 j₀ (0 : K)).toAffine.Point} (hj : j₀ = 0 ∨ j₀ = 1728) (hp : p.Prime)
    (h5 : 5 ≤ p) (hP : addOrderOf P = p) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.valuation K (6 * p : K) = 1) :
    w.valuation K (((w362772 j₀ (0 : K)).preΨ p).derivative.eval (P.xRep 0)) = 1 := by
  have w713276 : P ≠ 0 := by
    rintro rfl
    exact hp.one_lt.ne (addOrderOf_zero (G := (w362772 j₀ (0 : K)).toAffine.Point) ▸ hP)
  have w225853 : p • P = 0 := by
    rw [← hP]
    exact addOrderOf_nsmul_eq_zero P
  have := Fact.mk hp
  obtain ⟨e, ⟨hinj, -⟩, -⟩ :=
    hB K (w362772 j₀ (0 : K)) p (w419275 hj) (by omega)
  set w702044 := AlgebraicClosure K
  set S : Finset w702044 := Finset.univ.biUnion fun v => w445631 (e v)
  set M := IntermediateField.adjoin K (S : Set w702044)
  have : FiniteDimensional K M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField M := NumberField.of_module_finite K M
  have hlift : ∀ v, ∃ Q : ((w362772 j₀ (0 : K)).baseChange M).toAffine.Point,
      Affine.Point.map (W' := w362772 j₀ (0 : K)) M.val Q = e v := fun v =>
    w303945 _ M (e v) fun z hz =>
      IntermediateField.subset_adjoin K _ (Finset.mem_biUnion.2 ⟨v, Finset.mem_univ _, hz⟩)
  choose lift hlift using hlift
  have w536266 := Affine.Point.map_injective (W' := w362772 j₀ (0 : K)) M.val
  have w995113 : Function.Injective lift := fun a b h => hinj (by rw [← hlift a, ← hlift b, h])
  set s := (Finset.univ : Finset (Fin 2 → ZMod p)).image lift
  have hs : s.card = p ^ 2 := by
    rw [Finset.card_image_of_injective _ w995113, Finset.card_univ]
    simp
  have w757773 : ∀ Q ∈ s, p • Q = 0 := by
    intro Q hQ
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hQ
    apply w536266
    rw [map_nsmul, hlift, ← map_nsmul, w363941, map_zero, map_zero]
  obtain ⟨Q, w703124, hQ⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) w.asIdeal
  let w' : HeightOneSpectrum (𝓞 M) :=
    ⟨Q, w703124.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have : w'.asIdeal.LiesOver w.asIdeal := hQ
  have w107972 : ∀ x : K, w.valuation K x ^ w.asIdeal.ramificationIdx' w'.asIdeal =
      w'.valuation M (algebraMap K M x) := HeightOneSpectrum.valuation_liesOver M w w'
  have he : w.asIdeal.ramificationIdx' w'.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot
  have hw' : w'.valuation M (6 * p : M) = 1 := by
    have w911673 := w107972 (6 * p)
    rw [hw, one_pow] at w911673
    simpa [map_ofNat] using w911673.symm
  set P' := Affine.Point.map (W' := w362772 j₀ (0 : K)) (Algebra.ofId K M)
    (show ((w362772 j₀ (0 : K)).baseChange K).toAffine.Point from P)
  have w681435 :=
    Affine.Point.map_injective (W' := w362772 j₀ (0 : K)) (F := K) (Algebra.ofId K M)
  have w928189 : P' ≠ 0 := fun h => w713276 (w681435 (h.trans (map_zero _).symm))
  have w166702 : p • P' = 0 := by
    rw [← map_nsmul]
    exact (congrArg _ w225853).trans (map_zero _)
  have hψ : ((w362772 j₀ (0 : K)).baseChange M).preΨ p =
      ((w362772 j₀ (0 : K)).preΨ p).map (algebraMap K M) := map_preΨ _ _ _
  have hsep := hS M w' j₀ p
  rw [← w844610 (R := K)] at hsep
  obtain ⟨-, h2, -⟩ := hsep (s := s) hj hp h5 hw' hs (by convert w757773) P' P'
    (by convert w166702) (by convert w166702) w928189
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl w713276
  have hx : P'.xRep 0 = algebraMap K M x := rfl
  rw [hx, hψ, derivative_map, eval_map, eval₂_at_apply, ← w107972] at h2
  exact w753154 he h2

open Classical in
private theorem w332063 (hB : w293809) (hR : w231652)
    (hS : w574547) : w215109 := by
  intro K _ _ j₀ p P hj hp h5 hP
  exact ⟨v341076 hB hR hj hp h5 hP,
    fun _ w hw _ => w736395 hB hS hj hp h5 hP w hw⟩

open Classical in
theorem w008844 : w212420 :=
  fun hB hR hS => w332063 hB hR hS

end w387988
