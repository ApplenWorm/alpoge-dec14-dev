import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w895486
open CategoryTheory AlgebraicGeometry

theorem w334733 (w776725 : w189488) {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    {p : Spec (.of L) ⟶ X} {f : X.functionField} {z z' : L} (h : v230335 p f z) (h' : v230335 p f z') :
    z = z' := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := w776725 X L p
  obtain ⟨a, rfl⟩ := (hψ f z).1 h
  obtain ⟨b, rfl⟩ := (hψ f z').1 h'
  rfl

theorem v210651 (hG : w037467) {E : Type} [Field E] [NumberField E] (C : w285463 E) :
    Algebra.Transcendental E C.field := by
  obtain ⟨⟨x, hx, -⟩, -⟩ := (hG.words' E C).1
  exact Algebra.transcendental_def.mpr ⟨x, hx⟩

theorem v230023 {Φ : w919280} (P : Φ.w558414) : Algebra.FiniteType P.A P.B :=
  HasRingHomProperty.appLE @LocallyOfFiniteType Φ.π inferInstance ⟨P.V, P.w250295⟩
    ⟨P.U, P.affine⟩ P.le

theorem v746314 {K : Type} [Field K] (x y d ε κ : K) (m : ℕ) (hd : d ≠ 0) (hε : ε ≠ 0)
    (hκ : κ ≠ 0) :
    x * κ ^ m * (y / (d * ε * κ)) ^ m = x * ε⁻¹ ^ m * (y / d) ^ m := by
  rw [div_pow, div_pow, mul_pow, mul_pow, inv_pow]
  field_simp

end w895486

theorem w008076 : w097652 := by
  intro hG hCD w644785 hL w403742 w706495 w862524 w736285 w790653 w653367 Φ P n m N w630093
  classical
  have w795580 : ∀ l, ∃ w685173, w580764 P.A (P.u l) (P.δ (P.u l)) w685173 :=
    fun l => hCD P.A P.B P.δ P.w829620 (P.u l)
  choose w982008 w070265 using w795580
  have w315002 : ∀ a : P.g, w833705 P.B (a : P.A) := fun a => w653367 Φ P.tow558414 a w630093 fun τ hτ =>
    (P.smooth τ (Φ.T.basicOpen_le _ hτ)).2 ⟨a, a.2, hτ⟩
  have w774704 := fun (l : Fin P.n) (a : P.g) => w644785 P.A P.B a a (P.u l) (P.δ (P.u l)) (w982008 l) n
    (w895486.v230023 P.tow558414) (w070265 l) (w315002 a)
  choose ch hch using w774704
  obtain ⟨M', hM'⟩ := hL P.n m N
  have : Fintype P.g := P.finite.fintype
  refine ⟨P.n * Fintype.card P.g + ∑ l, w982008 l, ∑ l, ∑ a : P.g, ch l a, M', ?_⟩
  intro E _ _ φ τ κ z G w365541 w829438
  by_cases hU : v586620 φ.q ∈ P.U
  swap
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro β η η' _ hb _
    exact absurd hb.1 hU
  obtain ⟨t, ρ, hres⟩ := (w736285 Φ E φ P.tow558414).1 hU
  obtain ⟨hgen, -⟩ := (w736285 Φ E φ P.tow558414).2 t ρ hres
  obtain ⟨⟨ψ, hψ, w421116⟩, -⟩ := w403742 Φ.X φ.C.field φ.q
  have hc : Φ.c (v586620 φ.q) ≠ 0 := (w862524 Φ _).1
  have w219420 : w784698 (v586620 φ.q) (P.e / Φ.c (v586620 φ.q)) := P.unit _ hU
  set ε := ψ ⟨P.e / Φ.c (v586620 φ.q), w219420.2.1⟩ with w262948
  have hε : ε ≠ 0 := (w421116 _).2 w219420
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact w365541.1 (zero_smul _ _)
  have w573381 : ∀ b, ∃ h, ψ ⟨P.ι b, h⟩ = ρ b := fun b => (hψ _ _).1 (hres.2.2 b)
  have hD : ∀ l, KaehlerDifferential.D E φ.C.field (ρ (P.u l)) =
      (ρ (P.δ (P.u l)) * ε * κ) • KaehlerDifferential.D E φ.C.field τ := by
    intro l
    obtain ⟨h1, e1⟩ := w573381 (P.δ (P.u l))
    have w784412 : Φ.v494048 (Φ.c (v586620 φ.q)) (P.ι (P.u l))
        (P.ι (P.δ (P.u l)) * (P.e / Φ.c (v586620 φ.q))) := by
      unfold w919280.v494048
      rw [P.slope (P.u l)]
      congr 1
      field_simp
    have w107972 : v230335 φ.q (P.ι (P.δ (P.u l)) * (P.e / Φ.c (v586620 φ.q))) (ρ (P.δ (P.u l)) * ε) :=
      (hψ _ _).2 ⟨mul_mem h1 w219420.2.1, by
        rw [show (⟨_, mul_mem h1 w219420.2.1⟩ : w461946 (v586620 φ.q)) =
          ⟨_, h1⟩ * ⟨_, w219420.2.1⟩ from rfl, map_mul, e1]⟩
    rw [w365541.2 _ _ _ _ w784412 (hres.2.2 _) w107972, smul_smul]
  have w592256 := w895486.v210651 hG φ.C
  let cell : Fin P.n × P.g → φ.C.field × φ.C.field × E := fun p =>
    (ρ (P.u p.1), ρ (P.δ (P.u p.1)) * ε * κ, t p.2)
  let S := (Finset.univ : Finset (Fin P.n × P.g)).filter
    (fun p => ρ (P.δ (P.u p.1)) ≠ 0 ∧ t p.2 ≠ 0)
  refine ⟨S.image cell, ?_, ?_, ?_⟩
  · refine (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_add_right _ _
  · intro w hw
    obtain ⟨⟨l, a⟩, hp, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨-, hd, w630299⟩ := Finset.mem_filter.1 hp
    refine ⟨hD l, mul_ne_zero (mul_ne_zero hd hε) hκ, ?_, w630299, ?_⟩
    · refine ((w070265 l E φ.C.field t ρ hgen hd).2).trans ?_
      refine (Finset.single_le_sum (f := w982008) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans ?_
      exact Nat.le_add_left _ _
    · refine (hch l a E φ.C.field t ρ z G w592256 hgen hd w630299 w829438).trans ?_
      have h0 : (0 : ℝ) ≤ w338772 G + Module.finrank ℚ E := by
        unfold w338772
        have := Finset.sum_nonneg (s := G.support) fun m _ => Height.zero_le_logHeight₁ (G.coeff m)
        positivity
      refine mul_le_mul_of_nonneg_right ?_ h0
      have : ch l a ≤ ∑ l, ∑ a : P.g, ch l a :=
        (Finset.single_le_sum (f := fun a => ch l a) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)).trans
          (Finset.single_le_sum (f := fun l => ∑ a : P.g, ch l a) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ l))
      exact_mod_cast this
  · intro β η η' hβ hb w018422
    obtain ⟨w, w869157, hw⟩ := hb.2 _ (Set.mem_insert _ _)
    have w700477 : ∀ b, P.ι b ∈ P.w918602 → ρ b ∈ β N := by
      intro b hb'
      obtain ⟨y, hy, hvy⟩ := hb.2 _ (Set.mem_insert_of_mem _ hb')
      rwa [w895486.w334733 w403742 (hres.2.2 b) hvy]
    have hwe : w = η' * ε⁻¹ ^ m := by
      obtain ⟨h1, e1⟩ := (hψ _ _).1 w018422
      obtain ⟨h2, e2⟩ := (hψ _ _).1 hw
      have he : P.e ≠ 0 := by
        intro h0
        exact w219420.1 (by rw [h0, zero_div])
      have hinv : ψ ⟨(P.e / Φ.c (v586620 φ.q))⁻¹, w219420.2.2⟩ = ε⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [w262948, ← map_mul, ← map_one ψ]
        congr 1
        exact Subtype.ext (mul_inv_cancel₀ w219420.1)
      have hsplit : (⟨η / P.e ^ m, h2⟩ : w461946 (v586620 φ.q)) =
          ⟨η / Φ.c (v586620 φ.q) ^ m, h1⟩ * ⟨(P.e / Φ.c (v586620 φ.q))⁻¹, w219420.2.2⟩ ^ m := by
        apply Subtype.ext
        change η / P.e ^ m = η / Φ.c (v586620 φ.q) ^ m * ((P.e / Φ.c (v586620 φ.q))⁻¹) ^ m
        rw [inv_div, div_pow]
        field_simp
      rw [← e2, hsplit, map_mul, map_pow, e1, hinv]
    obtain ⟨w619818, -⟩ := hres.2.1 0
    obtain ⟨a, ha, hab⟩ := (P.smooth _ w619818).1 (w790653 Φ E φ).2
    obtain ⟨χ, hχ⟩ := ((w706495 Φ.T P.V E).1 φ.t).1 w619818
    have w630299 : t a ≠ 0 := by
      rw [← ((hχ a).1 (t a)).1 (hres.2.1 a)]
      exact (hχ a).2.2 hab
    have w538380 : ∀ x : P.A, ρ (algebraMap P.A P.B x) = algebraMap E φ.C.field (t x) :=
      fun x => RingHom.congr_fun hgen.1 x
    set e : Fin P.n → φ.C.field := fun l => ρ (P.δ (P.u l)) with w768611
    have hsa : algebraMap E φ.C.field (t a) = ∑ l, ρ (P.h a l) * e l := by
      rw [← w538380, P.eq' a ha, map_sum]
      simp only [map_mul, w768611]
    have w905690 : ∀ l, ρ (P.u l) = ∑ l', ρ (P.γ l l') * e l' := by
      intro l
      conv_lhs => rw [P.eq l]
      rw [map_sum]
      simp only [map_mul, w768611]
    have w713276 : e ≠ 0 := by
      intro h0
      apply w630299
      apply (algebraMap E φ.C.field).injective
      rw [hsa, map_zero]
      simp [h0]
    obtain ⟨l, w298783, hl⟩ := (hM' φ.C.field β e hβ).2 w713276
    refine ⟨cell (l, ⟨a, ha⟩), Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ _, w298783, w630299⟩), ?_, ?_, ?_⟩
    · exact hβ.mono N M' (w700477 _ ⟨_, Or.inl (Or.inl ⟨l, rfl⟩), rfl⟩)
    · have key := hl (fun l' => ρ (P.γ l l')) w
        (fun l' => w700477 _ ⟨_, Or.inl (Or.inr ⟨(l, l'), rfl⟩), rfl⟩) w869157
      rw [← w905690, hwe] at key
      convert key using 1
      exact w895486.v746314 _ _ _ _ _ _ w298783 hε hκ
    · have key := hl (fun l' => ρ (P.h a l')) w
        (fun l' => w700477 _ ⟨_, Or.inr ⟨a, ha, l', trivial, rfl⟩, rfl⟩) w869157
      rw [← hsa, hwe] at key
      convert key using 1
      exact w895486.v746314 _ _ _ _ _ _ w298783 hε hκ

end w439130.w285463.v861911
