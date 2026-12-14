import P.M55303

noncomputable section

namespace w439130.w285463.v296206
open v861911

namespace w712604
open CategoryTheory AlgebraicGeometry

theorem w334733 (w776725 : w189488) {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    {p : Spec (.of L) ⟶ X} {f : X.functionField} {z z' : L} (h : v230335 p f z) (h' : v230335 p f z') :
    z = z' := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := w776725 X L p
  obtain ⟨a, rfl⟩ := (hψ f z).1 h
  obtain ⟨b, rfl⟩ := (hψ f z').1 h'
  rfl

theorem v746314 {K : Type} [Field K] (x y d ε κ : K) (m : ℕ) (hd : d ≠ 0) (hε : ε ≠ 0)
    (hκ : κ ≠ 0) :
    x * κ ^ m * (y / (d * ε * κ)) ^ m = x * ε⁻¹ ^ m * (y / d) ^ m := by
  rw [div_pow, div_pow, mul_pow, mul_pow, inv_pow]
  field_simp

end w712604

theorem w364072 : w788758 := by
  intro hK Φ P U m w600352 N
  have hCD := hK.w637811
  have hL := hK.w316491
  have w403742 := hK.w253152
  have w706495 := hK.w660601
  have w862524 := hK.w859975
  have w736285 := hK.w464805
  have w790653 := hK.w766094
  classical
  have w795580 : ∀ l, ∃ w685173, w580764 P.A (P.u l) (P.δ (P.u l)) w685173 :=
    fun l => hCD P.A P.B P.δ P.w829620 (P.u l)
  choose w982008 w070265 using w795580
  obtain ⟨M', hM'⟩ := hL P.n m N
  have : Fintype P.g := P.finite.fintype
  refine ⟨P.n * Fintype.card P.g + ∑ l, w982008 l, M', ?_⟩
  intro E _ _ φ τ κ H _ w365541 hH
  by_cases hU : v586620 φ.q ∈ P.U
  swap
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro β η η' _ hb _
    exact absurd (w600352 hb.1) hU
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
    · exact hH a.1 a.2 _ (hres.2.1 a.1)
  · intro β η η' hβ hb w018422
    obtain ⟨w, w869157, hw⟩ := hb.2 _ (Set.mem_insert _ _)
    have w700477 : ∀ b, P.ι b ∈ P.w918602 → ρ b ∈ β N := by
      intro b hb'
      obtain ⟨y, hy, hvy⟩ := hb.2 _ (Set.mem_insert_of_mem _ hb')
      rwa [w712604.w334733 w403742 (hres.2.2 b) hvy]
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
      ⟨Finset.mem_univ _, w298783, w630299⟩), Or.inl ⟨?_, ?_, ?_⟩⟩
    · exact hβ.mono N M' (w700477 _ ⟨_, Or.inl (Or.inl ⟨l, rfl⟩), rfl⟩)
    · have key := hl (fun l' => ρ (P.γ l l')) w
        (fun l' => w700477 _ ⟨_, Or.inl (Or.inr ⟨(l, l'), rfl⟩), rfl⟩) w869157
      rw [← w905690, hwe] at key
      convert key using 1
      exact w712604.v746314 _ _ _ _ _ _ w298783 hε hκ
    · have key := hl (fun l' => ρ (P.h a l')) w
        (fun l' => w700477 _ ⟨_, Or.inr ⟨a, ha, l', trivial, rfl⟩, rfl⟩) w869157
      rw [← hsa, hwe] at key
      convert key using 1
      exact w712604.v746314 _ _ _ _ _ _ w298783 hε hκ

end w439130.w285463.v296206
