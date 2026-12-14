import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

theorem w941076 : w971373 := by
  intro b w361782 w789970 hkf hfr w592256 F K _ _ _ _ g w O j hO hg ht 𝒜 P₀ T h𝒜 hP₀ hT hoff w225198 w123776
  have : PerfectField F := PerfectField.ofCharZero
  obtain ⟨⟨w257657, hfin⟩, -⟩ := b.w132133 F K w O 𝒜 g hO
  have w990265 : w199692 F K := (((b.w290286 F K).1 g).1 hg).1
  let M : v827334 := { O := O, F := F, K := K, function := w990265, w961102 := 𝒜, atlas := h𝒜 }
  obtain ⟨Γ⟩ := b.w771915 M
  let _ := Γ.field
  let _ : Algebra M.v760515 Γ.L := Γ.algebra
  obtain ⟨w977443, φ₀, w627932, w842001⟩ := b.w874710 M Γ g hg
  obtain ⟨-, w313712, -, hconst, -⟩ := b.w805307 M Γ
  have w102701 : Γ.ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap M.v760515 Γ.L).range := by
    ext y
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hmem : algebraMap M.F M.K a ∈ Γ.V := ha ▸ f.2
      obtain ⟨c, rfl⟩ := (hconst a).1 hmem
      have hf : f = ⟨_, Γ.base c⟩ :=
        Subtype.ext (by rw [← ha]; exact (IsScalarTower.algebraMap_apply M.O M.F M.K c).symm)
      exact ⟨IsLocalRing.residue M.O c, by rw [hf, Γ.const]⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
      exact ⟨⟨_, Γ.base c⟩,
        ⟨algebraMap M.O M.F c, (IsScalarTower.algebraMap_apply M.O M.F M.K c).symm⟩, Γ.const c⟩
  have w532320 : w628572 g w.1 φ₀ := by
    refine ⟨M.v760515, Γ.L, inferInstance, inferInstance, inferInstance, Γ.ρ, fun a => ?_, Γ.w069986, w102701,
      w977443, fun h => w627932 ?_, w842001⟩
    · refine (hconst a).trans ⟨fun ⟨c, hc⟩ => hc ▸ (hO _).1 c.2, fun h => ⟨⟨a, (hO a).2 h⟩, rfl⟩⟩
    · obtain ⟨r, hr⟩ := h
      exact hr ▸ isAlgebraic_algebraMap r
  obtain ⟨μ, Φ, -, -, hn⟩ := w789970 F K g w O j hO hg ht Γ.V φ₀ w532320
  obtain ⟨φ, -, -, -, hφ⟩ := hn (2 * g + 1) (by omega)
  have hfoc : v264124 g w.1 j φ := hφ (by omega)
  obtain ⟨hB, hadj, -, -⟩ := hfr F K g w O j hO hg ht Γ.V φ hfoc
  have w142294 : Transcendental F φ.1 := by
    have hneg := hfoc.2.2
    exact (w361782 F K g j hg ht φ.1 (-(j φ.1).order).toNat hfoc.2.1 (by omega) (by omega)).1
  obtain ⟨w327776, w423081⟩ := hkf F K g w O j hO hg ht Γ.V φ M.v760515 Γ.L Γ.ρ hfoc.1 Γ.w069986 w102701
  have w672107 : ∀ f, Field.w096939 j f ↔ ∀ P ≠ P₀, Over F P → f ∈ P := by
    intro f
    constructor
    · intro hf P w713276 hP
      refine hf P hP ?_
      by_contra hno
      push Not at hno
      exact w713276 (ValuationSubring.ext _ _ fun y => ⟨fun hy => (hP₀ y).1 (hno y hy),
        fun hy => (b.w160900 F K g j hg ht).2 P hP hno y ((hP₀ y).2 hy)⟩)
    · rintro hf P hP ⟨y, hy, hyo⟩
      refine hf P ?_ hP
      rintro rfl
      exact absurd ((hP₀ y).2 hy) (not_le.2 hyo)
  have w052391 : Over F P₀ := fun c => (hP₀ _).1 (by
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C])
  have w723401 : P₀ ≠ ⊤ := by
    obtain ⟨t, w654578⟩ := ht
    intro h
    have w846707 : j t ≠ 0 := by
      intro h0
      rw [h0, HahnSeries.order_zero] at w654578
      exact one_ne_zero w654578.symm
    have hle : 0 ≤ (j t⁻¹).order := (hP₀ _).2 (by rw [h]; exact ValuationSubring.mem_top _)
    have htne : t ≠ 0 := fun h0 => w846707 (by rw [h0, map_zero])
    have hinv : j t⁻¹ * j t = 1 := by rw [← map_mul, inv_mul_cancel₀ htne, map_one]
    have w713276 : j t⁻¹ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
    have w472461 := congrArg HahnSeries.order hinv
    rw [HahnSeries.order_mul w713276 w846707, HahnSeries.order_one, w654578] at w472461
    omega
  have hout : w937633 Γ P₀ T (v911682 O φ.1) :=
    { finite := hT
      off := hoff
      place := by
        intro P hP
        rcases Set.mem_insert_iff.1 hP with rfl | hP
        · exact ⟨w052391, w723401⟩
        · exact w225198 P hP
      w050328 := w123776
      mem := fun f => (hB f).trans (and_comm.trans (and_congr_right' (w672107 f)))
      w630204 := by
        rw [hadj]
        exact (b.w238180 F K w990265.1 φ.1 w142294).1.1
      fibre := ⟨v911682 M.v760515 (Γ.ρ φ), w423081.symm, (b.w238180 M.v760515 Γ.L w313712 (Γ.ρ φ) w327776).1.1⟩ }
  exact ⟨Γ.V, φ, hfoc, w592256 M Γ P₀ T _ hout⟩

end w439130.w285463
