import P.M58238

noncomputable section

namespace w439130.w285463.v861911



open CategoryTheory AlgebraicGeometry KaehlerDifferential

namespace w769517

lemma v531596 {X Y : Scheme.{0}} (f : X ⟶ Y) [GeometricallyIntegral f] :
    GeometricallyConnected f :=
  ⟨fun _ _ y _ fst snd h =>
    haveI := GeometricallyIrreducible.geometrically_irreducibleSpace (f := f) y fst snd h
    inferInstance⟩

lemma w442472 (F : Type) [Field F] [NumberField F] :
    IsProper (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  infer_instance

lemma w982731 (F K : Type) [Field F] [NumberField F] [Field K] : Finite (F →+* K) := by
  by_cases hK : CharZero K
  · exact Finite.of_equiv _ (RingHom.equivRatAlgHom F K).symm
  · have : IsEmpty (F →+* K) :=
      ⟨fun φ => hK ((RingHom.charZero_iff (φ.comp (algebraMap ℚ F)).injective).mp inferInstance)⟩
    infer_instance

lemma w099087 (F K : Type) [Field F] [NumberField F] [Field K]
    (S : Set (Spec (.of K) ⟶ Spec (.of F))) : S.Finite := by
  have := w982731 F K
  refine (Set.finite_range fun φ : F →+* K => Spec.map (CommRingCat.ofHom φ)).subset ?_
  intro t _
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  exact ⟨φ.hom, rfl⟩

abbrev v220501 {F : Type} [Field F] [NumberField F] (C : w285463 F) (t : C.field)
    (c : C.X → C.field) (w713276 : D (Base C.hom) C.field t ≠ 0)
    (w003287 : ∀ y, ∃ U e, y ∈ U ∧ w290935 C.hom U (e • D (Base C.hom) C.field t) ∧
      ∀ z ∈ U, w784698 z (e / c z)) : w919280 where
  X := C.X
  T := Spec (.of F)
  π := C.hom
  b := Spec.map (CommRingCat.ofHom (algebraMap ℚ F))
  w442472 := w442472 F
  connected := v531596 C.hom
  θ := D (Base C.hom) C.field t
  ne := w713276
  c := c
  w667821 := w003287

end w769517

theorem w769517 : w289439 := by
  intro _ cf cc sl gen F _ _ C hg
  obtain ⟨t, c, hcan, w713276, w003287⟩ := cc F C
  let Φ := w769517.v220501 C t c w713276 w003287
  have w812574 : w538774 c := fun y => (sl Φ y).2.1
  have hgen : w507382 C.hom c := fun y => by
    obtain ⟨m, hm, s, hs, hu⟩ := cf F C t c hcan hg y
    exact ⟨m, hm, ⊤, s, trivial, fun z _ => hs z, hu⟩
  have : CompactSpace C.X := QuasiCompact.compactSpace_of_compactSpace C.hom
  obtain ⟨m, hm, ν, W, V, η, hcov, hW⟩ := gen C.X (Spec (.of F)) C.hom c (fun _ => ⊤) w812574 hgen
    (fun _ => trivial)
  classical
  let s : Fin ν → C.field := fun i => if (V i : Set (Spec (.of F))).Nonempty then η i else 0
  refine ⟨Φ, 𝟙 _, 𝟙 _, ν, s, m, hgen, fun K _ C' => w769517.w099087 F K _,
    IsPullback.of_id_fst, hm, fun (y : C.X) => ?_⟩
  have w924030 : c y ≠ 0 := (hcan.2 y).1
  have hreg : ∀ i, s i / c y ^ m ∈ w461946 y := fun i => by
    by_cases h : (V i : Set (Spec (.of F))).Nonempty
    · obtain ⟨p, hp⟩ := h
      have hy : C.hom y ∈ V i := Subsingleton.elim p (C.hom y) ▸ hp
      rw [show s i = η i from ite_eq_left_iff.mpr fun h => (h ⟨p, hp⟩).elim]
      exact (hW i).2.2.2.1 y hy
    · rw [show s i = 0 from ite_eq_right_iff.mpr fun h' => (h h').elim, zero_div]
      exact (w461946 y).zero_mem
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov.symm ▸ trivial : y ∈ ⨆ i, W i)
  have w021286 : C.hom y ∈ V i := (hW i).2.1 hi
  have hinv : (c y ^ m)⁻¹ * c y ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero _ w924030)
  have h1 : (1 : C.field) ∈ w461946 y := (w461946 y).one_mem
  refine ⟨(c y ^ m)⁻¹, ⟨fun j => ?_, i, ?_⟩, fun _ => ?_, 0, ?_⟩
  · change (c y ^ m)⁻¹ * s j ∈ w461946 (X := C.X) y
    rw [mul_comm, ← div_eq_mul_inv]
    exact hreg j
  · have hs : s i = η i := ite_eq_left_iff.mpr fun h => (h ⟨_, w021286⟩).elim
    change w784698 (X := C.X) y ((c y ^ m)⁻¹ * s i)
    rw [mul_comm, ← div_eq_mul_inv, hs]
    exact (hW i).2.2.2.2 y hi
  · change (c y ^ m)⁻¹ * c y ^ m * (![1] : Fin 1 → C.field) _ ∈ w461946 (X := C.X) y
    simp [hinv]
  · change w784698 (X := C.X) y ((c y ^ m)⁻¹ * c y ^ m * (![1] : Fin 1 → C.field) 0)
    simp only [hinv, Matrix.cons_val_zero, mul_one]
    exact ⟨one_ne_zero, h1, by simp⟩

end w439130.w285463.v861911
