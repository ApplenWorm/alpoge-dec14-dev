import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w592527

open CategoryTheory AlgebraicGeometry TopologicalSpace

variable {X : Scheme.{0}} [IsIntegral X]

lemma w548287 {U : X.Opens} {z : X} (hz : z ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).specializes (Set.mem_univ z)).mem_open U.isOpen hz

lemma w663342 {U : X.Opens} {z : X} (hz : z ∈ U) (h : genericPoint X ∈ U)
    (a : Γ(X, U)) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.germ U z hz a) =
      X.presheaf.germ U _ h a := by
  rw [RingHom.algebraMap_toAlgebra]
  exact X.presheaf.germ_stalkSpecializes_apply hz _ a

lemma w642440 {y z : X} (h : z ⤳ y) (a : X.presheaf.stalk y) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.stalkSpecializes h a) =
      algebraMap (X.presheaf.stalk y) X.functionField a := by
  simp only [RingHom.algebraMap_toAlgebra]
  exact X.presheaf.stalkSpecializes_comp_apply _ _ a

lemma v109856 (z : X) :
    Function.Injective (algebraMap (X.presheaf.stalk z) X.functionField) :=
  IsFractionRing.injective _ _

lemma w207089 {z : X} (a : X.presheaf.stalk z) :
    w784698 z (algebraMap (X.presheaf.stalk z) X.functionField a) ↔ IsUnit a := by
  constructor
  · rintro ⟨w713276, -, b, hb⟩
    refine IsUnit.of_mul_eq_one b (v109856 z ?_)
    have h0 : algebraMap (X.presheaf.stalk z) X.functionField a ≠ 0 := w713276
    rw [map_mul, hb, map_one, mul_inv_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    refine ⟨(map_ne_zero_iff _ (v109856 z)).2 u.ne_zero, ⟨_, rfl⟩, ⟨(u⁻¹ : _), ?_⟩⟩
    exact map_units_inv (algebraMap (X.presheaf.stalk z) X.functionField) u

lemma w205634 {z : X} (a : X.presheaf.stalk z) :
    w593040 z (algebraMap (X.presheaf.stalk z) X.functionField a) ↔
      a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
  constructor
  · rintro ⟨b, hb, hba⟩
    rwa [← v109856 z hba]
  · exact fun ha => ⟨a, ha, rfl⟩

lemma w833931 (f : X.functionField) : IsOpen {z | f ∈ w461946 z} := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨a, rfl⟩
  obtain ⟨U, hz, s, rfl⟩ := X.presheaf.exists_germ_eq (x := z) a
  refine ⟨U, fun w hw => ⟨X.presheaf.germ U w hw s, ?_⟩, U.isOpen, hz⟩
  rw [w663342 hw (w548287 hw), w663342 hz (w548287 hz)]

end w592527

theorem w280283 : w834859 := by
  intro _ X _
  refine ⟨fun f => ⟨w592527.w833931 f, ?_, ?_⟩, ?_, ?_⟩
  · exact isOpen_const.and ((w592527.w833931 f).and (w592527.w833931 f⁻¹))
  · rintro z ⟨a, rfl⟩
    rw [w592527.w207089, w592527.w205634, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, not_not]
  · rintro y z h _ ⟨a, rfl⟩
    exact ⟨_, w592527.w642440 h a⟩
  · intro U h a z hz
    rw [← w592527.w663342 hz h, w592527.w207089,
      AlgebraicGeometry.Scheme.mem_basicOpen X a z hz]
    exact ⟨⟨_, rfl⟩, Iff.rfl⟩

end w439130.w285463.v861911
