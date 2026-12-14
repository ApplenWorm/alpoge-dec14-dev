import P.M21824

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open w285463 w285463.v861911 w285463.v296206
open w919802

namespace w421964

theorem v327114 {X : Scheme.{0}} (b : X ⟶ Spec (.of ℚ)) [LocallyOfFiniteType b] (O : X.Opens) (h : IsAffineOpen O)
    {L : Type} [Field L] (ρ : Γ(X, O) →+* L) : ∃ s : Finset Γ(X, O), ∀ C : Subring L, (∀ q : ℚ, (q : L) ∈ C) →
      (∀ x ∈ s, ρ x ∈ C) → ∀ x, ρ x ∈ C := by
  have f : (b.appLE ⊤ O le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType b inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨O, h⟩ le_top
  let _ := (b.appLE ⊤ O le_top).hom.toAlgebra
  obtain ⟨s, hs⟩ := f.out
  refine ⟨s, fun C hq hC x => ?_⟩
  have hx : x ∈ Algebra.adjoin Γ(Spec (.of ℚ), ⊤) (s : Set Γ(X, O)) := hs.ge trivial
  induction hx using Algebra.adjoin_induction with
  | mem x m => exact hC x m
  | algebraMap r =>
    obtain ⟨q, rfl⟩ := (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.surjective r
    have := eq_ratCast ((ρ.comp (algebraMap Γ(Spec (.of ℚ), ⊤) Γ(X, O))).comp
      (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.toRingHom) q
    exact (show ρ _ = _ from this) ▸ hq q
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q

def v569334 {K L : Type} [Field K] [Field L] [Algebra K L] (d : Derivation K L L) : Subring L where
  carrier := {x | d x = 0}
  mul_mem' p q := by simp_all
  one_mem' := by simp
  add_mem' p q := by simp_all
  zero_mem' := by simp
  neg_mem' p := by simp_all

end w421964

theorem w269986 (h : w492299) : w795810 := by
  classical
  intro K L _ _ _ _ Φ d S U hU
  obtain ⟨γ, g⟩ := h.w762991 K L Φ d S
  obtain ⟨y, n⟩ := v903378 S hU
  obtain ⟨T, w377402, w605006⟩ := (g y n.1).2.2.2
  have co := (w727006 Φ.tow945100).2.1
  have ul := w519636.w546907 Φ.X
  have ev : ∀ᶠ z in nhds y, w784698 z (Φ.v222264 y / Φ.v222264 z) ∧ ∀ f ∈ T, f ∈ w461946 z :=
    (co y).and ((eventually_all_finset T).2 fun f m => (ul.1 f).1.mem_nhds (w377402 f m))
  obtain ⟨_, ⟨O, w255389, rfl⟩, w983405, sub⟩ := Φ.X.isBasis_affineOpens.mem_nhds_iff.1 ev
  have w443908 : genericPoint Φ.X ∈ O := ((genericPoint_spec Φ.X).specializes (Set.mem_univ _)).mem_open O.2 w983405
  have w726451 := n.1.mem_open O.2 w983405
  obtain ⟨ρ, hρ⟩ := hom O w443908 w726451
  obtain ⟨s, hs⟩ := w421964.v327114 (Φ.π ≫ Φ.b) O w255389 ρ
  obtain ⟨-, sec, fr⟩ := w519636.sections' ℚ Φ.X (Φ.π ≫ Φ.b) O w443908
  have reg := fun a z m => (ul.2.2 O w443908 a z m).1
  refine ⟨s.image ρ, γ y, ?_, ?_, fun U' r m => ?_⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩
    exact v049065 (n.2 _ (reg a y w983405)) (hρ a)
  · by_contra! z
    have all : ∀ a, d (ρ a) = 0 := hs (w421964.v569334 d) (fun q => by
      rw [← map_ratCast (algebraMap K L)]; exact d.map_algebraMap _) fun x m => z _ (Finset.mem_image_of_mem _ m)
    obtain ⟨f, w187845, e, sl, w198004⟩ := v500581 S
    obtain ⟨f', hf⟩ := ex w187845
    obtain ⟨e', he⟩ := ex w198004.2.1
    obtain ⟨_, ⟨_, a, rfl⟩, a0, w465623, _, b, w779527⟩ := (fr w255389).1 _ w726451 f w187845
    have w308026 := (v050325 (hρ a)).2 ⟨a0, reg a _ w726451, w465623⟩
    have := all b
    rw [v584265 (hρ b) (w779527 ▸ mul (hρ a) hf), d.leibniz, all, smul_zero, add_zero, smul_eq_mul] at this
    have k := (g _ specializes_rfl).2.2.1 f e f' e' sl hf he
    rw [(mul_eq_zero.1 this).resolve_left w308026, zero_pow Φ.pos.ne'] at k
    exact pow_ne_zero _ (mul_ne_zero ((v050325 he).2 w198004) (g _ specializes_rfl).1) k.symm
  · have val : ∀ f, (∀ z ∈ O, f ∈ w461946 z) → ∃ w ∈ U', v230335 S.q f w := fun f hf => by
      obtain ⟨_, a, rfl⟩ := (sec f).2 hf
      exact ⟨ρ a, hs U'.toSubring r (fun x w382937 => m _ (Finset.mem_image_of_mem _ w382937)) a, hρ a⟩
    refine ⟨w605006 U' fun f w187845 => val f fun z w646542 => (sub w646542).2 f w187845, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩
    have sl : ∀ z ∈ O, ∃ e ∈ w461946 z, Φ.v494048 (Φ.v222264 y) (Φ.X.presheaf.germ O _ w443908 a) e := fun z w646542 => by
      obtain ⟨e, w470490, w302158⟩ := (w519636.w859975 Φ.tow919280 z).2.2.2 _ (reg a z w646542)
      refine ⟨_, mul_mem (mul_mem w470490 ((w727006 Φ.tow945100).2.2 z).1) (sub w646542).1.2.2, w302158.trans ?_⟩
      rw [inv_div, mul_assoc, div_mul_cancel₀ _ (w248437 co y), w945100.v222264, mul_assoc,
        mul_div_cancel₀ _ (w248437 (w727006 _).1 z)]
    obtain ⟨e, -, w302158⟩ := sl y w983405
    obtain ⟨w, w383109, hw⟩ := val e fun z w646542 => by
      obtain ⟨e', w470490, w433883⟩ := sl z w646542
      rwa [mul_right_cancel₀ (w248437 co y) (smul_left_injective Φ.K Φ.ne (w302158.symm.trans w433883))]
    rw [v739766 g n.1 w302158 (hρ a) hw U']
    exact mul_le_of_le_one_left' ((U'.valuation_le_one_iff _).2 w383109)

end w439130.v240138.w478512
