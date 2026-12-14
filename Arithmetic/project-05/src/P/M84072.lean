module
public import P.M25134
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870
open AlgebraicGeometry CategoryTheory w439130.V.w052580

namespace w085090
variable {k : Type} [Field k] {V : w596018 k} {F : Type} [Field F] [Algebra k F]

private theorem w185987 (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  rw [V.algebraMap_eq, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (U := ⊤) trivial]
  rfl

private def tov294081 (P : V.v294081 F) : (w937455 V).v294081 F where
  pt := P.pt
  eval := P.iso.toRingHom.comp (V.X.residue P.pt).hom
  isLocalHom := ⟨fun a ha => by
    have h : IsLocalRing.residue (V.X.presheaf.stalk P.pt) a ≠ 0 := fun h₀ => by
      have h₁ : (V.X.residue P.pt).hom a = 0 := h₀
      exact ha.ne_zero (show P.iso ((V.X.residue P.pt).hom a) = 0 by rw [h₁, map_zero])
    exact (IsLocalRing.residue_ne_zero_iff_isUnit a).1 h⟩
  eval_const c a h := by
    obtain rfl : a = V.X.presheaf.germ ⊤ P.pt trivial (V.const c) :=
      w860346 (X := V.X) P.pt (h.trans (w185987 P.pt c).symm)
    exact P.w124410 c

private theorem w743868 (P : V.v294081 F) {ι E : Type} [AddCommGroup E] [Module V.K E]
    {e : E} {f : ι → V.K} (he : e ≠ 0)
    (hf : ∀ i, f i = 0 ∨ w667230.w784698 (V := w937455 V) P.pt (f i)) {w : E}
    {a : ι → V.X.presheaf.stalk P.pt} (hw : w ≠ 0)
    (w741467 : ∀ i, f i • e = algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) • w)
    (ha : ∃ i, IsUnit (a i)) :
    ∃ v : V.K, w667230.w784698 (V := w937455 V) P.pt v ∧
      ∀ i, algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) = f i * v := by
  obtain ⟨i₀, hi₀⟩ := ha
  have hα : w667230.w784698 (V := w937455 V) P.pt
      (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i₀)) :=
    (w667230.w151150 (V := w937455 V) (x := P.pt)).2 hi₀
  set u := (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i₀))⁻¹ * f i₀ with w428303
  have hwu : w = u • e := by
    rw [w428303, mul_smul, w741467 i₀, smul_smul, inv_mul_cancel₀ hα.1, one_smul]
  have hu : u ≠ 0 := fun h => hw (by rw [hwu, h, zero_smul])
  have hf₀ : f i₀ ≠ 0 := fun h => hu (by rw [w428303, h, mul_zero])
  have hunit : w667230.w784698 (V := w937455 V) P.pt (f i₀) := (hf i₀).resolve_left hf₀
  refine ⟨u⁻¹, ?_, fun i => ?_⟩
  · rw [w428303, mul_inv, inv_inv]
    exact hα.mul hunit.v308409
  · have h : f i • e = (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) * u) • e := by
      rw [w741467 i, hwu, smul_smul]
    rw [smul_left_injective V.K he h, mul_inv_cancel_right₀ hu]

end w085090

open w085090 in
theorem w243162 : w085090 := by
  intro k _ V F _ _ P
  refine ⟨tov294081 P, rfl, ?_⟩
  intro ι E _ _ e f z he hf ⟨w, a, hw, w741467, ha, hz⟩
  obtain ⟨v, w573381, hav⟩ := w743868 P he hf hw w741467 ha
  refine ⟨(tov294081 P).v080867 v, ((tov294081 P).w603097).2 w573381, funext fun i => ?_⟩
  have hreg : w078076 P.pt (f i) :=
    (hf i).elim (fun h => h ▸ ⟨0, map_zero _⟩) (fun h => h.2.1)
  have w107972 : (tov294081 P).v080867 (f i * v) = (tov294081 P).eval (a i) := by
    rw [← hav i]
    exact (tov294081 P).w118507 (a i)
  calc z i = (tov294081 P).eval (a i) := hz i
    _ = (tov294081 P).v080867 (f i * v) := w107972.symm
    _ = (tov294081 P).v080867 (f i) * (tov294081 P).v080867 v := w667230.v294081.w289981 _ hreg w573381.2.1
    _ = ((tov294081 P).v080867 v • ((tov294081 P).v080867 ∘ f)) i := mul_comm _ _

end w439130.v875870
