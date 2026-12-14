import P.M94421
import P.M27544

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open w285463 w285463.v861911 w285463.v296206

theorem w929813 (_ : w465156) : w466863 := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc Φ d δ S hδ
  obtain ⟨p, hp⟩ := w164819 w519636 Φ.tow919280 𝒰 E K e (fun k => (S k).p) he
  obtain ⟨q, hq⟩ := w164819 w519636 Φ.tow919280 𝒰 L Ω ℓ (fun k => (S k).q) hl
  refine ⟨⟨q, p, fun i => ℓ fun k => (S k).A i, fun i => ℓ fun k => (S k).B i,
    w054944 w519636 _ 𝒰 E K e _ he L Ω ℓ _ _ _ _ q hl hc (fun k => (S k).base) hp hq,
    (hq.1 ⟨_, (w519636.w237478 _).1⟩).2 (.of_forall fun k => (S k).smooth),
    (hq.1 ⟨_, Φ.z.isClosedEmbedding.isClosed_range.isOpen_compl⟩).2 (.of_forall fun k => (S k).off),
    w490561.v915263 hl fun k => (S k).w369831, w490561.v915263 hl fun k => (S k).w253090, ?_⟩, hq, fun _ => rfl, fun _ => rfl⟩
  intro u f g f' a b i j s v1 v2 v3
  obtain ⟨f', rfl⟩ := hl.1 f'
  obtain ⟨a, rfl⟩ := hl.1 a
  obtain ⟨b, rfl⟩ := hl.1 b
  simp only [hδ, ← map_mul, ← map_pow]
  refine (w490561.v453672 hl).2 ?_
  filter_upwards [(hq.2 _ _).1 v1, (hq.2 _ _).1 v2, (hq.2 _ _).1 v3] with k a1 a2 a3
  exact (S k).cross u f g _ _ _ i j s a1 a2 a3

end w439130.v240138.w478512
