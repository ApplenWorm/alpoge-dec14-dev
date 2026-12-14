module
public import P.M33057
public import P.M13752
public import P.M67832
public import P.M75980
import P.M12300
import P.M07097

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w302447 {K : Type} [Field K] (f : 𝓞 L →+* K) (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) (h : t.det = 1) :
    (t.map f).det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_one]

theorem w378517 {K : Type} [Field K] (f : 𝓞 L →+* K) {t t' : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (h : f (t 0 0 * t' 0 1 - t 0 1 * t' 0 0) ≠ 0) : (t.map f) 0 0 * (t'.map f) 0 1 ≠ (t.map f) 0 1 * (t'.map f) 0 0 := by
  intro e
  apply h
  simp only [Matrix.map_apply] at e
  rw [map_sub, map_mul, map_mul, e, sub_self]

def w348812 (w : w178017 L) {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, w904492.w327685 (y v) R) : w904492.v999155 w.W.M k where
  g v := toF (w858857 v)
  det v := by
    rw [w302447 _ _ (w557112 v)]
    exact one_ne_zero
  w560302 v v' hvv' := w378517 _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).2 (hap hvv'))
  z := y
  R _ := R
  int := hy

theorem w192740 (w : w178017 L) {k : ℕ} {w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, w904492.w327685 (y v) R) : (w348812 w w858857 w557112 hap y R hy).w932892 ((p.1 : L), (p.2 : L)) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have h1 : p.1 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.fst h0)
    have h2 : p.2 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.snd h0)
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  · show algebraMap (𝓞 L) L (w858857 v 0 0) * (p.1 : L) + algebraMap (𝓞 L) L (w858857 v 0 1) * (p.2 : L) ≠ 0
    have h := NumberField.RingOfIntegers.coe_ne_zero_iff.2 (hoff v)
    rwa [map_add, map_mul, map_mul] at h

theorem w104685 (w : w178017 L) {k : ℕ} {w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, w858857 v 0 0 * p.1 + w858857 v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, ((w858857 v 0 0 : 𝓞 L) : L) * (w904492.v749107 (nd v)).1 + ((w858857 v 0 1 : 𝓞 L) : L) * (w904492.v749107 (nd v)).2 = 0)
    {N : Finset (OnePoint L)} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint L → w.W.M.F) {R : ℕ}
    (hz : ∀ v, w904492.w327685 (z (nd v)) R) {s : OnePoint L} (hs : (w904492.v749107 s).1 * (p.2 : L) = (w904492.v749107 s).2 * (p.1 : L)) :
    w674138 N z R s = (w348812 w w858857 w557112 hap (fun v => z (nd v)) R hz).v892529 ((p.1 : L), (p.2 : L)) := by
  rw [w009761 (w348812 w w858857 w557112 hap (fun v => z (nd v)) R hz) N z R nd hN
    (fun v => by
      show algebraMap (𝓞 L) L (w858857 v 0 0) * (w904492.v749107 (nd v)).1 + algebraMap (𝓞 L) L (w858857 v 0 1) * (w904492.v749107 (nd v)).2 = 0
      exact hnd v) (fun v => rfl) (fun v => le_rfl) s]
  exact w419384 _ (w552798 s) (w192740 w w557112 hap hp hoff _ R hz) hs

end w883580.Field.v690086
