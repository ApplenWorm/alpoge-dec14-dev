module

public import P.M49428
public import P.M03765
import P.M75145

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

@[ext] structure v887503 (L : Type*) [Lattice L] [w529494 L] where
  pt : L
  chain : ∀ s, 0 ≤ s → pt ≤ w529494.shift s pt
  w342715 : IntegrableOn (fun r => w919496.rel pt (w529494.shift r w529494.base)) (Set.Ioi 0)
  w217880 : IntegrableOn (fun r => w919496.rel w529494.base (w529494.shift r pt)) (Set.Ioi 0)
namespace v887503
variable {L : Type*} [Lattice L] [w529494 L]
def w282760 (F G : v887503 L) (r : ℝ) : ℝ := w919496.rel F.pt (w529494.shift r G.pt)
def w559117 (F G : v887503 L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (w282760 F G r + w282760 G F r))
theorem w916118 : IntegrableOn
    (fun r => w919496.rel (w529494.base : L) (w529494.shift r w529494.base)) (Set.Ioi 0) :=
  integrableOn_zero.congr_fun (fun r hr => (w919496.w644840 (w529494.w944690 r (le_of_lt hr))).symm)
    measurableSet_Ioi
def o : v887503 L := ⟨w529494.base, w529494.w944690, w916118, w916118⟩
def w907786 (F : v887503 L) : ℝ := val F.pt
end v887503
namespace w529494
variable {L : Type*} [Lattice L] [w529494 L]
theorem w535229 (a : L) : shift 0 a = a := (shift 0).injective (by rw [← shift_add, add_zero])
theorem w581254 (s : ℝ) (a : L) : shift (-s) (shift s a) = a := by rw [← shift_add, neg_add_cancel, w535229]
theorem w600119 (s t : ℝ) (a : L) : shift s (shift t a) = shift t (shift s a) := by
  rw [← shift_add, ← shift_add, add_comm]
theorem w413175 (s : ℝ) (a b : L) : w919496.rel (shift s a) (shift s b) = w919496.rel a b := by
  simp only [w919496.rel, ← OrderIso.map_inf, w439090]; ring
theorem w725575 : 0 ≤ rank L := by
  have := w919496.w472769 (w944690 (L := L) 1 zero_le_one)
  rw [w439090] at this; linarith
end w529494
namespace v887503
variable {L : Type*} [Lattice L] [w529494 L]
theorem w728060 (F : v887503 L) : Monotone fun s => w529494.shift s F.pt := fun s t h => by
  have := (w529494.shift s).monotone (F.chain (t - s) (sub_nonneg.2 h))
  rwa [← w529494.shift_add, add_sub_cancel] at this
private theorem w077573 (a : L) (G : v887503 L) : Antitone fun r => w919496.rel a (w529494.shift r G.pt) :=
  fun _ _ h => w919496.w895721 a (G.w728060 h)
theorem w842816 (s : ℝ) (F : v887503 L) :
    IntegrableOn (fun r => w919496.rel (w529494.shift s F.pt) (w529494.shift r w529494.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => w919496.rel w529494.base (w529494.shift r (w529494.shift s F.pt))) (Set.Ioi 0) := by
  constructor
  · refine (w649747 (w077573 F.pt o) F.w342715 (-s)).congr_fun (fun r _ => ?_)
      measurableSet_Ioi
    refine (w529494.w413175 s _ _).symm.trans ?_
    rw [← w529494.shift_add, add_add_neg_cancel'_right]
    rfl
  · simpa only [← w529494.shift_add] using w649747 (w077573 _ F) F.w217880 s
def shift (s : ℝ) (F : v887503 L) : v887503 L where
  pt := w529494.shift s F.pt
  chain t ht := by rw [w529494.w600119]; exact (w529494.shift s).monotone (F.chain t ht)
  w342715 := (w842816 s F).1
  w217880 := (w842816 s F).2
@[simp] theorem w488223 (s : ℝ) (F : v887503 L) : (F.shift s).pt = w529494.shift s F.pt := rfl
@[simp] theorem w590767 : (o : v887503 L).pt = w529494.base := rfl
theorem w645241 (s : ℝ) (F : v887503 L) : (F.shift s).w907786 = F.w907786 + s * w529494.rank L := w529494.w439090 s F.pt
theorem w788337 {F G : v887503 L} {a : L} (h₁ : F.pt ≤ a) (h₂ : a ≤ G.pt) :
    IntegrableOn (fun r => w919496.rel a (w529494.shift r w529494.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => w919496.rel w529494.base (w529494.shift r a)) (Set.Ioi 0) := by
  have back : ∀ r, w919496.rel w529494.base (w529494.shift r a) = w919496.rel (w529494.shift (-r) o.pt) a :=
    fun r => by rw [← w529494.w413175 (-r), w529494.w581254, w590767]
  have anti : Antitone fun r => w919496.rel w529494.base (w529494.shift r a) := fun r r' h => by
    simpa only [back] using w919496.w473026 (o.w728060 (neg_le_neg h)) a
  exact ⟨G.w342715.mono_nonneg (w077573 a o).measurable.aestronglyMeasurable
      (.of_forall fun _ => w919496.w858848 _ _) (.of_forall fun _ => w919496.w473026 h₂ _),
    F.w217880.mono_nonneg anti.measurable.aestronglyMeasurable (.of_forall fun _ => w919496.w858848 _ _)
      (.of_forall fun r => w919496.w895721 _ ((w529494.shift r).monotone h₁))⟩
variable {L' : Type*} [Lattice L'] [w529494 L']
def v196279 (f : L → L') (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (w573381 : ∀ a, val (f a) = val a)
    (hs : ∀ s a, f (w529494.shift s a) = w529494.shift s (f a)) (hb : f w529494.base = w529494.base)
    (F : v887503 L) : v887503 L' where
  pt := f F.pt
  chain s h := by rw [← hs, ← inf_eq_left, ← hi, inf_eq_left.2 (F.chain s h)]
  w342715 := by simpa only [← hb, ← hs, w919496.rel, ← hi, w573381] using F.w342715
  w217880 := by simpa only [← hb, ← hs, w919496.rel, ← hi, w573381] using F.w217880
end v887503

end w357961
