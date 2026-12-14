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
    (fun r => w919496.rel (w529494.base : L) (w529494.shift r w529494.base)) (Set.Ioi 0) := by
  exact integrableOn_zero.congr_fun
    (fun r hr => (w919496.w644840 (w529494.w944690 r (le_of_lt hr))).symm) measurableSet_Ioi
def o : v887503 L := ⟨w529494.base, w529494.w944690, w916118, w916118⟩
def w907786 (F : v887503 L) : ℝ := val F.pt
end v887503
namespace w529494
variable {L : Type*} [Lattice L] [w529494 L]
theorem w535229 (a : L) : shift 0 a = a :=
  (shift 0).injective (by rw [← shift_add, add_zero])
theorem w581254 (s : ℝ) (a : L) : shift (-s) (shift s a) = a := by
  rw [← shift_add, neg_add_cancel, w535229]
theorem w600119 (s t : ℝ) (a : L) : shift s (shift t a) = shift t (shift s a) := by
  rw [← shift_add, ← shift_add, add_comm]
theorem w413175 (s : ℝ) (a b : L) : w919496.rel (shift s a) (shift s b) = w919496.rel a b := by
  simp only [w919496.rel, ← OrderIso.map_inf, w439090, add_sub_add_right_eq_sub]
theorem w725575 : 0 ≤ rank L := by
  simpa [w439090] using w919496.w472769 (w944690 (L := L) 1 zero_le_one)
private theorem w347035 {a : L} (h : ∀ s, 0 ≤ s → a ≤ shift s a) :
    Monotone fun s => shift s a := fun s t hst => by
  simpa [← shift_add] using (shift s).monotone (h (t - s) (sub_nonneg.2 hst))
private theorem w316314 (s : ℝ) (a b : L) :
    w919496.rel (shift s a) b = w919496.rel a (shift (-s) b) := by
  rw [← w413175 s a, ← shift_add, add_neg_cancel, w535229]
end w529494
namespace v887503
variable {L : Type*} [Lattice L] [w529494 L]
theorem w728060 (F : v887503 L) : Monotone fun s => w529494.shift s F.pt :=
  w529494.w347035 F.chain
private theorem w261085 (a : L) {b : L} (hb : ∀ s, 0 ≤ s → b ≤ w529494.shift s b) :
    Antitone fun r => w919496.rel a (w529494.shift r b) :=
  fun _ _ h => w919496.w895721 a (w529494.w347035 hb h)
private theorem w530865 (a : L) :
    Antitone fun r => w919496.rel (w529494.base : L) (w529494.shift r a) := fun r r' h => by
  simpa [w529494.w316314] using
    w919496.w473026 (w529494.w347035 w529494.w944690 (neg_le_neg h)) a
theorem w842816 (s : ℝ) (F : v887503 L) :
    IntegrableOn (fun r => w919496.rel (w529494.shift s F.pt) (w529494.shift r w529494.base))
      (Set.Ioi 0) ∧
    IntegrableOn (fun r => w919496.rel w529494.base (w529494.shift r (w529494.shift s F.pt)))
      (Set.Ioi 0) := by
  refine ⟨?_, by simpa only [← w529494.shift_add] using
    w649747       (w530865 F.pt) F.w217880 s⟩
  simpa only [w529494.w316314, ← w529494.shift_add, add_comm] using
    w649747 (w261085 F.pt w529494.w944690) F.w342715 (-s)
def shift (s : ℝ) (F : v887503 L) : v887503 L where
  pt := w529494.shift s F.pt
  chain t ht := w529494.w600119 s t F.pt ▸ (w529494.shift s).monotone (F.chain t ht)
  w342715 := (w842816 s F).1
  w217880 := (w842816 s F).2
@[simp] theorem w488223 (s : ℝ) (F : v887503 L) : (F.shift s).pt = w529494.shift s F.pt := rfl
@[simp] theorem w590767 : (o : v887503 L).pt = w529494.base := rfl
theorem w645241 (s : ℝ) (F : v887503 L) : (F.shift s).w907786 = F.w907786 + s * w529494.rank L :=
  w529494.w439090 s F.pt
theorem w788337 {F G : v887503 L} {a : L} (h₁ : F.pt ≤ a) (h₂ : a ≤ G.pt) :
    IntegrableOn (fun r => w919496.rel a (w529494.shift r w529494.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => w919496.rel w529494.base (w529494.shift r a)) (Set.Ioi 0) :=
  ⟨Integrable.mono' G.w342715 (w261085 a w529494.w944690).measurable.aestronglyMeasurable
      (ae_of_all _ fun _ => by
        simpa [abs_of_nonneg, w919496.w858848] using w919496.w473026 h₂ _),
    Integrable.mono' F.w217880 (w530865 a).measurable.aestronglyMeasurable
      (ae_of_all _ fun r => by
        simpa [abs_of_nonneg, w919496.w858848] using
          w919496.w895721 _ ((w529494.shift r).monotone h₁))⟩
variable {L' : Type*} [Lattice L'] [w529494 L']
def v196279 (f : L → L') (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (w573381 : ∀ a, val (f a) = val a)
    (hs : ∀ s a, f (w529494.shift s a) = w529494.shift s (f a))
    (hb : f w529494.base = w529494.base)
    (F : v887503 L) : v887503 L' where
  pt := f F.pt
  chain s h := hs s F.pt ▸ inf_eq_left.1 (by rw [← hi, inf_eq_left.2 (F.chain s h)])
  w342715 := by simpa only [← hb, ← hs, w919496.rel, ← hi, w573381] using F.w342715
  w217880 := by simpa only [← hb, ← hs, w919496.rel, ← hi, w573381] using F.w217880
end v887503

end w357961
