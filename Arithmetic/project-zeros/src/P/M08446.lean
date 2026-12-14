module
public import P.M30771

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

attribute [local instance 2000] Pi.Function.module v747052.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : v556251)
  {κ : Type} [Fintype κ]

def w177363 (f : ℕ) {κ : Type} [Fintype κ] (A B : (w822405 ω T).Sub κ) : ℝ≥0∞ :=
  T.rel (w426690 ω T κ A) (w426690 ω T κ B) / f

theorem w158245 (f : ℕ) : w433160 (w822405 ω T) (w177363 ω T f) where
  w644840 h := by
    rw [w177363, T.w644840 ((w147278 ω T).mpr h), ENNReal.zero_div]
  w961613 A B := by
    rw [w177363, w177363, w632320, T.w961613]
  rel_add hCB hBA := by
    rw [w177363, w177363, w177363, T.rel_add ((w147278 ω T).mpr hCB) ((w147278 ω T).mpr hBA), ENNReal.add_div]
  rel_map t A B := by
    rw [w177363, w177363, w037930, w800124, w683194, w796711, w121190, T.rel_map]

def w979020 (f : ℕ) : w924590 ℤ := w924590.v376620 (w822405 ω T) (w177363 ω T f) (w158245 ω T f)

theorem w426086 [DecidableEq κ] {S : T.Sub (κ × D)} (A : ℕ → T.Sub (κ × D))
    (hA : ∀ n, w937777 T ω (A n))
    (h : Tendsto (fun n => T.rel S (A n) + T.rel (A n) S) atTop (𝓝 0)) : w937777 T ω S := by
  intro a
  apply T.strict
  refine le_antisymm (ge_of_tendsto' h fun n => ?_) (zero_le)
  calc T.rel (w711097 T ω a S) S
      ≤ T.rel (w711097 T ω a S) (w711097 T ω a (A n)) + T.rel (w711097 T ω a (A n)) S :=
        w924590.w668624 _ _ _ _
    _ ≤ T.rel S (A n) + (T.rel (w711097 T ω a (A n)) (A n) + T.rel (A n) S) :=
        add_le_add (w924590.w112482 _ _ _ _) (w924590.w668624 _ _ _ _)
    _ = T.rel S (A n) + T.rel (A n) S := by
        rw [T.w644840 (hA n a), zero_add]

theorem w263674 {f : ℕ} (hf : 0 < f) (A B : (w822405 ω T).Sub κ) :
    T.rel (w426690 ω T κ A) (w426690 ω T κ B) = f * w177363 ω T f A B :=
  (ENNReal.mul_div_cancel (by exact_mod_cast hf.ne') (ENNReal.natCast_ne_top f)).symm

theorem w305258 {f : ℕ} (hf : 0 < f) {A B : (w822405 ω T).Sub κ} (h : w177363 ω T f A B = 0) : A ≤ B := by
  rw [w177363, ENNReal.div_eq_zero_iff] at h
  rcases h with h | h
  · exact (w147278 ω T).mp (T.strict h)
  · exact absurd h (ENNReal.natCast_ne_top f)

theorem w298788 {f : ℕ} (hf : 0 < f) : (w979020 ω T f).v875870 where
  up {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.up (fun n => w426690 ω T κ (A n))
      (fun m n h => (w147278 ω T).mpr (hA h)) (by
        rw [iSup_congr fun n => w263674 ω T hf (A n) (A 0), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (w325472 ω T S).mpr (w426086 ω T _
      (fun n => (w325472 ω T _).mp ⟨A n, rfl⟩) (by simpa [h0] using hl))
    refine ⟨B, fun n => ?_, ?_⟩
    · change T.rel _ _ / f = 0
      rw [h0 n, ENNReal.zero_div]
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
      rwa [ENNReal.zero_div] at this
  down {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.down (fun n => w426690 ω T κ (A n))
      (fun m n h => (w147278 ω T).mpr (hA h)) (by
        rw [iSup_congr fun n => w263674 ω T hf (A 0) (A n), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (w325472 ω T S).mpr (w426086 ω T _
      (fun n => (w325472 ω T _).mp ⟨A n, rfl⟩) (by simpa [h0] using hl))
    refine ⟨B, fun n => ?_, ?_⟩
    · change T.rel _ _ / f = 0
      rw [h0 n, ENNReal.zero_div]
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
      rwa [ENNReal.zero_div] at this

def w923866 (f : ℕ) (hf : 0 < f) : w961244.{0} ℤ where
  tow924590 := w979020 ω T f
  strict h := w305258 ω T hf h
  complete := w298788 ω T hf

end w883580.Field
