module
public import P.M35189

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace w883580.Field
open w357961

namespace w452763

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable (A : v746865)

def rel {κ : Type} [Fintype κ] (S T : (w156804 b A).Sub κ) : ℝ≥0∞ :=
  A.M.rel (v061598 b A S) (v061598 b A T) / (Fintype.card D : ℝ≥0∞)

include b in
theorem v010547 : (Fintype.card D : ℝ≥0∞) ≠ 0 := by
  haveI := b.index_nonempty
  exact_mod_cast Fintype.card_ne_zero

theorem w527752 : w433160 (w156804 b A) (rel b A) where
  w644840 h := by
    rw [rel, A.M.w644840 (w025139.2 h), ENNReal.zero_div]
  w961613 S T := by
    rw [rel, rel, w139095, A.M.w961613]
  rel_add hCB hBA := by
    rw [rel, rel, rel, A.M.rel_add (w025139.2 hCB) (w025139.2 hBA), ENNReal.add_div]
  rel_map t S T := by
    rw [rel, rel, w250100, w127270, w846169, A.M.rel_map]

def w858694 : w924590.{0} L := w924590.v376620 (w156804 b A) (rel b A) (w527752 b A)

variable {b A}

theorem w146734 {κ : Type} [Fintype κ] {S T : (w156804 b A).Sub κ} :
    rel b A S T = 0 ↔ A.M.rel (v061598 b A S) (v061598 b A T) = 0 := by
  rw [rel, ENNReal.div_eq_zero_iff]
  simp [ENNReal.natCast_ne_top]

theorem w231318 {κ : Type} [Fintype κ] (f g : ℕ → (w156804 b A).Sub κ)
    (h : (⨆ n, rel b A (f n) (g n)) ≠ ∞) : (⨆ n, A.M.rel (v061598 b A (f n)) (v061598 b A (g n))) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card D)) h) ?_
  refine iSup_le fun n => ?_
  calc A.M.rel (v061598 b A (f n)) (v061598 b A (g n))
      = (Fintype.card D : ℝ≥0∞) * rel b A (f n) (g n) := by
        rw [rel, ENNReal.mul_div_cancel (v010547 b) (ENNReal.natCast_ne_top _)]
    _ ≤ (Fintype.card D : ℝ≥0∞) * ⨆ n, rel b A (f n) (g n) := by
        gcongr
        exact le_iSup (fun n => rel b A (f n) (g n)) n

theorem w426086 {κ : Type} [Fintype κ] [DecidableEq κ] (B : A.M.Sub (κ × D))
    (X : ℕ → (w156804 b A).Sub κ) (u : ℕ → ℝ≥0∞) (hu : Tendsto u atTop (𝓝 0))
    (hle : ∀ n, A.M.rel B (v061598 b A (X n)) + A.M.rel (v061598 b A (X n)) B ≤ u n) : v240138 b A B := by
  intro a
  have hX : ∀ n, (v061598 b A (X n)).map (v675756 b (a • (1 : Matrix κ κ L))) ≤ v061598 b A (X n) := fun n => by
    rw [← w127270]; exact w025139.2 (w881688 a (X n))
  have hb : ∀ n, A.M.rel (B.map (v675756 b (a • (1 : Matrix κ κ L)))) B ≤ u n := fun n => by
    set t := v675756 b (a • (1 : Matrix κ κ L))
    calc A.M.rel (B.map t) B
        ≤ A.M.rel (B.map t) ((v061598 b A (X n)).map t) + A.M.rel ((v061598 b A (X n)).map t) B :=
          w924590.w668624 _ _ _ _
      _ ≤ A.M.rel B (v061598 b A (X n)) + (A.M.rel ((v061598 b A (X n)).map t) (v061598 b A (X n)) +
            A.M.rel (v061598 b A (X n)) B) := by
          gcongr
          · exact w924590.w112482 _ _ _ _
          · exact w924590.w668624 _ _ _ _
      _ = A.M.rel B (v061598 b A (X n)) + A.M.rel (v061598 b A (X n)) B := by
          rw [A.M.w644840 (hX n), zero_add]
      _ ≤ u n := hle n
  exact A.M.strict (le_antisymm (ge_of_tendsto' hu hb) (by simp))

include b in
theorem w481825 {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => u n / (Fintype.card D : ℝ≥0∞)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.div_const hu (Or.inr (v010547 b))
  rwa [ENNReal.zero_div] at h

theorem w290742 : (w858694 b A).v875870 where
  up := by
    intro κ _ X hX w700477
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.up (fun n => v061598 b A (X n))
      (fun m n h => w025139.2 (hX h)) (w231318 X (fun _ => X 0) w700477)
    have hs : v240138 b A B := w426086 B X _ hBt fun n => le_of_eq (by rw [hB0 n, add_zero])
    refine ⟨w723553 B hs, fun n => ?_, ?_⟩
    · show rel b A (X n) (w723553 B hs) = 0
      refine w146734.2 ?_
      rw [w962786]; exact hB0 n
    · show Tendsto (fun n => rel b A (w723553 B hs) (X n)) atTop (𝓝 0)
      simp only [rel, w962786]
      exact w481825 (b := b) hBt
  down := by
    intro κ _ X hX w700477
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.down (fun n => v061598 b A (X n))
      (fun m n h => w025139.2 (hX h)) (w231318 (fun _ => X 0) X w700477)
    have hs : v240138 b A B := w426086 B X _ hBt fun n => le_of_eq (by rw [hB0 n, zero_add])
    refine ⟨w723553 B hs, fun n => ?_, ?_⟩
    · show rel b A (w723553 B hs) (X n) = 0
      refine w146734.2 ?_
      rw [w962786]; exact hB0 n
    · show Tendsto (fun n => rel b A (X n) (w723553 B hs)) atTop (𝓝 0)
      simp only [rel, w962786]
      exact w481825 (b := b) hBt

theorem w684742 : w788805 (w858694 b A) where
  strict h := w025139.1 (A.M.strict (w146734.1 h))
  complete := w290742
  fin := (ENNReal.div_lt_top (w322504.w306537 _ _) (v010547 b)).ne

variable (b A) in
def w223743 : w322504.{0} L := w322504.v376620 (w858694 b A) w684742

def w304594 (κ : Type) [Fintype κ] : BoundedLatticeHom ((w223743 b A).Sub κ) (A.M.Sub (κ × D)) where
  toFun := v061598 b A
  map_sup' := w250100
  map_inf' := w139095
  map_top' := w247498
  map_bot' := w922260

include b in
theorem w511437 : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem w074191 {κ : Type} [Fintype κ] (S : (w223743 b A).Sub κ) :
    w322504.w553964 (v061598 b A S) = Fintype.card D * w322504.w553964 S := by
  show (A.M.rel (v061598 b A S) ⊥).toReal = Fintype.card D *
    (A.M.rel (v061598 b A S) (v061598 b A ⊥) / (Fintype.card D : ℝ≥0∞)).toReal
  rw [w922260, ENNReal.toReal_div, ENNReal.toReal_natCast,
    mul_div_assoc', mul_div_cancel_left₀ _ (w511437 (b := b))]

theorem w125948 : (w223743 b A).v296260 = 1 := by
  have h := w074191 (⊤ : (w223743 b A).Sub Unit)
  have ht : v061598 b A (⊤ : (w223743 b A).Sub Unit) = ⊤ := w247498
  rw [ht, w322504.w038050, A.mass, Fintype.card_prod, Fintype.card_unit, one_mul] at h
  exact (mul_left_cancel₀ (w511437 (b := b)) h).symm

end w452763

end w883580.Field
