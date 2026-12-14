module
public import P.M85044
public import P.M29869
public import P.M55225
public import P.M92383
public import P.M71051
public import P.M06049
public import P.M82175

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field.w696189
open w357961 w903466 v767560

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

def w128037 (c : ℝ) {k : ℕ} (E : h.w555175 k) (Hp : ℕ) : ℝ :=
  c * ((E.w492462 : ℝ) + 1) * (∑ v, h.v319926 (E.z v) +
    ((E.w492462 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)) + ((E.w492462 : ℝ) + 1) * Real.log Hp)

theorem w625508 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.w555175 k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → v921748 L → ℝ, ∀ j < 2 * E.w492462, (∀ q, 0 ≤ ε j q) ∧
      (∀ s : Finset (v921748 L), ∑ q ∈ s, ε j q * h.w866283 q ≤ w128037 h c E Hp) ∧
      -h.w445346 ((E.v565840.v892529 ((p.1 : L), (p.2 : L))).step (E.w492462 - j)) ≤ w128037 h c E Hp ∧
      ∀ (q : v921748 L) (E' : w904492.v999155 (h.A.res q.1.P).M k), E.w540751 q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        w919496.v560712 ((h.res q).red ((E.v565840.v892529 ((p.1 : L), (p.2 : L))).step (E.w492462 - j)))
          ((E'.v565840.v892529 (q.1.ι p.1, q.1.ι p.2)).step (E.w492462 - j)) ≤ ε j q := by
  obtain ⟨c1, hc1, H1⟩ := w098341.w773698 h
  obtain ⟨c2, w009678, H2⟩ := w098341.w302306 h
  obtain ⟨w915672, hc3, w478572⟩ := w098341.w149857 h
  obtain ⟨w905775, w148024, w836303⟩ := w098341.w374966 h
  obtain ⟨w383179, w377287, w678560⟩ := w098341.w595755 h
  have hm : (0 : ℝ) ≤ 2 * max 1 c1 := by positivity
  refine ⟨2 * max 1 c1 + c2 + w915672 + w905775 + w383179, by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  obtain ⟨ε, hε⟩ := w678560 E p Hp hp hHp hp1 hp2
  refine ⟨fun j q => ε (j + 1) q, fun j hj => ?_⟩
  have he1 : 1 ≤ j + 1 := by omega
  have w441559 : j + 1 ≤ 2 * E.w492462 := by omega
  obtain ⟨hε0, w335074, w714305⟩ := hε (j + 1) he1 w441559
  have hq : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have a1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have a2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    ext
    · exact_mod_cast a1
    · exact_mod_cast a2
  have w424931 := w098341.w111440 E.tov999155 hq j
  have hlb : ∀ c, w128037 h c E Hp = w098341.w877549 h c E Hp := fun _ => rfl
  refine ⟨hε0, fun s => ?_, ?_, ?_⟩
  · rw [hlb]
    refine (w335074 s).trans (w098341.w258755 h ?_ E hHp)
    linarith
  · rw [w424931, hlb]
    have g1 := H1 E (j + 1) he1 w441559
    have g2 := H2 E (j + 1) he1 w441559
    have w731638 := w478572 E (j + 1) he1 w441559
    have w969539 := w836303 E p Hp hp hHp hp1 hp2 (j + 1) he1 w441559
    have w583709 := w098341.w065632 h w009678 E hHp
    have w462446 := w098341.w065632 h hc3 E hHp
    have w747348 := w098341.w602961 h (c := c1) E hHp
    have w181890 : (0 : ℝ) ≤ 2 * (E.w492462 : ℝ) + 1 := by positivity
    have w457809 : (2 * (E.w492462 : ℝ) + 1) * -h.w445346 (E.w915440 (j + 1)) ≤ (2 * (E.w492462 : ℝ) + 1) * w098341.w102631 h c1 E :=
      mul_le_mul_of_nonneg_left g1 w181890
    have hsum : w098341.w877549 h (2 * max 1 c1) E Hp + w098341.w877549 h c2 E Hp + w098341.w877549 h w915672 E Hp +
        w098341.w877549 h w905775 E Hp + w098341.w877549 h w383179 E Hp =
        w098341.w877549 h (2 * max 1 c1 + c2 + w915672 + w905775 + w383179) E Hp := by
      simp only [w098341.w468070]
    have w623347 : 0 ≤ w098341.w877549 h w383179 E Hp := by
      rw [w098341.w974301]
      have := w098341.w581538 h E hHp
      have : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
      positivity
    linarith
  · intro q E' hE hq'
    have w266118 : E'.w492462 = E.w492462 := by
      unfold w904492.v999155.w492462
      rw [hE.2.2]
    have w146890 := w098341.w111440 E' hq' j
    rw [w266118] at w146890
    rw [w424931, w146890]
    exact w714305 q E' hE hq'

end w883580.Field.w696189
