module
public import P.M87300

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v786994
open NumberField Module w351061 Filter

section Slow
variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private lemma w632237 (w513829 : Tendsto J U atTop) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U, C ≤ ε * J i := by
  filter_upwards [w513829.eventually_ge_atTop (C / ε)] with i hi
  calc C = ε * (C / ε) := by field_simp
    _ ≤ ε * J i := mul_le_mul_of_nonneg_left hi hε.le

private lemma w424240 (height : w339979) (w513829 : Tendsto J U atTop) (𝔸 : w946322 U J F) {x y : 𝔸.L}
    (hx : 𝔸.v665907 x) (hy : 𝔸.v665907 y) : 𝔸.v665907 (x + y) := by
  intro ε hε
  filter_upwards [hx (ε / 3) (by positivity), hy (ε / 3) (by positivity), 𝔸.val_add x y,
    w632237 w513829 1 (show 0 < ε / 3 by positivity)] with i h₁ h₂ h₃ h₄
  rw [h₃]
  have := ((height.1 (F i)).2.2 (𝔸.val i x) (𝔸.val i y)).2.1
  linarith

private lemma w430554 (height : w339979) (𝔸 : w946322 U J F) {x y : 𝔸.L}
    (hx : 𝔸.v665907 x) (hy : 𝔸.v665907 y) : 𝔸.v665907 (x * y) := by
  intro ε hε
  filter_upwards [hx (ε / 2) (by positivity), hy (ε / 2) (by positivity), 𝔸.val_mul x y]
    with i h₁ h₂ h₃
  rw [h₃]
  have := ((height.1 (F i)).2.2 (𝔸.val i x) (𝔸.val i y)).2.2.1
  linarith

private lemma w741719 (height : w339979) (value : w189488) (𝔸 : w946322 U J F) {x : 𝔸.L}
    (hx : 𝔸.v665907 x) : 𝔸.v665907 (-x) := by
  intro ε hε
  filter_upwards [hx ε hε, (value U J F 𝔸).2.1 x] with i h₁ h₂
  rw [h₂, ((height.1 (F i)).2.2 (𝔸.val i x) 0).2.2.2.1]
  exact h₁

private lemma w483240 (height : w339979) (value : w189488) (𝔸 : w946322 U J F) {x : 𝔸.L}
    (hx : 𝔸.v665907 x) : 𝔸.v665907 x⁻¹ := by
  intro ε hε
  filter_upwards [hx ε hε, (value U J F 𝔸).2.2.1 x] with i h₁ h₂
  rw [h₂, ((height.1 (F i)).2.2 (𝔸.val i x) 0).2.2.2.2]
  exact h₁

private lemma w765935 (height : w339979) (value : w189488) (w513829 : Tendsto J U atTop)
    (𝔸 : w946322 U J F) (q : ℚ) : 𝔸.v665907 (q : 𝔸.L) := by
  intro ε hε
  obtain ⟨C, hC⟩ := height.2 q
  filter_upwards [(value U J F 𝔸).1 q, w632237 w513829 C hε] with i h₁ h₂
  rw [h₁]
  exact (hC (F i)).trans h₂

end Slow

theorem w688298 : w968005 := by
  intro height value U J F _ _ 𝔸 w513829
  refine ⟨{ carrier := {x | 𝔸.v665907 x}
            mul_mem' := fun hx hy => w430554 height 𝔸 hx hy
            one_mem' := by simpa using w765935 height value w513829 𝔸 1
            add_mem' := fun hx hy => w424240 height w513829 𝔸 hx hy
            zero_mem' := by simpa using w765935 height value w513829 𝔸 0
            algebraMap_mem' := fun q => by
              rw [eq_ratCast (algebraMap ℚ 𝔸.L) q]
              exact w765935 height value w513829 𝔸 q
            inv_mem' := fun _ hx => w483240 height value 𝔸 hx }, fun _ => Iff.rfl⟩

end w439130.V.w564828.v786994
