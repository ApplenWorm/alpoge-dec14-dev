module

public import P.M10674

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w903466
variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {n n' x y z : X}

private theorem w938123 (z x y : X) : w530770 x z + w530770 y z ≤ w530770 (x ⊞₂ y) z := by
  simpa only [w044525 _ z] using w903466.w828581 z x y

private theorem w575409 {x y : X} (h : w225675 x ^ 2 = w225675 y ^ 2) : w225675 x = w225675 y :=
  (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 h

theorem w098175 (h : n ⊞₂ n' = 0) :
    w225675 n' = w225675 n ∧ w530770 n n' = -w225675 n ^ 2 ∧ dist n n' = 2 * w225675 n := by
  have h1 : w225675 n' = w225675 n := by rw [← w809199 n n', h]; rfl
  have h2 : w530770 n n' = -w225675 n ^ 2 := by
    have e := w909958 n n'
    norm_num [h, h1] at e; linarith
  refine ⟨h1, h2, (pow_left_inj₀ dist_nonneg (by linarith [w603083 n]) two_ne_zero).1 ?_⟩
  rw [v758105, h1, h2]; ring

theorem w097547 (h : w225675 n' = w225675 n) (h' : w530770 n n' ≤ -w225675 n ^ 2) : n ⊞₂ n' = 0 := by
  refine (w966426 (w := 0) (by simp [w603083]) ?_).symm
  rw [w468558, w468558, w909958, h]; linarith

theorem w586972 (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by
  rw [← w658576, h, v171606]

theorem w677269 (h : n ⊞₂ n' = 0) (z : X) : w530770 z n + w530770 z n' ≤ 0 := by
  simpa [h] using w903466.w828581 z n n'

theorem w478944.symm (h : w478944 n n' z) : w478944 n' n z := (add_comm _ _).trans h

theorem w858241 (n n' : X) : w478944 n n' 0 := by simp [w478944]

theorem w216329 (h : n ⊞₂ n' = 0) : w478944 n n' n := by
  simp [w478944, w206583, (w098175 h).2.1]

theorem w478944.smul (hz : w478944 n n' z) (a : ℝ≥0) : w478944 n n' (a • z) := by
  simp_all [w478944, w126598, ← mul_add]

theorem w478944.v391426 (hz : w478944 n n' z) (a : ℝ≥0) : w478944 (a • n) (a • n') z := by
  simp_all [w478944, w659468, ← mul_add]

theorem w478944.box (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (hy : w478944 n n' y) : w478944 n n' (x ⊞₂ y) := by
  unfold w478944 at *
  linarith [w938123 n x y, w938123 n' x y, w677269 h (x ⊞₂ y)]

theorem w064423 (n n' : X) : IsClosed {z | w478944 n n' z} :=
  isClosed_eq ((w491093.comp (.prodMk_left n)).add (w491093.comp (.prodMk_left n')))
    continuous_const

theorem w076971 (h : n ⊞₂ n' = 0) : v767560.w248633 {z | w478944 n n' z} :=
  ⟨w064423 n n',
    w051577 (fun a _ hz => w478944.smul hz a) (fun _ hx _ hy => w478944.box h hx hy),
    ⟨0, w858241 n n'⟩⟩

theorem w478944.w772878 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (hy : w478944 n n' y) :
    w530770 n (x ⊞₂ y) = w530770 n x + w530770 n y := by
  have w606021 := hx.box h hy
  unfold w478944 at *
  rw [w044525 n (x ⊞₂ y), w044525 n x, w044525 n y]
  linarith [w938123 n x y, w938123 n' x y]

theorem w478944.v193183 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  have h' : n' ⊞₂ n = 0 := w661912 n n' ▸ h
  obtain ⟨w254702, hnn, -⟩ := w098175 h
  have e := w478944.w772878 h' hx.symm (w216329 h).symm
  unfold w478944 at hx
  have sq : w225675 (x ⊞₂ n ⊞₂ n') ^ 2 = w225675 x ^ 2 := by
    rw [w909958, w909958, w254702]; linarith [w044525 (x ⊞₂ n) n', w044525 n' x, w044525 n' n]
  refine (w966426 (w575409 sq).ge ?_).symm
  rw [sq]; linarith [w903466.w828581 x x n, w206583 x]

theorem w478944.w828581 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (hz : w478944 n n' z) :
    w530770 z (x ⊞₂ n) = w530770 z x + w530770 z n := by
  have c := w903466.w828581 z (x ⊞₂ n) n'
  rw [hx.v193183 h] at c
  unfold w478944 at hz
  linarith [w903466.w828581 z x n]

theorem w478944.w933315 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (hy : w478944 n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  refine le_antisymm (by simpa using w903466.w933315 x n y n) ?_
  simpa [hx.v193183 h, hy.v193183 h] using w903466.w933315 (x ⊞₂ n) n' (y ⊞₂ n) n'

theorem w478944.v084743 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (hy : w478944 n n' y) :
    x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have e1 := w478944.w772878 h hx hy
  have e2 := w478944.w828581 h hy hx
  have := w909958 (x ⊞₂ y) n
  have := w909958 x y
  have := w044525 (x ⊞₂ y) n
  have := w044525 n x
  have := w044525 n y
  have sq : w225675 (x ⊞₂ y ⊞₂ n) ^ 2 = w225675 (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    linarith [w909958 x (y ⊞₂ n), w909958 y n]
  refine w966426 (w575409 sq).le ?_
  rw [← sq]
  linarith [w044525 (x ⊞₂ y ⊞₂ n) x, w903466.w828581 x (x ⊞₂ y) n, w903466.w828581 x x y, w206583 x,
    w044525 (x ⊞₂ y ⊞₂ n) (y ⊞₂ n), w903466.w828581 (y ⊞₂ n) (x ⊞₂ y) n, w903466.w828581 (y ⊞₂ n) x y,
    w044525 (y ⊞₂ n) x, w044525 (y ⊞₂ n) y, w903466.w828581 y y n, w206583 y,
    w044525 (y ⊞₂ n) n, w903466.w828581 n y n, w206583 n]

theorem w478944.w920465 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have hb := w586972 h b
  have hxb : w478944 (b • n) (b • n') x := hx.v391426 b
  have hab : w478944 (b • n) (b • n') (a • n) := ((w216329 h).smul a).v391426 b
  have first : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [hxb.v084743 hb hab, w224828]
  exact ⟨first, first ▸ (hxb.box hb hab).v193183 hb⟩

theorem w710409 {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : w478944 n n' m)
    (h₂ : w478944 n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, w478944 n n' z → w478944 m m' z → w478944 (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := w661912 n n' ▸ h
  have hn := w216329 h
  obtain ⟨nn, w263555, -⟩ := w098175 h
  obtain ⟨mm, w842535, -⟩ := w098175 hm
  have k : w530770 n m + w530770 n m' = 0 := by rw [← w478944.w772878 h h₁ h₂, hm, w087532]
  have e₁ : w530770 m n + w530770 m n' = 0 := h₁
  have e₂ : w530770 m' n + w530770 m' n' = 0 := h₂
  have sq : w225675 (m' ⊞₂ n') ^ 2 = w225675 (m ⊞₂ n) ^ 2 := by
    rw [w909958, w909958, nn, mm]; linarith [w044525 m' n, w044525 n m]
  have f1 := w478944.w828581 h h₁ h₂
  have f2 := w478944.w828581 h' h₂.symm (h₁.box h hn).symm
  have w207706 := w478944.w772878 h' h₁.symm hn.symm
  refine ⟨w097547 (w575409 sq) ?_, ?_⟩
  · linarith [w909958 m n, w044525 (m ⊞₂ n) m', w044525 (m ⊞₂ n) n', w044525 m' m,
      w044525 n' n, w044525 n' m, w044525 n m, w044525 n m']
  · intro z hz hz'
    rw [w478944, w478944.w828581 h h₁ hz, w478944.w828581 h' h₂.symm hz.symm]
    unfold w478944 at hz hz'
    linarith
end w903466

end w357961
