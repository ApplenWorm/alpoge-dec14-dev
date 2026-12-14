module

public import P.M21999
import P.M35907
import P.M96634

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : w322504.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.v296260 = 1) (w573381 : w803745 v)
include hm w573381
theorem w237225 (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    w083718 v (fun i => z ⊞₂ y i) β ≤ w083718 v y β + Fintype.card ρ * z.v463997 := by
  rw [w076941 hm w573381, w076941 hm w573381, ← w331419.w476205, add_comm, ← w560912.w115079]
  exact w560912.w661957 (w331419.w367690 w573381 z y β)
theorem w715094 {M' : w322504.{u} K} (d : w322504.w976979 M M') (y : κ → M.F) (β : κ → ℝ) :
    w083718 v (fun i => d.w392085 (y i)) β ≤ w083718 v y β :=
  integral_mono (w356496 (d.v296260.trans hm) w573381 _ β) (w356496 hm w573381 y β)
    fun _ => sub_le_sub_right (w331419.w600661 d _) _
theorem w795463 {z : M.F} (hz : z.v463997 = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => w083718 v (fun i => ϱ • z ⊞₂ y i) β := by
  intro ϱ w457498 h
  obtain ⟨η, rfl⟩ := exists_add_of_le h
  have split : ∀ i, (ϱ + η) • z ⊞₂ y i = η • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [w661912, ← w560912.w669387, w661912, w661912 (y i)]
  simp only [split]
  simpa [w560912.w064075, hz] using w237225 hm w573381 (η • z) (fun i => ϱ • z ⊞₂ y i) β
private theorem w266087 {z : M.F} (hz : z.v463997 = 0) (C : M.w392143)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    w083718 v (fun i => C.w267956 (ϱ • z ⊞₂ y i)) β ≤ w083718 v (fun i => C.w267956 (y i)) β := by
  have w403448 : ∀ x, w530770 (C.w954380.w392085 z) (C.w954380.w392085 x) = w530770 z x := fun x => C.w609940 hC (by
    rw [w530770, w809199, w909958, w206583]
    ring)
  have box : ∀ i, C.w267956 (ϱ • z ⊞₂ y i) = C.w954380.w392085 (ϱ • z) ⊞₂ C.w267956 (y i) := fun i =>
    C.w954380.w939713 (by rw [C.w954380.w547964, w126598, w126598, w403448])
  simp only [box]
  simpa [C.w954380.w011751, w560912.w064075, hz] using
    w237225 (C.w954380.v296260.trans hm) w573381 (C.w954380.w392085 (ϱ • z)) (fun i => C.w267956 (y i)) β
private theorem w030487 {z : M.F} (hz : z.v463997 = 0) (w173738 : ∀ a, z.v008408 {a} = 0) (C : M.w392143)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) {y : κ → M.F} {ξ : ℝ≥0} (hy : ∀ i, (y i).v804745 ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ϱ : ℝ≥0 in atTop, w083718 v (fun i => ϱ • z ⊞₂ y i) 0 ≤ w083718 v (fun i => C.w267956 (y i)) 0 + ε := by
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a by
    simpa only [exists_or, exists_const] using hC j
  filter_upwards [(w331419.w117896 (κ := κ) (g := g) (ξ := ξ) C w173738).eventually_lt_const hε, eventually_ne_atTop 0]
    with ϱ small w041845
  linarith [w331419.w719620 C hg hy w041845 hm w573381 ξ.2, w266087 hm w573381 hz C hC y 0 ϱ]
theorem w763052 {z : M.F} (hz : z.v463997 = 0) (w173738 : ∀ a, z.v008408 {a} = 0) (C : M.w392143)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      w083718 v (fun i => ϱ • z ⊞₂ y i) β ≤ w083718 v (fun i => C.w267956 (y i)) β + ε := by
  intro ε hε
  let x : κ → M.F := fun i => (y i).v933416 (β i)
  have clip : Tendsto (fun n : ℕ => ∑ i, dist (x i) ((x i).v311397 n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => w560912.w829514 (x i)
  obtain ⟨n, hn⟩ := (clip.eventually_lt_const (show 0 < ε / 3 by positivity)).exists
  have hm' : C.w779923.v296260 = 1 := C.w954380.v296260.trans hm
  have w210788 : w083718 v (fun i => C.w267956 ((x i).v311397 n)) 0 - w083718 v (fun i => C.w267956 (x i)) 0 ≤
      ∑ i, dist (x i) ((x i).v311397 n) := by
    refine (le_abs_self _).trans ((w292165 hm' w573381 _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa [w322504.w392143.w768032, dist_comm] using C.w954380.w178083.dist_le_mul (x i) ((x i).v311397 n)
  filter_upwards [w030487 hm w573381 hz w173738 C hC (fun i => w560912.w750666 (x i) n)
    (show 0 < ε / 3 by positivity)] with ϱ bounded
  have w305471 : w083718 v (fun i => ϱ • z ⊞₂ x i) 0 - w083718 v (fun i => ϱ • z ⊞₂ (x i).v311397 n) 0 ≤
      ∑ i, dist (x i) ((x i).v311397 n) := by
    refine (le_abs_self _).trans ((w292165 hm w573381 _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa using w933315 (ϱ • z) (x i) (ϱ • z) ((x i).v311397 n)
  have raise : w083718 v (fun i => ϱ • z ⊞₂ y i) β = w083718 v (fun i => ϱ • z ⊞₂ x i) 0 := by
    simp only [w754730 hm w573381 _ β, x, w661912 (ϱ • z), w560912.w861523]
  have w870587 : w083718 v (fun i => C.w267956 (y i)) β = w083718 v (fun i => C.w267956 (x i)) 0 := w754730 hm' w573381 _ β
  linarith
end

end w357961
