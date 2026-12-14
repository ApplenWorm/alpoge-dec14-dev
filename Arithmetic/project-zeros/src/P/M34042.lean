module

public import P.M89266
public import P.M90152
public import P.M83911
import P.M04596

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492 Matrix
variable {K : Type} [Field K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem w366606.w393560 (S : w366606 M) {m : ℕ} (hS : S.tow067741.w083006 m)
    (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → w559729 M) (hy : ∀ v ∈ C, ∀ a, S.v240138 ((y (v343061 p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (v343061 p v) = ω v)
    (s : OnePoint (ZMod p)) :
    w926984 p (C.map (v343061 p)) (fun v => w v • S.w132972 v ⊞₂ y v) (v343061 p s) =
      w322081 C ω • S.w132972 (v343061 p (w827764 C ω s)) ⊞₂ w926984 p (C.map (v343061 p)) y (v343061 p s) :=
  w011453.w393560 p hS C hy hw s

theorem w366606.w133974 (S : w366606 M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → w559729 M) (hy : ∀ v ∈ C, ∀ a, S.v240138 ((y (v343061 p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (v343061 p v) = ω v)
    (s : OnePoint (ZMod p)) :
    w926984 p (C.map (v343061 p)) (fun v => w v • S.w132972 v ⊞₂ y v) (v343061 p s) =
      w322081 C ω • S.w132972 (v343061 p (w827764 C ω s)) ⊞₂ w926984 p (C.map (v343061 p)) y (v343061 p s) := by
  set N : Finset (OnePoint K) := C.map (v343061 p) with hN
  set D := w322081 C ω • S.w132972 (v343061 p (w827764 C ω s)) with hD
  set X := w926984 p N (fun v => w v • S.w132972 v ⊞₂ y v) (v343061 p s)
  set H := w926984 p N y (v343061 p s)
  choose O n w006465 short w112245 hlt using fun k : ℕ => S.w199600 (Nat.one_div_pos_of_nat (n := k))
  choose S' bdd w066838 st' using fun k => S.w306334 (w006465 k) (w112245 k) (hlt k)
  have lim : Tendsto (fun k => w322504.w553964 (O k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => w322504.w847496 _) short tendsto_one_div_add_atTop_nhds_zero_nat
  have ev : ∀ {P : v885827 M → Prop}, (∃ δ > 0, ∀ O, w322504.w553964 O ≤ δ → P O) → ∀ᶠ k in atTop, P (O k) :=
    fun ⟨δ, hδ, h⟩ => (lim.eventually (Iic_mem_nhds hδ)).mono fun k hk => h _ hk
  have key : ∀ η > 0, dist X (D ⊞₂ H) ≤ (N.card + 4) * η := by
    intro η hη
    obtain ⟨k, h₁, h₂, h₃, h₄, h₅⟩ := (ev (w459292 X (D ⊞₂ H) hη) |>.and <|
      ev (w737360 p N (fun v => w v • S.w132972 v ⊞₂ y v) (v343061 p s) hη) |>.and <|
      ev (w737360 p N y (v343061 p s) hη) |>.and <| ev (w501572 D H hη) |>.and <|
      N.eventually_all.2 fun v _ => ev (w501572 (w v • S.w132972 v) (y v) hη)).exists
    have exact := (S' k).w393560 p (bdd k) C (fun v => w346158 ⊤ (O k) le_top (y v))
      (fun v w573381 a => st' k _ (hy v w573381 a)) ω w hw s
    simp only [w066838, ← w627705, ← hN, ← hD] at exact
    have h₆ := (w228926 p N (fun v => w346158 ⊤ (O k) le_top (w v • S.w132972 v ⊞₂ y v)) _ (v343061 p s)).trans
      (Finset.sum_le_card_nsmul N _ _ h₅)
    rw [exact, nsmul_eq_mul] at h₆
    have h₇ := (w011453.w834225 (w346158 ⊤ (O k) le_top D) _ _).trans h₃
    rw [dist_comm] at h₂ h₄
    linarith [(dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add h₂ h₆)
      ((dist_triangle _ _ _).trans (add_le_add h₇ h₄)))]
  have h4 : (0 : ℝ) < N.card + 4 := by positivity
  exact eq_of_forall_dist_le fun ε hε => (key _ (div_pos hε h4)).trans_eq (mul_div_cancel₀ ε h4.ne')

end w357961.w080701
