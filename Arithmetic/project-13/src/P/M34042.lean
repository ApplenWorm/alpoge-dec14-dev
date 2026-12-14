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
variable {K : Type} [Field K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem w366606.w393560 (S : w366606 M) {m : ℕ} (hS : S.tow067741.w083006 m) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → w559729 M) (hy : ∀ v ∈ C, ∀ a, S.v240138 ((y (v343061 p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (v343061 p v) = ω v) (s : OnePoint (ZMod p)) :
    w926984 p (C.map (v343061 p)) (fun v => w v • S.w132972 v ⊞₂ y v) (v343061 p s) =
      w322081 C ω • S.w132972 (v343061 p (w827764 C ω s)) ⊞₂ w926984 p (C.map (v343061 p)) y (v343061 p s) :=
  w011453.w393560 p hS C hy hw s

omit [IsAlgClosed K] in
private theorem w349987 {O : ℕ → v885827 M} (hO : Tendsto (fun n => w322504.w553964 (O n)) atTop (𝓝 0)) {F : v885827 M → ℝ}
    (h₀ : ∀ O, 0 ≤ F O) (h : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ O, w322504.w553964 O ≤ δ → F O ≤ ε) :
    Tendsto (fun n => F (O n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (h₀ _), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, small⟩ := h (half_pos hε)
  exact (hO.eventually_le_const hδ).mono fun n hn => (small _ hn).trans_lt (half_lt_self hε)

theorem w366606.w133974 (S : w366606 M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → w559729 M) (hy : ∀ v ∈ C, ∀ a, S.v240138 ((y (v343061 p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (v343061 p v) = ω v) (s : OnePoint (ZMod p)) :
    w926984 p (C.map (v343061 p)) (fun v => w v • S.w132972 v ⊞₂ y v) (v343061 p s) =
      w322081 C ω • S.w132972 (v343061 p (w827764 C ω s)) ⊞₂ w926984 p (C.map (v343061 p)) y (v343061 p s) := by
  choose O m w050415 short h₁ h₂ using fun n : ℕ => S.w199600 (Nat.one_div_pos_of_nat (n := n))
  have hO : Tendsto (fun n => w322504.w553964 (O n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => w322504.w847496 _) short tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x, hx⟩ : ∃ x, x = w322081 C ω • S.w132972 (v343061 p (w827764 C ω s)) := ⟨_, rfl⟩
  have quot : ∀ n, w926984 p (C.map (v343061 p))
      (fun v => w346158 ⊤ (O n) le_top (w v • S.w132972 v) ⊞₂ w346158 ⊤ (O n) le_top (y v)) (v343061 p s) =
      w346158 ⊤ (O n) le_top x ⊞₂ w926984 p (C.map (v343061 p)) (fun v => w346158 ⊤ (O n) le_top (y v)) (v343061 p s) := fun n => by
    obtain ⟨S', bdd, w132972, keep⟩ := S.w306334 (w050415 n) (h₁ n) (h₂ n)
    simp only [hx, w627705, ← w132972]
    exact S'.w393560 p bdd C _ (fun v w573381 a => keep _ (hy v w573381 a)) ω w hw s
  rw [← hx]
  generalize C.map (v343061 (K := K) p) = N, v343061 (K := K) p s = t at quot ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = fun v => w v • S.w132972 v ⊞₂ y v := ⟨_, rfl⟩
  rw [← hz]
  have e₀ := w349987 hO (F := fun O => dist (w926984 p N z t) (x ⊞₂ w926984 p N y t) -
    dist (w346158 ⊤ O le_top (w926984 p N z t)) (w346158 ⊤ O le_top (x ⊞₂ w926984 p N y t)))
    (fun O => sub_nonneg.2 (w628005 _ _ _ _ _)) fun hε => by
      simpa only [sub_le_iff_le_add'] using w459292 _ _ hε
  have e₁ := w349987 hO (fun _ => dist_nonneg) (w737360 p N z t)
  have e₂ := tendsto_finsetSum N fun v _ =>
    w349987 hO (fun _ => dist_nonneg) (w501572 (w v • S.w132972 v) (y v))
  have e₃ := w349987 hO (fun _ => dist_nonneg) (w737360 p N y t)
  have e₄ := w349987 hO (fun _ => dist_nonneg) (w501572 x (w926984 p N y t))
  have all := (((e₀.add e₁).add e₂).add e₃).add e₄
  simp only [Finset.sum_const_zero, add_zero] at all
  refine dist_le_zero.1 (ge_of_tendsto' all fun n => ?_)
  have w994276 := w228926 p N (fun v => w346158 ⊤ (O n) le_top (z v))
    (fun v => w346158 ⊤ (O n) le_top (w v • S.w132972 v) ⊞₂ w346158 ⊤ (O n) le_top (y v)) t
  have box := w011453.w834225 (w346158 ⊤ (O n) le_top x) (w926984 p N (fun v => w346158 ⊤ (O n) le_top (y v)) t)
    (w346158 ⊤ (O n) le_top (w926984 p N y t))
  rw [quot] at w994276
  have t₁ := dist_triangle_left (w346158 ⊤ (O n) le_top (w926984 p N z t)) (w346158 ⊤ (O n) le_top (x ⊞₂ w926984 p N y t))
    (w926984 p N (fun v => w346158 ⊤ (O n) le_top (z v)) t)
  have t₂ := dist_triangle_right (w926984 p N (fun v => w346158 ⊤ (O n) le_top (z v)) t)
    (w346158 ⊤ (O n) le_top (x ⊞₂ w926984 p N y t)) (w346158 ⊤ (O n) le_top x ⊞₂ w346158 ⊤ (O n) le_top (w926984 p N y t))
  have t₃ := dist_triangle (w926984 p N (fun v => w346158 ⊤ (O n) le_top (z v)) t)
    (w346158 ⊤ (O n) le_top x ⊞₂ w926984 p N (fun v => w346158 ⊤ (O n) le_top (y v)) t)
    (w346158 ⊤ (O n) le_top x ⊞₂ w346158 ⊤ (O n) le_top (w926984 p N y t))
  subst hz
  linarith
end w357961.w080701
