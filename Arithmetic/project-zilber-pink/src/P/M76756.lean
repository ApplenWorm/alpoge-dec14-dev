module
public import P.M59369
public import P.M37276
public import P.M15416

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense]

def w651981 (G : Subgroup w328301) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : w250134 p W.M) (z : W.M.F) : ℝ :=
  𝔼 g : G, w628217.v748064 (v343061 (K := w702044 p) p s) (t • ((g : w328301) • z)) w

def w933820 (I₀ : Finset v642603) (G : Subgroup w328301) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : w250134 p W.M)
    (θ : ℝ≥0) (u : W.M.F) : ℝ :=
  𝔼 g : G, w628217.v748064 (v343061 (K := w702044 p) p s) (t • (u ⊞₂ θ • ((g : w328301) • w457746 W I₀))) w

variable {I₀ : Finset v642603} {G : Subgroup w328301} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : w250134 p W.M}

theorem w576881 : w496661 (w651981 G s t w) := by
  intro x y τ hτ
  unfold w651981
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun g _ => ?_
  have hc := w628217.w508263 w (v343061 (K := w702044 p) p s) (t • ((g : w328301) • x)) (t • ((g : w328301) • y)) τ hτ
  rw [v767560.w773943 (g : w328301) x y hτ, w903466.w773943 t _ _ hτ]
  exact hc

theorem w571782 {g : w328301} (hg : g ∈ G) (z : W.M.F) : w651981 G s t w (g • z) = w651981 G s t w z := by
  unfold w651981
  simp_rw [smul_smul]
  refine Fintype.expect_equiv (Equiv.mulRight ⟨g, hg⟩) _ _ fun h => ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul]

theorem w608434 (z z' : W.M.F) :
    w651981 G s t w z - w651981 G s t w z' ≤ t * w225675 w * dist z z' := by
  unfold w651981
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * w225675 w * dist z z' : ℝ) := Finset.expect_le_expect fun g _ => by
        have h := w628217.w887848 w (v343061 (K := w702044 p) p s) (t • ((g : w328301) • z)) (t • ((g : w328301) • z'))
        rw [w903466.v039638, _root_.dist_smul] at h
        calc _ ≤ (t : ℝ) * dist z z' * w225675 w := h
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

theorem w058867 (z : W.M.F) : w651981 G s t w z ≤ w651981 G s t w (Lift.w123375 G z) := by
  haveI : Nonempty W.M.F := ⟨0⟩
  haveI : IsIsometricSMul G W.M.F := ⟨fun g => isometry_smul W.M.F (g : w328301)⟩
  have hlip : LipschitzWith (t * (w225675 w).toNNReal) (w651981 G s t w) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have h1 := w608434 (G := G) (s := s) (t := t) (w := w) a b
    have h2 := w608434 (G := G) (s := s) (t := t) (w := w) b a
    rw [dist_comm b a] at h2
    rw [Real.dist_eq, abs_sub_le_iff]
    push_cast
    rw [Real.coe_toNNReal _ (w903466.w603083 w)]
    exact ⟨h1, h2⟩
  have hK : w248633 {y : W.M.F | w651981 G s t w z ≤ w651981 G s t w y} := by
    refine ⟨isClosed_le continuous_const hlip.continuous, fun x hx y hy τ hτ => ?_,
      ⟨z, show w651981 G s t w z ≤ w651981 G s t w z from le_rfl⟩⟩
    have hc := w576881 (G := G) (s := s) (t := t) (w := w) x y τ hτ
    have ha := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hx) (sub_nonneg.2 hτ.2)
    have hb := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hy) hτ.1
    show w651981 G s t w z ≤ _
    nlinarith
  have h0 : ∀ i ∈ (Finset.univ : Finset G), (0 : ℝ) ≤ 1 / Fintype.card G := fun _ _ => by positivity
  have h1 : ∑ _i ∈ (Finset.univ : Finset G), (1 / Fintype.card G : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hm := v767560.w273300 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g : G => g • z) h0 h1 hK
    fun g _ => by
      show w651981 G s t w z ≤ w651981 G s t w ((g : w328301) • z)
      rw [w571782 g.2]
  rw [v767560.w304316] at hm
  have hfix : MulAction.fixedPoints G W.M.F = {y | ∀ g ∈ G, g • y = y} := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  rw [hfix] at hm
  exact hm

theorem w356782 (θ : ℝ≥0) (u u' : W.M.F) :
    w933820 I₀ G s t w θ u - w933820 I₀ G s t w θ u' ≤ t * w225675 w * dist u u' := by
  unfold w933820
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * w225675 w * dist u u' : ℝ) := Finset.expect_le_expect fun g _ => by
        set a := θ • ((g : w328301) • w457746 W I₀)
        have h := w628217.w887848 w (v343061 (K := w702044 p) p s) (t • (u ⊞₂ a)) (t • (u' ⊞₂ a))
        rw [w903466.v039638] at h
        have h2 := w903466.w933315 u a u' a
        rw [dist_self, add_zero] at h2
        calc _ ≤ (t : ℝ) * dist (u ⊞₂ a) (u' ⊞₂ a) * w225675 w := h
          _ ≤ (t : ℝ) * dist u u' * w225675 w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 t.2) (w903466.w603083 w)
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

theorem w661448 (hG : ∀ g ∈ G, w205776 g (w886509 I₀) = w886509 I₀) {u : W.M.F} (hu : v050344 (w886509 I₀) u) (θ : ℝ≥0) :
    w933820 I₀ G s t w θ u = w651981 G s t w (u ⊞₂ θ • w457746 W I₀) := by
  unfold w933820 w651981
  refine Finset.expect_congr rfl fun g _ => ?_
  rw [w831633 (hG g g.2) hu θ]

end w883580
