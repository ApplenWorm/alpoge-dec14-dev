import P.M62199
import P.M27690

set_option autoImplicit false
noncomputable section
namespace w675311.w776185
open MeasureTheory

theorem w360033.v122109 (c₀ : v285448) {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : w451715 n V}
    {Z : w990568 n} (K : v827334 G Z) {c : w289150 n Z.M} {A : Set (E n)} {χ κ : E n → ℝ} {ε : ℝ} (w942729 : w091285 c) (sub : A ⊆ c.target)
    (t : v359570 A χ) (hκ : w163219 κ) (ε0 : 0 < ε) : ∃ (T : E n → K.S →L[ℂ] V) (C D : ℝ), 0 ≤ C ∧ 0 ≤ D ∧
      (∀ u y y', ‖T y u - T y' u‖ ≤ C * ‖u‖ * dist y y') ∧ ∀ u (B : ℝ), 0 ≤ B → (∀ y ∈ A, ‖T y u‖ ≤ B) →
        ∃ s, K.ι s = w238708 G c (fun y => χ y • 1) (w228493 κ ε) (fun y => χ y • 1) (K.ι u) ∧ ‖s‖ ≤ D * B := by
  obtain ⟨-, -, r1, r2⟩ := c₀.D2 n V G Z
  obtain ⟨C₁, p₁, h₁⟩ := (c₀.w119529 n V G Z K).2.2.1 c A w942729 t.1 sub
  obtain ⟨C₂, h₂⟩ := (c₀.E6 n V G κ hκ).2 ε ε0
  obtain ⟨_, h₃⟩ := c₀.w248003.2 n V G κ hκ
  obtain ⟨M, hM⟩ := t.1.exists_bound_of_continuousOn t.2.1.continuous.continuousOn
  have d := fun u => fun y hy => ((r1 _ ((K.range _).1 ⟨u, rfl⟩)).2 c w942729 y hy).1
  have w589363 : ∀ u, v359570 A fun y => χ y • G.rep (K.ι u) c y := fun u =>
    (c₀.w799655.2 n V A c.target _ t.1 c.open_target sub fun y hy => (d u y hy).contDiffWithinAt).2 ℝ V
      (ContinuousLinearMap.lsmul ℝ ℝ) χ t
  have w384715 : ∀ u, C₂ * w079641 (fun y => χ y • G.rep (K.ι u) c y) ≤ |C₂| * Real.sqrt (M ^ 2 * C₁) * ‖u‖ := fun u => by
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) (w360033.v036057 t.1 t.2.2 hM (fun y hy => (d u y (sub hy)).continuousAt.norm.continuousWithinAt)
      (fun _ _ => le_rfl) p₁ (norm_nonneg u) (h₁ u).1) (Real.sqrt_nonneg _) (abs_nonneg _)
  choose T hT using fun y => w360033.w310048 (fun u => w228493 κ ε (fun y => χ y • G.rep (K.ι u) c y) y) (fun a u u' => by
    refine Eq.trans (congrArg (w228493 κ ε · y) (funext fun z => ?_))
      (congrFun ((h₃ ε ε0 A _ (w589363 u)).2.2.2.2.2.2.2 A _ a (w589363 u')).1 y)
    simp only [w451715.rep, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (χ z) a])
    fun u => ((h₂ A _ (w589363 u)).2 y).1.trans (w384715 u)
  refine ⟨T, _, C₁ * Real.sqrt (M ^ 2 * volume.real A), mul_nonneg (abs_nonneg C₂) (Real.sqrt_nonneg (M ^ 2 * C₁)),
    mul_nonneg p₁ (Real.sqrt_nonneg _), fun u y y' => ?_, fun u B w858269 hB => ?_⟩
  · rw [hT, hT]
    exact w360033.w994276 (h₃ ε ε0 A _ (w589363 u)).1.2.1 (fun z => ((h₂ A _ (w589363 u)).2 z).2.trans (w384715 u)) y y'
  · have tg : v359570 A fun y => χ y • w228493 κ ε (fun y => χ y • G.rep (K.ι u) c y) y :=
      ⟨t.1, t.2.1.smul (h₃ ε ε0 A _ (w589363 u)).1.2.1, fun y hy => by simp only [t.2.2 y hy, zero_smul]⟩
    obtain ⟨s, hs⟩ := (K.range _).2 (r2 c A _ w942729 sub tg).1
    refine ⟨s, hs, ((h₁ s).2 _ tg hs).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (w360033.v036057 t.1 t.2.2 hM continuousOn_const (fun y hy => (congrArg norm (hT y u)).ge.trans (hB y hy))
      measureReal_nonneg w858269 (w360033.w220534 A B)) p₁

theorem w545190 : v285448 → w421123 := by
  intro c₀ n V _ _ _ G Z K m c A χ κ J hp hκ w513829 k δ δ0
  choose T C D C0 w109557 w994276 h using fun l => w360033.v122109 c₀ K ((c₀.D1 n Z).1 _ (hp.w499379 l)).1 (hp.sub l) (hp.test l) hκ
    (Nat.one_div_pos_of_nat (n := k))
  refine w360033.w917848 (fun l => (hp.test l).1) T C0 w994276 (p := fun u => ‖J k u‖) (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => w109557 l)
    (fun u B w858269 hB => ?_) δ0
  choose s hs b using fun l => h l u B w858269 (hB l)
  have e : J k u = ∑ l, s l := K.inj (by rw [w513829, map_sum]; exact Finset.sum_congr rfl fun l _ => (hs l).symm)
  rw [e, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun l _ => b l

end w675311.w776185
