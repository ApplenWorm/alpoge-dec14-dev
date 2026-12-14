import P.M75123
import P.M77788
import P.M60101
import P.M08817
import P.M83589
import P.M58586
import P.M80057
import P.M44786

noncomputable section
namespace w439130.w197636
open NumberField Module w439130.V.w618655 w439130.v875870

def w438402 {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ} (𝒜 : V.v420879 q s) (D : V.v211053)
    (f : Fin (q + 1) → V.K) (l : V.w793149) (M N : ℕ+) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F) (i : Fin (q + 1)),
    P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.v843634 → (∀ j, w.norm (P.v080867 (𝒜.t i j)) ≤ w.bound M) →
      |l F P w + Real.log (w.norm (P.v080867 (f i)))| ≤ Real.log (w.bound N)

def w726007 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (q s : ℕ) (𝒜 : V.v420879 q s) (D : V.v211053)
    (f : Fin (q + 1) → V.K) (l : V.w793149) (M : ℕ+), D.w722998 l → (∀ i, D.w660656 (𝒜.U i) (f i)) →
      ∃ N, ∀ N', w438402 𝒜 D f l M (N * N')

def w534514 (G : ℕ → ℕ) (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : w667230 k) (q s : ℕ) (𝒜 : V.v420879 q s) (K D A : V.v211053)
    (φ : V.K) (κ h a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.v074912 g →
    K.w943873 (φ • w667230.v633096 𝒜.τ) → w854558 g 𝒜.τ φ → (∀ i, 𝒜.w148481 g K i (κ i)) →
    D.w417471 → (∀ i, 𝒜.w148481 g D i (h i)) →
    A.w206788 m σ → m ≤ g → (∀ l, w854558 g 𝒜.τ (σ l)) → (∀ i, 𝒜.w148481 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    P.pt ∉ K.v843634 → P.pt ∉ D.v843634 → P.pt ∉ A.v843634 →
    w536890 (G g) (P.v080867 ∘ 𝒜.τ) ∨ w536890 (e g j (finrank ℚ F)) (P.v080867 ∘ 𝒜.τ) ∨
    ∀ (w988597 w627752 w053395 : V.w793149) (S : Finset (w877358 k)) (N R : ℕ+), w438402 𝒜 K κ w988597 (v038148 (G g)) N →
      w438402 𝒜 D h w627752 (v038148 (G g)) N → w438402 𝒜 A a w053395 (v038148 (G g)) N →
      (∀ v ∈ S, v.norm ((R : ℕ) : k) ≠ 1) →
      w988597.v319926 P + w627752.v319926 P ≤ w627752.w371612 P S + 1 / (j + 1) * w053395.v319926 P +
        err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F +
          finrank ℚ k * (8 * Real.log (N : ℕ) + 2 * Real.log (R : ℕ))

theorem w454580 : w726007 := fun k _ _ V q s 𝒜 D f l M hl hf => by
  obtain ⟨N, hN⟩ := w066109.w716970 w538559 (w295738 w538559
    (w713072 w538559) w933538) 𝒜 D l f hl hf M
  refine ⟨N, fun N' F _ _ _ P w i hU hD hb => (hN F P w i hU hD hb).trans ?_⟩
  have B := (w538559 F).2.1 w
  have pos : 0 < w.bound N := one_pos.trans_le (B N N').1
  refine Real.log_le_log pos ?_
  rw [(B N N').2.1]
  exact le_mul_of_one_le_right pos.le (B N' N).1

theorem w679122 {α : Type} {b n w413455 w900527 w427552 w988597 w627752 w053395 : α → ℝ} {B C E ε : ℝ} (q : α → Prop)
    (w305471 : ∀ l f : α → ℝ, f.support.Finite → (∀ w, |l w - f w| ≤ b w) → |∑ᶠ w, l w - ∑ᶠ w, f w| ≤ B)
    (hn : ∀ w, 0 ≤ n w) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (w159855 : ∀ T : Finset α, (∀ w ∈ T, ¬ q w) → ∑ w ∈ T, n w ≤ C)
    (hK : w413455.support.Finite ∧ ∀ w, |w988597 w - w413455 w| ≤ b w) (hD : w900527.support.Finite ∧ ∀ w, |w627752 w - w900527 w| ≤ b w)
    (hA : w427552.support.Finite ∧ ∀ w, |w053395 w - w427552 w| ≤ b w)
    (H : ∀ T : Finset α, ∑ᶠ w, w413455 w + ∑ᶠ w, w900527 w ≤
      (∑ᶠ (w : α) (_ : w ∉ T), min (w900527 w) (n w)) + ∑ w ∈ T, n w + ε * ∑ᶠ w, w427552 w + E) :
    ∑ᶠ w, w988597 w + ∑ᶠ w, w627752 w ≤ (∑ᶠ (w : α) (_ : q w), min (w627752 w) (n w)) + ε * ∑ᶠ w, w053395 w + E + (4 * B + C) := by
  classical
  have main := H (hD.1.toFinset.filter fun w => ¬ q w)
  have w118672 : (∑ᶠ (w : α) (_ : w ∉ hD.1.toFinset.filter fun w => ¬ q w), min (w900527 w) (n w)) =
      ∑ᶠ (w : α) (_ : q w), min (w900527 w) (n w) := finsum_congr fun w => by
    by_cases zero : w900527 w = 0
    · simp [zero, min_eq_left (hn w)]
    · simp [zero]
  have count := w305471 (fun w => ∑ᶠ _ : q w, min (w627752 w) (n w)) (fun w => ∑ᶠ _ : q w, min (w900527 w) (n w))
    (hD.1.subset fun w hw zero => hw (by simp [zero, min_eq_left (hn w)])) fun w => by
      by_cases hq : q w
      · simp only [hq, finsum_true]
        exact (abs_min_sub_min_le_max _ _ _ _).trans (by simpa using hD.2 w)
      · simpa [hq] using (abs_nonneg _).trans (hD.2 w)
  have K := abs_le.1 (w305471 _ _ hK.1 hK.2)
  have D := abs_le.1 (w305471 _ _ hD.1 hD.2)
  have A := abs_le.1 (w305471 _ _ hA.1 hA.2)
  have T := w159855 (hD.1.toFinset.filter fun w => ¬ q w) fun w hw => (Finset.mem_filter.1 hw).2
  have A' : ε * (∑ᶠ w, w427552 w - ∑ᶠ w, w053395 w) ≤ B :=
    (mul_le_mul_of_nonneg_left (by linarith [A.1]) h₀).trans (mul_le_of_le_one_left (by linarith [A.1, A.2]) h₁)
  rw [w118672] at main
  linarith [K.2, D.2, (abs_le.1 count).1]

theorem w277154 {F ι : Type} [Field F] [NumberField F] [Finite ι] (x : ι → F) (c : w877358 F → ι) :
    (fun w : w877358 F => -Real.log (w.norm (x (c w)))).support.Finite := by
  have one (y : F) : {w : w877358 F | Real.log (w.norm y) ≠ 0}.Finite := by
    by_cases zero : y = 0
    · refine Set.finite_empty.subset fun w hw => hw ?_
      rw [((w538559 F).1 w y y).2.2.2.1.2 zero, Real.log_zero]
    · exact ((w538559 F).2.2.1 y zero).1.subset fun w hw e => hw (by rw [e, Real.log_one])
  exact (Set.finite_iUnion fun i => one (x i)).subset fun w hw => Set.mem_iUnion.2 ⟨c w, neg_ne_zero.1 hw⟩

theorem w280859 {x : ℝ} (pos : 0 < x) (h : x < 1 ∨ x⁻¹ < 1) : max x x⁻¹ ≠ 1 := by
  rcases h with h | h
  · exact (lt_max_of_lt_right ((one_lt_inv₀ pos).2 h)).ne'
  · exact (lt_max_of_lt_left ((inv_lt_one₀ pos).1 h)).ne'

theorem w115051 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {w : w877358 F}
    {v : w877358 k} (above : w.v367619 v) {R : ℕ+} (h : v.norm ((R : ℕ) : k) ≠ 1) : w.bound R ≠ 1 := by
  obtain ⟨-, inv, nonneg, zero, -⟩ := (w538559 F).1 w ((R : ℕ) : F) 0
  refine w280859 (nonneg.lt_of_ne' fun e => Nat.cast_ne_zero.2 R.ne_zero (zero.1 e)) ?_
  refine (lt_or_gt_of_ne h).imp (fun lt => ?_) fun lt => ?_
  · simpa only [map_natCast] using (above _).2 lt
  · have small : v.norm ((R : ℕ) : k)⁻¹ < 1 := by
      rw [((w538559 k).1 v _ 0).2.1]
      exact inv_lt_one_of_one_lt₀ lt
    simpa only [map_inv₀, map_natCast, inv] using (above _).2 small

theorem w013982 {G : ℕ → ℕ} {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (w814347 : w096485 G)
    (bound : w592649 e err) : w534514 G e err := by
  intro g j k _ _ V q s 𝒜 K D A φ κ h a m σ size h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ F _ _ _ P all w461796 w759489 w325910
  refine (w814347 g k V q s 𝒜 size F P all).imp_right fun small => ?_
  refine (bound g j k V q s 𝒜 K D A φ κ h a m σ size h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ F P all).imp_right ?_
  intro H w988597 w627752 w053395 S N R w217705 w401937 w636913 unit
  choose c hc using w066109.w369102 𝒜 P ⟨0, all 0⟩
  have close {E : V.v211053} {f : Fin (q + 1) → V.K} {l : V.w793149} (hl : w438402 𝒜 E f l (v038148 (G g)) N)
      (off : P.pt ∉ E.v843634) : (fun w : w877358 F => -Real.log (w.norm (P.v080867 (f (c w))))).support.Finite ∧
        ∀ w, |l F P w - -Real.log (w.norm (P.v080867 (f (c w))))| ≤ Real.log (w.bound N) :=
    ⟨w277154 (fun i => P.v080867 (f i)) c, fun w => by
      rw [sub_neg_eq_add]
      exact hl F P w (c w) (all _) off (small w _ (hc w))⟩
  have main := w679122 (b := fun w : w877358 F => Real.log (w.bound N)) (n := fun w => w.w370835)
    (C := 2 * finrank ℚ F * Real.log (R : ℕ)) (ε := 1 / (j + 1)) (fun w => ∀ v ∈ S, ¬ w.v367619 v)
    (fun l f hf hl => (w066109.w522014 w538559 N l f hf hl).2)
    (fun w => ((w538559 F).2.1 w N N).2.2.1) (by positivity)
    (div_le_one_of_le₀ (by simp) (by positivity))
    (fun T hT => (Finset.sum_le_sum fun w hw => by
      obtain ⟨v, w573381, above⟩ : ∃ v ∈ S, w.v367619 v :=
        by_contra fun no => hT w hw fun v w573381 above => no ⟨v, w573381, above⟩
      exact ((w538559 F).2.1 w R R).2.2.2 (w115051 above (unit v w573381))).trans
        (w066109.w180516 w538559 R T))
    (close w217705 w461796) (close w401937 w759489) (close w636913 w325910) fun T => H c T hc
  have pos : (0 : ℝ) < finrank k F := Nat.cast_pos.2 finrank_pos
  have w719260 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    rw [← Nat.cast_mul, finrank_mul_finrank]
  unfold w667230.w793149.v319926 w667230.w793149.w371612
  rw [← add_div, div_le_iff₀ pos]
  refine main.trans_eq ?_
  generalize err g j (finrank ℚ F) _ = E
  rw [w719260]
  field_simp
  ring

end w439130.w197636
