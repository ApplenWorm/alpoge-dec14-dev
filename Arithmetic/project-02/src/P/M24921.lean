import P.M22012
import P.M89383
import P.M94561

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w146692
open w772194 (v506607 w142498)

theorem w386003 (Δ : MvPolynomial (Fin 1) ℂ) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) Δ = 0) {e : ℕ} (he : 0 < e) :
    ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖MvPolynomial.eval (fun _ => w946858 b e s) Δ‖ ≤
      c * ‖s‖ * (1 + ‖w946858 b e s‖ ^ 2) ^ (Δ.totalDegree + 1) := by
  cases b with
  | none =>
    obtain ⟨C, hC, h⟩ := w111741 Δ
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)]
      with s hs hs₁
    have hs₀ : 0 < ‖s‖ := norm_pos_iff.2 hs
    have h₁ : 1 ≤ ‖s‖ * ‖w946858 none e s‖ := by
      change 1 ≤ ‖s‖ * ‖(s ^ e)⁻¹‖
      rw [norm_inv, norm_pow, ← div_eq_mul_inv, one_le_div (pow_pos hs₀ e)]
      exact pow_le_of_le_one hs₀.le (mem_closedBall_zero_iff.1 hs₁) he.ne'
    have h₂ : 1 ≤ ‖s‖ * (1 + ‖w946858 none e s‖ ^ 2) :=
      h₁.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖w946858 none e s‖ - 1)]) hs₀.le)
    have h₃ := h fun _ => w946858 none e s
    rw [v728938.w273930] at h₃
    refine h₃.trans ?_
    calc _ = C * (1 + ‖w946858 none e s‖ ^ 2) ^ Δ.totalDegree * 1 := (mul_one _).symm
      _ ≤ C * (1 + ‖w946858 none e s‖ ^ 2) ^ Δ.totalDegree * (‖s‖ * (1 + ‖w946858 none e s‖ ^ 2)) := by gcongr
      _ = _ := by ring
  | some c =>
    have hd : DifferentiableAt ℂ (fun s : ℂ => MvPolynomial.eval (fun _ => c + s ^ e) Δ) 0 :=
      (w247572 Δ _).comp 0 (f := fun (s : ℂ) (_ : Fin 1) => c + s ^ e) (by fun_prop)
    obtain ⟨C, hC, h⟩ := hd.isBigO_sub.exists_pos
    refine ⟨C, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h.bound] with s hs
    simp only [zero_pow he.ne', add_zero, hb c rfl, sub_zero] at hs
    refine hs.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ?_))
    exact le_add_of_nonneg_right (by positivity)

theorem w614112 (sh : w742713) {X : Type} [TopologicalSpace X] {C : w166840 X 1}
    (hC : C.w169128) {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (h : C.w038698 β e σ r) {f : X → ℂ} (hf : C.w750543 f) (hm : ∀ i, MeromorphicAt (f ∘ σ i) 0) : C.w418478 f := by
  obtain ⟨N, hN⟩ := (eventually_all.2 fun i => w145437 (hm i)).exists
  have hp : ContinuousOn C.p C.Ω := (sh 1 X C hC).1
  have hρ : Continuous (v455516 C.Δ) :=
    (w247572 C.Δ).continuous.norm.div ((continuous_const.add w086785).pow _)
      fun ξ => (pow_pos (w754003 ξ) _).ne'
  have hG : ContinuousOn (fun x => v455516 C.Δ (C.p x) ^ N * ‖f x‖) C.Ω :=
    ((hρ.comp_continuousOn hp).pow N).mul ((sh 1 X C hC).2.2.2.2.2.1 f hf).norm
  obtain ⟨c, hc⟩ := v728938.w627906 sh hC h hG fun i => by
    obtain ⟨he, hβ, -⟩ := h.2.2.1 i
    obtain ⟨a, ha⟩ := w386003 C.Δ hβ he
    obtain ⟨b, hb⟩ := hN i
    refine ⟨|a| ^ N * b, ?_⟩
    filter_upwards [ha, hb, v728938.w090159 he h.1] with s hsa w718680 hs
    have h₁ : v455516 C.Δ (C.p (σ i s)) ≤ |a| * ‖s‖ := by
      rw [v728938.w036956 h i hs, v455516, div_le_iff₀ (pow_pos (w754003 _) _), v728938.w273930]
      refine hsa.trans ?_
      gcongr
      exact le_abs_self a
    calc _ ≤ (|a| * ‖s‖) ^ N * ‖f (σ i s)‖ := by
          gcongr
          exact w622393 _ _
      _ = |a| ^ N * (‖s‖ ^ N * ‖(f ∘ σ i) s‖) := by rw [mul_pow, mul_assoc, Function.comp_apply]
      _ ≤ _ := by gcongr
  exact w323616 hf hc

end w439130.w705092.v776857.w146692
