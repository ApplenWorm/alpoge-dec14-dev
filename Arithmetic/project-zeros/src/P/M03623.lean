module

public import P.M87576
public import P.M80163
public import P.M12704
public import P.M91504

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458.w907917
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w949939 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (x : X) :
    w225675 x = dist x 0 := by
  have h := w809199 (0 : X) x
  rw [w305512] at h
  rw [← h, dist_comm]

private theorem w196709 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (x y : X) :
    w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have h := w933315 x y (0 : X) 0
  rw [w360789] at h
  simpa only [w949939] using h

private theorem w352604 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type} (s : Finset ι) :
    w381257 s (fun _ => (0 : X)) = 0 := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ih, w360789]

private theorem w293797 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type}
    (s : Finset ι) (u : ι → X) : w225675 (w381257 s u) ≤ ∑ i ∈ s, w225675 (u i) := by
  have h := w121177 s u (fun _ => (0 : X))
  rw [w352604] at h
  simpa only [w949939] using h

theorem w591687 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ X₀ : w131897 → w778835 E.w.D F.q, w369767 (fun ω => (X₀ ω, fun k => F.w220291 k ω)) →
      w225675 (w089264 F X₀) ≤ 2 * E.Z ^ κ * E.sc.T := by
  intro κ
  obtain ⟨c₁, hc₁⟩ := w907917.w086354 (L := L)
  obtain ⟨c₂, hc₂⟩ := w920300.w541013.w033484 (L := L) κ
  refine ⟨c₁ + c₂, ?_⟩
  intro E hE F hM X₀ hU
  classical
  have hq₁ : w920300.w668408 E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have w640087 : w369767 X₀ := w063112.w812984 (E := X₀) (E' := fun ω k => F.w220291 k ω) hU
  have hXs : w369767 (fun ω k => F.w220291 k ω) := w063112.w949131 (E := X₀) (E' := fun ω k => F.w220291 k ω) hU
  have w123109 : ∀ k, w369767 (F.w220291 k) := ((w834876 (E := F.w220291)).mp hXs).1
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.w392930
  have w081952 : (1 : ℝ) ≤ E.Z ^ κ := hM1.trans hM
  have hrd : ∀ (q : ℕ) [NeZero q] (X : w131897 → w778835 E.w.D q), w920300.w668408 E.w E.sc F.m q → w369767 X →
      w225675 (E.ℛ.w293067 F.y q X) ≤ E.sc.T := by
    intro q _ X hq hX
    have h := hc₂ E (hE.mono (by omega)) (ν := Unit) (μ := Empty) F.m (fun _ => F.y) (fun _ => q)
      (fun _ => X) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
      (by simpa using w081952) (by simpa using zero_le_one.trans w081952)
      (fun _ => ⟨F.w562341, F.m_le_n, F.w032480, w907917.w165576 F, hq⟩)
      (fun _ => hX) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h' : E.v970510 (E.ℛ.w293067 F.y q X) := by
      simpa [w381257] using h
    exact h'.1.2
  have hy₀ : w225675 (E.ℛ.w293067 F.y F.q X₀) ≤ E.sc.T := hrd F.q X₀ F.adm w640087
  have w336925 : w225675 F.w660904 ≤ F.M * E.sc.T := by
    show w225675 (w381257 Finset.univ fun k => E.ℛ.w293067 F.y F.q₁ (F.w220291 k)) ≤ F.M * E.sc.T
    refine (w293797 _ _).trans ?_
    calc ∑ k : Fin F.M, w225675 (E.ℛ.w293067 F.y F.q₁ (F.w220291 k)) ≤ ∑ _k : Fin F.M, E.sc.T :=
          Finset.sum_le_sum fun k _ => hrd F.q₁ (F.w220291 k) hq₁ (w123109 k)
      _ = F.M * E.sc.T := by simp
  have w404670 : 0 ≤ E.sc.T :=
    (show 0 ≤ w225675 (E.ℛ.w293067 F.y F.q X₀) by rw [w949939]; exact dist_nonneg).trans hy₀
  calc w225675 (w089264 F X₀) ≤ w225675 (E.ℛ.w293067 F.y F.q X₀) + w225675 F.w660904 := w196709 _ _
    _ ≤ E.sc.T + F.M * E.sc.T := add_le_add hy₀ w336925
    _ = (F.M + 1) * E.sc.T := by ring
    _ ≤ 2 * E.Z ^ κ * E.sc.T := mul_le_mul_of_nonneg_right (by linarith) w404670

end w920300.w541013.w415458.w907917

end
