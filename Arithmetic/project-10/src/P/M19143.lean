module

public import P.M06566

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w403251
open w322504 v747052

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem w748904 (p : ℕ) (a : w846893.v174850 dep) : w846893.w935783 p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [w846893.w935783, Finsupp.weight_eq_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul, Pi.one_apply, mul_one_div]

omit [DecidableEq ι] in
theorem w241452 {p : ℕ} {N : ℝ} {a : w846893.v174850 dep} :
    a ∈ w715738 (fun β : w846893.v973332 dep => (p : ℝ) ^ β.1.2) 0 0 N ↔ w846893.w935783 p 1 a < N := by
  rw [w748904]
  refine ⟨fun h => h.2.1, fun h => ⟨fun β => by positivity, h, ?_⟩⟩
  simp

theorem w972953 {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) : w799124 (0 : B → ℝ) c N = w790592 B N := by
  ext x
  simp [w790592, w799124, hc]

variable (S : w342987 dep)

theorem v523752 (β : w846893.v973332 dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem w315521 : S.P.ε ≤ 1 := by
  have h := S.ok.w421817
  have hb : (0 : ℝ) ≤ Fintype.card (w846893.v973332 dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  nlinarith [S.ok.ε_pos]

theorem w263995 : Fintype.card (w846893.v973332 dep) * S.P.ε ≤ 1 / 100 := by
  nlinarith [S.ok.w421817, S.ok.ε_pos]

theorem w793685 : S.P.r * volume.real (w790592 (w846893.v973332 dep) S.P.N) ≤ 2 * S.X.w702372 S.P := by
  have h := (abs_le.1 S.w391641).1
  have h₀ : 0 ≤ S.P.r * volume.real (w790592 (w846893.v973332 dep) S.P.N) := mul_nonneg S.ok.r_pos.le measureReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_right (w263995 S) h₀
  nlinarith

theorem w027658 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : w342987 dep,
    S.w818240 * volume.real (w790592 (w846893.v973332 dep) S.P.N) ≤
        (w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.w818240 * ((1 + C * S.P.ε) * volume.real (w790592 (w846893.v973332 dep) S.P.N)) := by
  obtain ⟨C, hC, w994276⟩ := w293150 (w846893.v973332 dep)
  set b : ℝ := ((Fintype.card (w846893.v973332 dep) : ℕ) : ℝ)
  have w055743 : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * b, mul_nonneg hC w055743, fun S => ⟨w031988 (v523752 S) (fun _ => le_rfl) 0 _, ?_⟩⟩
  have hN := S.w161285
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.w339360 ▸ S.w360961
  have w369194 : b / S.P.N ≤ b * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have w025991 : b ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (w369194.trans (w263995 S))
    linarith
  refine (w249408 (v523752 S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [w972953 (by positivity)]
  refine mul_le_mul_of_nonneg_left ((w994276 _ _ hN w055743 w025991).1.trans ?_) S.w926815.le
  rw [mul_assoc]
  gcongr

theorem w760020 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : w342987 dep, ∃ V' : ℝ,
    S.w818240 * V' ≤ (w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (w790592 (w846893.v973332 dep) S.P.N) ∧ (1 - C * S.P.ε) * volume.real (w790592 (w846893.v973332 dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, w994276⟩ := w293150 (w846893.v973332 dep)
  set b : ℝ := ((Fintype.card (w846893.v973332 dep) : ℕ) : ℝ)
  have w055743 : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * (8 * b), by positivity, fun S => ?_⟩
  set s := 4 * b * S.P.Δ with hs
  have hN := S.w161285
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.w339360]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [w263995 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (w790592 (w846893.v973332 dep) (S.P.N - s)) ≤ volume.real (w790592 (w846893.v973332 dep) S.P.N) :=
    w345422 le_rfl (by linarith)
  refine ⟨volume.real (w790592 (w846893.v973332 dep) (S.P.N - s)), w031988 (v523752 S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, hle, ?_⟩
  have h := (w994276 _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : C * (s / (S.P.N - s)) * volume.real (w790592 (w846893.v973332 dep) (S.P.N - s)) ≤
      C * (8 * b * S.P.ε) * volume.real (w790592 (w846893.v973332 dep) S.P.N) := by gcongr
  linarith

end w357961.w560388.w779380.w403251
