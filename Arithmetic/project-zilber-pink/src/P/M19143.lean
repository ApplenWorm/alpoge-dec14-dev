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
theorem w748904 (p : ℕ) (a : w846893.v174850 dep) :
    w846893.w935783 p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [w846893.w935783, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [div_eq_mul_inv]

omit [DecidableEq ι] in
theorem w241452 {p : ℕ} {N : ℝ} {a : w846893.v174850 dep} :
    a ∈ w715738 (fun β : w846893.v973332 dep => (p : ℝ) ^ β.1.2) 0 0 N ↔
      w846893.w935783 p 1 a < N := by
  simp only [w715738, w799124, Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl,
    and_true, w748904]
  exact and_iff_right fun β => by positivity

theorem w972953 {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) :
    w799124 (0 : B → ℝ) c N = w790592 B N := by
  ext x
  simp [w799124, w790592, hc]

variable (S : w342987 dep)

theorem v523752 (β : w846893.v973332 dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.mpr S.hp.out.one_le)

theorem w315521 : S.P.ε ≤ 1 := by
  nlinarith [S.ok.w421817, S.ok.ε_pos,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (w846893.v973332 dep))]

theorem w263995 : Fintype.card (w846893.v973332 dep) * S.P.ε ≤ 1 / 100 := by
  linarith [S.ok.w421817, S.ok.ε_pos]

theorem w793685 : S.P.r * volume.real (w790592 (w846893.v973332 dep) S.P.N) ≤ 2 * S.X.w702372 S.P := by
  have h0 : 0 ≤ S.P.r * volume.real (w790592 (w846893.v973332 dep) S.P.N) :=
    mul_nonneg S.ok.r_pos.le measureReal_nonneg
  nlinarith [(abs_le.mp S.w391641).1, mul_le_mul_of_nonneg_right (w263995 S) h0]

theorem w027658 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : w342987 dep,
    S.w818240 * volume.real (w790592 (w846893.v973332 dep) S.P.N) ≤
        (w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.w818240 * ((1 + C * S.P.ε) * volume.real (w790592 (w846893.v973332 dep) S.P.N)) := by
  obtain ⟨C, hC, hl⟩ := w293150 (w846893.v973332 dep)
  refine ⟨C * Fintype.card (w846893.v973332 dep), by positivity, fun S =>
    ⟨w031988 (v523752 S) (fun _ => le_rfl) 0 S.P.N, ?_⟩⟩
  have h1 := w249408 (τ := 0) (v523752 S) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 S.P.N
  rw [w972953 (c := 0 + (Fintype.card (w846893.v973332 dep) : ℝ)) (by positivity)] at h1
  have hx : (Fintype.card (w846893.v973332 dep) : ℝ) / S.P.N ≤
      Fintype.card (w846893.v973332 dep) * S.P.ε := by
    rw [div_le_iff₀ S.w161285, mul_assoc, ← S.ok.w339360]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [S.w360961])
  obtain ⟨hlip, -⟩ := hl S.P.N _ S.w161285 (Nat.cast_nonneg _)
    ((div_le_one S.w161285).mp (hx.trans ((w263995 S).trans (by norm_num))))
  refine h1.trans (mul_le_mul_of_nonneg_left (hlip.trans
    (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)) S.w926815.le)
  nlinarith [mul_le_mul_of_nonneg_left hx hC]

theorem w760020 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : w342987 dep, ∃ V' : ℝ,
    S.w818240 * V' ≤ (w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (w790592 (w846893.v973332 dep) S.P.N) ∧
        (1 - C * S.P.ε) * volume.real (w790592 (w846893.v973332 dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, hl⟩ := w293150 (w846893.v973332 dep)
  refine ⟨8 * Fintype.card (w846893.v973332 dep) * C, by positivity, fun S => ?_⟩
  have hs' : 4 * (Fintype.card (w846893.v973332 dep) : ℝ) * S.P.Δ =
      4 * (Fintype.card (w846893.v973332 dep) * S.P.ε) * S.P.N := by rw [S.ok.w339360]; ring
  generalize 4 * (Fintype.card (w846893.v973332 dep) : ℝ) * S.P.Δ = s at hs' ⊢
  have hN := S.w161285
  have hu : 0 ≤ (Fintype.card (w846893.v973332 dep) : ℝ) * S.P.ε :=
    mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  have hb := w263995 S
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by nlinarith [mul_le_mul_of_nonneg_right hb hN.le]
  obtain ⟨hlip, -⟩ := hl (S.P.N - s) s (by linarith) hs0 (by linarith)
  rw [sub_add_cancel] at hlip
  refine ⟨volume.real (w790592 _ (S.P.N - s)), w031988 (v523752 S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, w345422 le_rfl (by linarith), ?_⟩
  have hx : s / (S.P.N - s) ≤ 8 * (Fintype.card (w846893.v973332 dep) * S.P.ε) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hu hN.le)]
  have hW : volume.real (w790592 (w846893.v973332 dep) (S.P.N - s)) ≤
      volume.real (w790592 (w846893.v973332 dep) S.P.N) :=
    w345422 le_rfl (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hx hC
  have h2 : 0 ≤ C * (8 * (Fintype.card (w846893.v973332 dep) * S.P.ε)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 (measureReal_nonneg (μ := volume)
      (s := w790592 (w846893.v973332 dep) (S.P.N - s))), mul_le_mul_of_nonneg_left hW h2]

end w357961.w560388.w779380.w403251
