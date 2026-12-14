module

public import P.M93831
public import P.M99911
public import P.M05730
public import P.M44888
public import P.M11466
public import P.M63565
public import P.M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w513466

open w883580 w357961 w357961.w080701 w903466

private theorem w642693 {c c' : ℕ} (hcc : c ≤ c') {sc : w816080} {g : w566519} {S z : ℝ}
    (h : w698470 c' sc g S z) : w698470 c sc g S z := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) (h.w297860.trans h.w687568)
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) h.w654594.2.2.2.1
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  exact ⟨w111917.mono hcc h.w654594, h.w297860, h.w687568, le_trans (pow_le_pow_right₀ hS1 hcc) h.w247389, h.w804391,
    h.w746105, h.w755441, h.w419725, h.w551512, le_trans (pow_le_pow_right₀ w320978 hcc) h.w919198⟩

private theorem w259067 (w : w178017) {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] {Γ : σ × ι → Type} {Z : ∀ k, w131897 → Γ k} (w512847 : w380137 Z) (u : σ × ι → w.A.M.F)
    (hu : ∀ k, (u k).v463997 = 0 ∧ v050344 (Z k) (u k)) :
    w381257 Finset.univ u = w381257 Finset.univ fun i => w381257 Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := w525773 w512847 (x := u) fun k => ⟨w755866 w.A.prod (hu k).1, (hu k).2⟩
  exact w279415 hK u hmem

private theorem w997415 (A : v746865) : w848504 {x : A.M.F | x.v463997 = 0} :=
  ⟨w560912.w745794, fun c u hu => by
    show (c • u).v463997 = 0
    rw [w560912.w064075, show u.v463997 = 0 from hu, mul_zero], fun u hu v w573381 => by
    show (u ⊞₂ v).v463997 = 0
    rw [w560912.w115079, show u.v463997 = 0 from hu, show v.v463997 = 0 from w573381, add_zero]⟩

private theorem w773070 {T S β : ℝ} {N c₁ c₂ c : ℕ} (hT : 100 ≤ T) (hS : 100 ≤ S) (hST : S ^ c ≤ T)
    (hβ : T ^ c ≤ β) (hcc : c₁ + c₂ + 8 ≤ c) (hN1 : 1 ≤ N) (w690640 : (N : ℝ) ≤ T) :
    0 < (T ^ 2)⁻¹ / 4 ∧ (T ^ 2)⁻¹ / 4 ≤ 1 ∧ 4 * N * ((T ^ 2)⁻¹ / 4) ≤ √N * (S ^ c₁)⁻¹ ∧
      2 * (N * (S ^ c₂ + 2)) ≤ 2 * N * S ^ (c₂ + 1) ∧
      N * (β * S ^ c₂) + N * 2000 * (N * (S ^ c₂ + 2)) *
        Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ 2 * N * β * S ^ (c₂ + 1) := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have w595136 : (0 : ℝ) < N := by linarith
  have hc1 : 1 ≤ c := by omega
  have w886785 : S ≤ T := le_trans (by simpa using pow_le_pow_right₀ hS1 hc1) hST
  have w715419 : S ^ c₁ ≤ T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hST
  have w874651 : 0 < S ^ c₁ := pow_pos hS0 _
  have w810946 : 1 ≤ S ^ c₂ := one_le_pow₀ hS1
  have w628186 : S ^ c₂ + 2 ≤ S ^ (c₂ + 1) := by
    rw [pow_succ]
    nlinarith
  have w944431 : 0 < T ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · have : (T ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    linarith
  · have h1 : 4 * N * ((T ^ 2)⁻¹ / 4) = N / T ^ 2 := by ring
    have h2 : (N : ℝ) / T ^ 2 ≤ T⁻¹ := by
      rw [div_le_iff₀ w944431, pow_two, ← mul_assoc, inv_mul_cancel₀ w404670.ne', one_mul]
      exact w690640
    have h3 : T⁻¹ ≤ (S ^ c₁)⁻¹ := inv_anti₀ w874651 w715419
    have h4 : (S ^ c₁)⁻¹ ≤ √N * (S ^ c₁)⁻¹ :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr hN)
    rw [h1]
    linarith
  · nlinarith
  ·
    have hA : 0 < 2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4) := by positivity
    have hA' : 2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4) = 8 * N * (S ^ c₂ + 2) * T ^ 2 := by
      field_simp
      ring
    have hSc : S ^ (c₂ + 1) ≤ T ^ (c₂ + 1) := pow_le_pow_left₀ hS0.le w886785 _
    have w463900 : Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ 8 * T ^ (c₂ + 4) := by
      have h1 := Real.log_le_sub_one_of_pos hA
      rw [hA'] at h1 ⊢
      have h2 : 8 * N * (S ^ c₂ + 2) * T ^ 2 ≤ 8 * T * T ^ (c₂ + 1) * T ^ 2 := by
        have := mul_le_mul w690640 (w628186.trans hSc) (by positivity) w404670.le
        nlinarith [pow_pos w404670 2]
      have h3 : 8 * T * T ^ (c₂ + 1) * T ^ 2 = 8 * T ^ (c₂ + 4) := by ring
      linarith
    have w462571 : 16000 * T ^ (c₂ + 5) ≤ T ^ c := by
      have h1 : T ^ (c₂ + 8) ≤ T ^ c := pow_le_pow_right₀ w857782 (by omega)
      have h2 : T ^ (c₂ + 8) = T ^ (c₂ + 5) * T ^ 3 := by ring
      have h3 : (10 : ℝ) ^ 6 ≤ T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
        norm_num at this ⊢
        linarith
      have h4 : 0 < T ^ (c₂ + 5) := by positivity
      nlinarith
    have w036682 : 2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ β := by
      have h5 : 2000 * (N : ℝ) * (8 * T ^ (c₂ + 4)) ≤ 16000 * T ^ (c₂ + 5) := by
        have : T ^ (c₂ + 5) = T * T ^ (c₂ + 4) := by ring
        rw [this]
        nlinarith [pow_pos w404670 (c₂ + 4)]
      have w911673 : 2000 * (N : ℝ) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤
          2000 * N * (8 * T ^ (c₂ + 4)) := mul_le_mul_of_nonneg_left w463900 (by positivity)
      linarith
    have w814361 : 0 ≤ β := le_trans (by positivity) hβ
    have e1 : N * (β * S ^ c₂) ≤ N * β * S ^ (c₂ + 1) := by
      have : S ^ c₂ ≤ S ^ (c₂ + 1) := pow_le_pow_right₀ hS1 (by omega)
      have := mul_le_mul_of_nonneg_left this (mul_nonneg w595136.le w814361)
      nlinarith
    have e2 : N * 2000 * (N * (S ^ c₂ + 2)) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤
        N * β * S ^ (c₂ + 1) := by
      have h7 : N * 2000 * (N * (S ^ c₂ + 2)) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) =
          (N * (S ^ c₂ + 2)) * (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4))) := by ring
      rw [h7]
      have w376869 : (N : ℝ) * (S ^ c₂ + 2) ≤ N * S ^ (c₂ + 1) := mul_le_mul_of_nonneg_left w628186 w595136.le
      calc (N * (S ^ c₂ + 2)) * (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)))
          ≤ (N * S ^ (c₂ + 1)) * β := by
            rcases le_or_gt 0 (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4))) with h | h
            · exact mul_le_mul w376869 w036682 h (by positivity)
            · nlinarith [mul_pos w595136 (by positivity : (0:ℝ) < S ^ c₂ + 2)]
        _ = N * β * S ^ (c₂ + 1) := by ring
    linarith

theorem w057263 (hH : w416668) : ∀ c₁ : ℕ, ∃ c₂ c : ℕ, ∀ (w : w178017) (sc : w816080) (g : w566519) (S z : ℝ),
    w698470 c sc g S z → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ S →
    ∀ (a : σ → ℕ → ℝ → ℝ≥0), (∀ α, g.w616240 (a α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (N : ℕ), 1 ≤ N → (N : ℝ) ≤ sc.T →
    ∀ X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1), w369767 (fun ω k => X k ω) →
      w.v090508 (w.w300709 N J X) (2 * N * S ^ c₂) (2 * N * g.β * S ^ c₂) (2 * Real.sqrt N * (S ^ c₁)⁻¹) := by
  intro c₁
  obtain ⟨c₂, c₀, hC⟩ := w920300.w006634 hH c₁
  refine ⟨c₂ + 1, max c₀ (c₁ + c₂ + 8), ?_⟩
  intro w sc g S z hM σ _ _ hσ a ha q _ hq hqz J N hN1 w690640 X hX
  have hc0 : c₀ ≤ max c₀ (c₁ + c₂ + 8) := le_max_left _ _
  have hcc : c₁ + c₂ + 8 ≤ max c₀ (c₁ + c₂ + 8) := le_max_right _ _
  have w646646 : w698470 c₀ sc g S z := w642693 hc0 hM
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w088852 : (100 : ℝ) ≤ S := hM.w297860.trans hM.w687568
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have w971392 : sc.T ^ max c₀ (c₁ + c₂ + 8) ≤ g.β := hM.w654594.2.2.2.1
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) w971392
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have w190203 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    have w462571 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ (c₁ + c₂ + 8) := pow_le_pow_right₀ w320978 hc0
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left w462571 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by positivity)
      exact le_trans h0 (Nat.cast_nonneg _)
  let w672854 : (w131897 → ∀ α : σ, ZMod (q α)) → w.A.M.F := fun E => w.v377735 J fun α ω => E ω α
  have w913280 : Eqv w672854 := by
    intro g' E hE
    show g' • w381257 Finset.univ _ = w381257 Finset.univ _
    rw [w093033]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) (w644756 (X := fun α ω => E ω α) hE α)]
    rfl
  have w608411 : ∀ E, w369767 E → (w672854 E).v463997 = 0 := fun E hE =>
    (w997415 w.A).w381257 fun α _ => (J α).mean _ (w644756 (X := fun α ω => E ω α) hE α)
  have hy₀ : ∀ E, w369767 E → ∃ y₀, IsRat w.d y₀ (S ^ c₂) (g.β * S ^ c₂) ∧ dist y₀ (w672854 E) ≤ (S ^ c₁)⁻¹ :=
    fun E hE => hC w sc g S z w646646 σ hσ a ha q w190203 hqz J (fun α ω => E ω α) hE
  have w815779 : ∀ k, w369767 (X k) := (w834876.mp hX).1
  have hXI : w380137 X := (w834876.mp hX).2
  let w056879 : (∀ k : σ × Fin N, ZMod (q k.1)) ≃ (Fin N → ∀ α : σ, ZMod (q α)) :=
    { toFun := fun F i α => F (α, i), invFun := fun G k => G k.2 k.1,
      left_inv := fun F => rfl, right_inv := fun G => rfl }
  let w220291 : Fin N → w131897 → ∀ α : σ, ZMod (q α) := fun i ω α => X (α, i) ω
  have hXs : w369767 fun ω i => w220291 i ω := hX.comp (w546029 w056879)
  have w173041 : ∀ i, w369767 (w220291 i) := (w834876.mp hXs).1
  obtain ⟨w779923, I, hId, w578199⟩ := w380137.w731748 (w834876.mp hXs).2
  let w471104 : Fin N → w131897 → ∀ α : σ, ZMod (q α) := fun i => w205776 w779923 (w220291 i)
  let w287636 : Fin N → w131897 → Unit := fun _ _ => ()
  let w770383 : (Fin N → ∀ α : σ, ZMod (q α)) ≃ (Fin N → (∀ α : σ, ZMod (q α)) × Unit) :=
    { toFun := fun G i => (G i, ()), invFun := fun G i => (G i).1,
      left_inv := fun G => rfl, right_inv := fun G => rfl }
  have w256523 : w369767 fun ω i => w471104 i ω := hXs.w205776 w779923
  have hU : w369767 fun ω i => (w471104 i ω, w287636 i ω) := w256523.comp (w546029 w770383)
  have hIn : ∀ i, DependsOn (v908891 (w471104 i) (w287636 i)) (I i : Set v642603) := fun i ω ω' h =>
    Prod.ext (w578199 i h) rfl
  obtain ⟨y, hyR, -, w590547, -⟩ := w599260 w w672854 w913280 w608411 hy₀ hN1 w471104 w287636 hU I hIn hId
  have w363308 : w.w300709 N J X = w381257 Finset.univ fun i => w672854 (w220291 i) :=
    w259067 w hXI (fun k => (J k.1).Y (X k))
      (fun k => ⟨(J k.1).mean _ (w815779 k), (J k.1).fix _ (w815779 k)⟩)
  have hg : (w381257 Finset.univ fun i => w672854 (w471104 i)) = w779923 • w381257 Finset.univ fun i => w672854 (w220291 i) := by
    rw [w093033]
    congr 1
    funext i
    exact (w913280 w779923 (w220291 i) (w173041 i)).symm
  have hST : S ^ max c₀ (c₁ + c₂ + 8) ≤ sc.T := hM.w247389
  obtain ⟨w522544, hδ1, hdist, hrange, w244452⟩ :=
    w773070 (N := N) (c₁ := c₁) (c₂ := c₂) w879478 w088852 hST w971392 hcc hN1 w690640
  have hR1 : (1 : ℝ) ≤ S ^ c₂ := one_le_pow₀ hS1
  obtain ⟨v, w573381, w624778, -⟩ := w858911 w (Finset.univ : Finset (Fin N)) (N := N) (by simp) y
    (fun i _ => (hyR i).mean) (fun _ => g.β * S ^ c₂) (fun _ => 0)
    (fun i _ => ⟨y i, hyR i, by simp⟩) w522544 hδ1 hR1 rfl rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, zero_add] at w573381 w624778
  refine ⟨w779923⁻¹ • v, (IsRat.g w.w727006 w573381 w779923⁻¹).mono hrange w244452, ?_⟩
  rw [w363308]
  calc dist (w779923⁻¹ • v) (w381257 Finset.univ fun i => w672854 (w220291 i))
      = dist v (w779923 • w381257 Finset.univ fun i => w672854 (w220291 i)) := by
        rw [← dist_smul w779923, smul_inv_smul]
    _ = dist v (w381257 Finset.univ fun i => w672854 (w471104 i)) := by rw [hg]
    _ ≤ dist v (w381257 Finset.univ y) + dist (w381257 Finset.univ y) (w381257 Finset.univ fun i => w672854 (w471104 i)) :=
        dist_triangle _ _ _
    _ ≤ √N * (S ^ c₁)⁻¹ + √N * (S ^ c₁)⁻¹ := add_le_add (w624778.trans hdist) w590547
    _ = 2 * √N * (S ^ c₁)⁻¹ := by ring

end w920300.w513466

end
