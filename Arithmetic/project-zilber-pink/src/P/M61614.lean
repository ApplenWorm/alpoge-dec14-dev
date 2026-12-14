module
public import P.M47972
public import P.M63690
public import P.M30227
public import P.M03106
public import P.M20407
public import P.M44202
public import P.M34394

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580.w101841
open w357961 w357961.w080701 w357961.w903466 w883580

variable {K : Type} [Field K] (W : w058570 K) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (v α)]

theorem w735748 (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, w131897 → ZMod (q α)} (hX : w369767 fun ω α => X α ω)
    (P : Nat.Primes) (w233073 : σ → ℝ≥0) (hsi : ∀ α, w233073 α ≤ 1) {T : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) :
    w225675 (w381257 Finset.univ fun α => w233073 α • w851296 W (v908891 (w398963 (P : ℕ) (w136914 (X α))) (w659160 (Ω α) (v α) (X α)))) ≤
      √((Fintype.card σ : ℝ) * T) := by
  have hP : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hI := w512941 (Ω := Ω) (v := v) (P : ℕ) hX
  have w257099 : (w381257 Finset.univ fun α => w233073 α • w851296 W (v908891 (w398963 (P : ℕ) (w136914 (X α))) (w659160 (Ω α) (v α) (X α)))) =
      w392675 W (fun α => v908891 (w398963 (P : ℕ) (w136914 (X α))) (w659160 (Ω α) (v α) (X α))) w233073 := rfl
  have hsq : w225675 (w392675 W (fun α => v908891 (w398963 (P : ℕ) (w136914 (X α))) (w659160 (Ω α) (v α) (X α))) w233073) ^ 2 ≤
      (Fintype.card σ : ℝ) * T := by
    rw [← w206583, w366109 W hK hI hI.1]
    rw [show (Fintype.card σ : ℝ) * T = ∑ _α : σ, T by simp]
    refine Finset.sum_le_sum fun α _ => ?_
    have w008990 : v α ≤ q α := by
      rw [hq α]
      have : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero this)
    have hH : H (v908891 (w398963 (P : ℕ) (w136914 (X α))) (w659160 (Ω α) (v α) (X α))) ≤ T := by
      refine (w340130 (hI.1 α)).trans (le_trans ?_ (hT α))
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      have h0 : (0 : ℝ) < (P : ℕ) * v α := by
        have := NeZero.pos (v α); have := P.2.pos; positivity
      push_cast
      apply Real.log_le_log h0
      have : (v α : ℝ) ≤ q α := by exact_mod_cast w008990
      have : (0 : ℝ) ≤ (P : ℕ) := by positivity
      nlinarith
    have w404670 : 0 ≤ T := by
      refine le_trans (Real.log_nonneg ?_) (hT α)
      have := NeZero.pos (q α); have := P.2.pos
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hs0 : (0 : ℝ) ≤ w233073 α := (w233073 α).2
    have hs1 : (w233073 α : ℝ) ≤ 1 := by exact_mod_cast hsi α
    have : (w233073 α : ℝ) * w233073 α ≤ 1 := by nlinarith
    nlinarith
  rw [w257099]
  exact Real.le_sqrt_of_sq_le hsq

theorem w758443 (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, w131897 → ZMod (q α)} (P : Nat.Primes) {n : ℕ}
    {w654877 : w131897 → Fin n → σ → ZMod (P : ℕ)} (w300802 : w369767 (v908891 (fun ω α => X α ω) w654877)) (w233073 : σ → ℝ≥0)
    (hsi : ∀ α, w233073 α ≤ 1) {T τ : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ)
    (w682388 : τ ≤ 1 / 4) (k : Fin n) (g : ↥w328301)
    (hg : (∀ α, w205776 g (X α) = v156606 (X α) fun ω => ((w654877 ω k α).val : ℤ)) ∧ w205776 g w654877 = w654877) :
    dist (g • w381257 Finset.univ fun α => w233073 α • w851296 W (v908891 (w398963 (P : ℕ) (w136914 (X α))) (w659160 (Ω α) (v α) (X α))))
      (w381257 Finset.univ fun α => w233073 α • w851296 W (v908891 (w948005 (P : ℕ) n Ω v X w654877 (.inl (k, α)))
        (w948005 (P : ℕ) n Ω v X w654877 (.inr α)))) ≤ √(Fintype.card σ : ℝ) * (2 * w176568 (2 * τ) T) := by
  have hP : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  classical
  obtain ⟨w815779, w527015, w766830⟩ := w250976.mp w300802
  obtain ⟨w093696, hXI⟩ := w834876.mp w815779
  set w847231 : σ → w131897 → ℤ := fun α ω => ((w654877 ω k α).val : ℤ) with w133151
  set Z : ∀ α, w131897 → ZMod (P : ℕ) × ZMod (v α) := fun α => v908891 (w398963 (P : ℕ) (w136914 (v156606 (X α) (w847231 α))))
    (w659160 (Ω α) (v α) (v156606 (X α) (w847231 α))) with w512847
  set Z' : ∀ α, w131897 → ZMod (P : ℕ) × ZMod (v α) := fun α => v908891 (w948005 (P : ℕ) n Ω v X w654877 (.inl (k, α)))
    (w948005 (P : ℕ) n Ω v X w654877 (.inr α)) with hZ'
  have w142204 := w287373 w300802
  have w094024 : w380137 fun α => v908891 (Z α) (Z' α) := by
    refine w380137.w318014 w142204 fun α => ?_
    intro ω ω' h
    simp only [v908891, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : w654877 ω k α = w654877 ω' k α := congrFun h2 k
    simp only [w512847, hZ', w133151, v908891, w948005, v156606, w398963, w136914, w659160, h1, h3]
  have hL : ∀ α, Loc (Z α) := fun α => (w094024.1 α).comp Prod.fst
  have hL' : ∀ α, Loc (Z' α) := fun α => (w094024.1 α).comp Prod.snd
  have w247319 : g • (w381257 Finset.univ fun α => w233073 α • w851296 W (v908891 (w398963 (P : ℕ) (w136914 (X α))) (w659160 (Ω α) (v α) (X α)))) =
      w392675 W Z w233073 := by
    rw [w093033]
    unfold w392675
    refine congrArg _ (funext fun α => ?_)
    rw [smul_comm, w700113 g ((w512941 (Ω := Ω) (v := v) (P : ℕ) w815779).1 α)]
    congr 2
    show v908891 (w398963 (P : ℕ) (w136914 (w205776 g (X α)))) (w659160 (Ω α) (v α) (w205776 g (X α))) = _
    rw [hg.1 α]
  rw [w247319]
  have hd := w006552 W hK w094024 hL hL' w233073
  have w008990 : ∀ α, (Ω α : ℝ) ≤ q α ∧ (0 : ℝ) < Ω α := fun α => by
    have w976298 : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
    refine ⟨?_, by exact_mod_cast Nat.pos_of_ne_zero w976298⟩
    rw [hq α]; push_cast
    have : (1 : ℝ) ≤ v α := by exact_mod_cast NeZero.one_le
    have : (0 : ℝ) ≤ Ω α := by positivity
    nlinarith
  have hper : ∀ α, dist (w851296 W (Z α)) (w851296 W (Z' α)) ≤ 2 * w176568 (2 * τ) T := by
    intro α
    have w418712 : Indep (X α) (w847231 α) :=
      Indep.mono w766830 (fun ω ω' h => congrFun h α) (fun ω ω' h => by simp only [w133151, h])
    have hB := w819503 (P := (P : ℕ)) (w093696 α) (w847231 := w847231 α)
      (fun ω => ⟨by positivity, by simp only [w133151]; exact_mod_cast (w654877 ω k α).val_lt⟩)
    have hC := w345515 (hq α) (w093696 α) w418712 (B := (P : ℕ))
      (fun ω => ⟨by positivity, by simp only [w133151]; exact_mod_cast (w654877 ω k α).val_lt⟩)
    have hpr : v780494 (fun ω => Z α ω ≠ Z' α ω) ≤ 2 * τ := by
      refine le_trans (v724198.w268309 fun ω h1 h2 h => ?_) (add_le_add hB hC) |>.trans ?_
      · apply h
        simp only [w512847, hZ', v908891, w948005, w659160, Prod.mk.injEq]
        refine ⟨?_, not_not.mp h2⟩
        rw [not_not.mp h1]
        simp [w133151]
      · have h1 : (P : ℝ) / q α ≤ (P : ℝ) / Ω α :=
          div_le_div_of_nonneg_left (by positivity) (w008990 α).2 (w008990 α).1
        linarith [hτ α]
    have w463900 : Real.log (Fintype.card (ZMod (P : ℕ) × ZMod (v α)) : ℝ) ≤ T := by
      refine le_trans ?_ (hT α)
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      have h0 : (0 : ℝ) < (P : ℕ) * v α := by
        have := NeZero.pos (v α); have := P.2.pos; positivity
      push_cast
      apply Real.log_le_log h0
      have w731177 : (v α : ℝ) ≤ q α := by
        rw [hq α]; push_cast
        have : (1 : ℝ) ≤ Ω α := by
          have := (w008990 α).2
          have w976298 : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr w976298
        have : (0 : ℝ) ≤ v α := by positivity
        nlinarith
      have : (0 : ℝ) ≤ (P : ℕ) := by positivity
      nlinarith
    exact w545772 W (hL α) (hL' α) hpr (by linarith) w463900
  have hφ : 0 ≤ 2 * w176568 (2 * τ) T := by unfold w176568; positivity
  have hsq : dist (w392675 W Z w233073) (w392675 W Z' w233073) ^ 2 ≤ (Fintype.card σ : ℝ) * (2 * w176568 (2 * τ) T) ^ 2 := by
    refine hd.trans ?_
    rw [show (Fintype.card σ : ℝ) * (2 * w176568 (2 * τ) T) ^ 2 = ∑ _α : σ, (2 * w176568 (2 * τ) T) ^ 2 by simp]
    refine Finset.sum_le_sum fun α _ => ?_
    have hs0 : (0 : ℝ) ≤ w233073 α := (w233073 α).2
    have hs1 : (w233073 α : ℝ) ≤ 1 := by exact_mod_cast hsi α
    have w579870 := dist_nonneg (x := w851296 W (Z α)) (y := w851296 W (Z' α))
    have h2 : dist (w851296 W (Z α)) (w851296 W (Z' α)) ^ 2 ≤ (2 * w176568 (2 * τ) T) ^ 2 := pow_le_pow_left₀ w579870 (hper α) 2
    have : (w233073 α : ℝ) ^ 2 ≤ 1 := by nlinarith
    have : (0 : ℝ) ≤ dist (w851296 W (Z α)) (w851296 W (Z' α)) ^ 2 := by positivity
    nlinarith
  show dist (w392675 W Z w233073) (w392675 W Z' w233073) ≤ _
  rw [← Real.sqrt_sq hφ, ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le hsq

theorem w016139 (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, w131897 → ZMod (q α)}
    {P n : ℕ} [NeZero P] {w654877 : w131897 → Fin n → σ → ZMod P} (w300802 : w369767 (v908891 (fun ω α => X α ω) w654877))
    (w233073 : σ → ℝ≥0) (hsi : ∀ α, w233073 α ≤ 1) :
    w381257 Finset.univ (fun k : Fin n => w381257 Finset.univ fun α => w233073 α • w851296 W (v908891 (w948005 P n Ω v X w654877 (.inl (k, α)))
        (w948005 P n Ω v X w654877 (.inr α)))) ⊞₂
      w392675 W (w948005 P n Ω v X w654877) (Sum.elim (fun p => 1 - w233073 p.2) fun α => (n : ℝ≥0) * (1 - w233073 α)) =
      w392675 W (w948005 P n Ω v X w654877) (Sum.elim (fun _ => 1) fun _ => (n : ℝ≥0)) := by
  classical
  obtain ⟨hI, -, -⟩ := w935594 hq w300802
  have hL := hI.1
  have w286148 : ∀ k α, w233073 α • w851296 W (v908891 (w948005 P n Ω v X w654877 (.inl (k, α))) (w948005 P n Ω v X w654877 (.inr α))) =
      w392675 W (w948005 P n Ω v X w654877) (w233073 α • (Pi.single (.inl (k, α)) 1 + Pi.single (.inr α) 1)) := by
    intro k α
    rw [w853629 W hI hL (by simp), w568908]
  simp_rw [w286148, w685882 W hK hI hL, ← w794198 W hK hI hL]
  congr 1
  funext i
  rcases i with ⟨k, α⟩ | α
  · simp [Finset.sum_apply, Pi.single_apply, ite_and, Finset.sum_ite_eq]
    exact add_tsub_cancel_of_le (hsi α)
  · simp [Finset.sum_apply, Pi.single_apply]
    rw [← mul_add, add_tsub_cancel_of_le (hsi α), mul_one]

theorem w171369 (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, w131897 → ZMod (q α)}
    {P n : ℕ} [NeZero P] {w654877 : w131897 → Fin n → σ → ZMod P} (w300802 : w369767 (v908891 (fun ω α => X α ω) w654877)) :
    w225675 (w392675 W (w948005 P n Ω v X w654877) (Sum.elim (fun _ => 1) fun _ => (n : ℝ≥0))) ^ 2 =
      ∑ α, ((n : ℝ) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α)) := by
  obtain ⟨hI, hu1, hu2⟩ := w935594 hq w300802
  rw [← w206583, w366109 W hK hI hI.1, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 : ∀ k, H (w948005 P n Ω v X w654877 (.inl (k, α))) = Real.log P := fun k => by
    rw [(hu1 k α).H]; congr 1; exact_mod_cast ZMod.card P
  have h2 : H (w948005 P n Ω v X w654877 (.inr α)) = Real.log (v α) := by
    rw [(hu2 α).H]; congr 1; exact_mod_cast ZMod.card (v α)
  simp only [Sum.elim_inl, Sum.elim_inr, h1, h2, NNReal.coe_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, NNReal.coe_natCast]
  ring

end w883580.w101841
