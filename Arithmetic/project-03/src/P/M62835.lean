module
public import P.M31977
public import P.M26198

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem w643923 {m : ℕ} (y : Fin m → F) :
    (fun v : FinitePlace F => w369295 v (Fin.cons 1 y : Fin (m + 1) → F)).HasFiniteMulSupport := by
  have h : (fun v : FinitePlace F => w369295 v (Fin.cons 1 y : Fin (m + 1) → F)) =
      fun v => ⨆ i : Fin (m + 1), max (v ((Fin.cons 1 y : Fin (m + 1) → F) i)) 1 := by
    funext v
    apply le_antisymm
    · exact ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _
    · exact ciSup_le fun i => max_le (Finite.le_ciSup_of_le i le_rfl) (w059262 v y)
  rw [h]
  refine Function.HasFiniteMulSupport.iSup fun i => ?_
  rcases eq_or_ne ((Fin.cons 1 y : Fin (m + 1) → F) i) 0 with h0 | h0
  · simp only [h0, map_zero]
    have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    simp only [this]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

theorem w273704 {m k : ℕ} (l : Fin m → F) (α : Fin k → F)
    (hI : ∀ w : InfinitePlace F,
      w467041 w (Fin.cons 1 l : Fin (m + 1) → F) ≤ w467041 w (Fin.cons 1 α : Fin (k + 1) → F))
    (hF : ∀ v : FinitePlace F,
      w369295 v (Fin.cons 1 l : Fin (m + 1) → F) ≤ w369295 v (Fin.cons 1 α : Fin (k + 1) → F)) :
    w819823 l ≤ w819823 α := by
  have hR : w126728 (Fin.cons 1 l : Fin (m + 1) → F) ≤ w126728 (Fin.cons 1 α : Fin (k + 1) → F) := by
    unfold w126728
    refine mul_le_mul ?_ ?_ ?_ ?_
    · exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (zero_le_one.trans (w064764 w l)) _)
        (fun w _ => pow_le_pow_left₀ (zero_le_one.trans (w064764 w l)) (hI w) _)
    · exact finprod_le_finprod₀ (w643923 l)
        (fun v => zero_le_one.trans (w059262 v l))
        (w643923 α) hF
    · exact finprod_nonneg fun v => zero_le_one.trans (w059262 v l)
    · exact Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (w064764 w α)) _
  unfold w819823 v818239
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le (w088032 l)) hR) (Nat.cast_nonneg _)

theorem w269872 (f : F → ℝ) (h1 : f 1 = 1) (hm : f (-1) ≤ 1) (h0 : f 0 ≤ 1)
    {n : ℕ} (α : Fin n → F) (i : Fin n) :
    ⨆ k : Fin (n + 1 + 1), f ((Fin.cons 1 (w437047 α i.succ) : Fin (n + 1 + 1) → F) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) := by
  classical
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → F) k)).bddAbove
  have w313712 : 1 ≤ ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) :=
    le_ciSup_of_le hb 0 (by simp [h1])
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · simpa [h1] using w313712
  · refine Fin.cases ?_ (fun j => ?_) k'
    · exact le_ciSup_of_le hb i.succ (by simp [w437047])
    · by_cases hj : j = i
      · subst hj
        simpa [w437047] using hm.trans w313712
      · simpa [w437047, Pi.single_apply, hj] using h0.trans w313712

theorem w521397 {G : Type*} [FunLike G F ℝ] [MonoidWithZeroHomClass G F ℝ]
    [NonnegHomClass G F ℝ] (g : G) : g (-1) ≤ 1 := by
  have h : g (-1) * g (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  nlinarith [apply_nonneg g (-1 : F)]

theorem w605837 {n : ℕ} (α : Fin n → F) (i : Fin n) :
    w819823 (w437047 α i.succ) ≤ w819823 α := by
  refine w273704 _ _ (fun w => ?_) (fun v => ?_)
  · exact w269872 (fun y => w y) (by simp) (w521397 w) (by simp) α i
  · exact w269872 (fun y => v y) (by simp) (w521397 v) (by simp) α i

theorem w356330 {n : ℕ} (α : Fin n → F) : w224273 (w437047 α) ≤ w819823 α := by
  unfold w224273
  refine ciSup_le fun r => ?_
  refine Fin.cases ?_ (fun i => ?_) r
  · have h0 : w437047 α 0 = Pi.single 0 1 := by simp [w437047]
    rw [h0, w401255]
    exact w355536 α
  · exact w605837 α i

theorem w751184 {n : ℕ} (α : Fin n → F) : w682728 (w437047 α) ≤ w802410 α := by
  unfold w682728 w802410
  linarith [w356330 α]

theorem w943850 {n : ℕ} (α : Fin n → F) :
    LinearIndependent F (fun i => w437047 α (id i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ r, c r * w437047 α r k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [id, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hs : ∀ j : Fin n, c j.succ = 0 := by
    intro j
    have h := key j.succ
    rw [Fin.sum_univ_succ] at h
    simpa [w437047, Pi.single_apply] using h
  have h0 : c 0 = 0 := by
    have h := key 0
    rw [Fin.sum_univ_succ] at h
    simpa [w437047, hs] using h
  intro r
  exact Fin.cases h0 hs r

theorem w982154 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (w437047 α 0 j) * (w607825 σ α q j : ℂ) =
      (q : ℂ) := by
  rw [Fin.sum_univ_succ]
  simp [w437047, w607825]

theorem w071109 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) (i : Fin n) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (w437047 α i.succ j) * (w607825 σ α q j : ℂ) =
      (((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)) : ℝ) : ℂ) := by
  classical
  rw [Fin.sum_univ_succ]
  have hs : ∑ j : Fin n, (Complex.ofRealHom.comp σ) (w437047 α i.succ j.succ) *
      (w607825 σ α q j.succ : ℂ) = -(round ((q : ℝ) * σ (α i)) : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [w437047, w607825]
    · intro j _ hj
      simp [w437047, Pi.single_apply, hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hs]
  push_cast [w437047, w607825, Fin.cons_zero, Fin.cons_succ, RingHom.comp_apply, Complex.ofRealHom_eq_coe]
  ring

theorem w169328 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (w437047 α (id i) j) *
        (w607825 σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, w155093 (q * σ (α i)) := by
  rw [Fin.prod_univ_succ]
  simp only [id]
  rw [w982154, Complex.norm_intCast]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [w071109, Complex.norm_real, Real.norm_eq_abs, w155093]

theorem w554588 : w344625 := fun _ _ _ _ α σ q =>
  ⟨w943850 α, w751184 α, w169328 σ α q⟩

end w439130.v447140.v804606
