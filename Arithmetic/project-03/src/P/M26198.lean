module
public import P.M48537
public import P.M52458

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem w064764 (w : InfinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ w467041 w (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold w467041
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp

theorem w059262 (v : FinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ w369295 v (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold w369295
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp

theorem w088032 {m : ℕ} (l : Fin m → F) : 1 ≤ w126728 (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold w126728
  have h1 : 1 ≤ ∏ w : InfinitePlace F, w467041 w (Fin.cons 1 l : Fin (m + 1) → F) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (w064764 w l)
  have h2 : 1 ≤ ∏ᶠ v : FinitePlace F, w369295 v (Fin.cons 1 l : Fin (m + 1) → F) :=
    finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl
      (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) (fun v => w059262 v l)
  exact one_le_mul_of_one_le_of_one_le h1 h2

theorem w104580 (w : InfinitePlace F) {m : ℕ} (j : Fin m) :
    w467041 w (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (w064764 w _)
  unfold w467041
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem w432912 (v : FinitePlace F) {m : ℕ} (j : Fin m) :
    w369295 v (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (w059262 v _)
  unfold w369295
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem w401255 {m : ℕ} (j : Fin m) : w819823 (Pi.single j 1 : Fin m → F) = 0 := by
  unfold w819823 v818239 w126728
  simp [w104580, w432912]

theorem w181106 {n : ℕ} (α : Fin n → F) : w224273 (w455976 α) = w819823 α := by
  unfold w224273
  refine le_antisymm (ciSup_le fun r => ?_)
    (le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp [w455976]))
  refine Fin.cases ?_ (fun j => ?_) r
  · simp [w455976]
  · simp only [w455976, Fin.cons_succ]
    rw [w401255]
    exact w355536 α

theorem w218991 {n : ℕ} (α : Fin n → F) : w682728 (w455976 α) = w802410 α := by
  unfold w682728 w802410
  rw [w181106]

theorem w852569 {n : ℕ} (α : Fin n → F) (i₀ : Fin n) :
    w455976 α (w893885 i₀ i₀) = α := by
  simp [w455976, w893885]

theorem w466222 {n : ℕ} (α : Fin n → F) {i₀ i : Fin n} (h : i ≠ i₀) :
    w455976 α (w893885 i₀ i) = Pi.single i 1 := by
  simp [w455976, w893885, h]

theorem w399121 {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (h : α i₀ ≠ 0) :
    LinearIndependent F (fun i => w455976 α (w893885 i₀ i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ i, c i * w455976 α (w893885 i₀ i) k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hc0 : c i₀ = 0 := by
    have h1 := key i₀
    have hs : ∑ i, c i * w455976 α (w893885 i₀ i) i₀ = c i₀ * α i₀ := by
      rw [Finset.sum_eq_single i₀, w852569]
      · intro i _ hi
        rw [w466222 α hi, Pi.single_apply, if_neg (Ne.symm hi), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i₀) hn
    rw [hs] at h1
    exact (mul_eq_zero.mp h1).resolve_right h
  intro i
  by_cases hi : i = i₀
  · rw [hi]; exact hc0
  · have h1 := key i
    have hs : ∑ k, c k * w455976 α (w893885 i₀ k) i = c i := by
      rw [Finset.sum_eq_single i, w466222 α hi, Pi.single_apply, if_pos rfl,
        mul_one]
      · intro k _ hk
        by_cases w532320 : k = i₀
        · rw [w532320, hc0, zero_mul]
        · rw [w466222 α w532320, Pi.single_apply, if_neg (Ne.symm hk), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    rw [hs] at h1
    exact h1

theorem w686718 (σ : F →+* ℂ) {n : ℕ} (i : Fin n) (x : Fin n → ℤ) :
    ∑ j, σ ((Pi.single i 1 : Fin n → F) j) * (x j : ℂ) = x i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_apply, if_neg hj, map_zero, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ i) hn

theorem w058272 {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ w646365 x := by
  unfold w646365
  exact le_ciSup (Set.finite_range fun k => |(x k : ℝ)|).bddAbove i

theorem w697438 {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (σ : F →+* ℂ) (x : Fin n → ℤ) :
    ∏ i : Fin n, ‖∑ j : Fin n, σ (w455976 α (w893885 i₀ i) j) * (x j : ℂ)‖ ≤
      ‖∑ j, σ (α j) * (x j : ℂ)‖ * w646365 x ^ (n - 1) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [w852569]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ Finset.univ.erase i₀, ‖∑ j : Fin n, σ (w455976 α (w893885 i₀ i) j) * (x j : ℂ)‖
      ≤ ∏ _i ∈ Finset.univ.erase i₀, w646365 x := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => ?_)
        rw [w466222 α (Finset.ne_of_mem_erase hi), w686718,
          Complex.norm_intCast]
        exact w058272 x i
    _ = w646365 x ^ (n - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]

theorem w275467 : w907679 := fun _ _ _ _ α i₀ h =>
  ⟨w399121 α i₀ h, w218991 α, fun σ x => w697438 α i₀ σ x⟩

end w439130.v447140.v804606
