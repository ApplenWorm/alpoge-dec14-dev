import P.M47429

noncomputable section
namespace w439130.V.w121505
open MvPolynomial NumberField Module Height w439130.V.w618655
open Fintype (card)

namespace w978856

variable {σ ν μ F : Type}

theorem w915449 [DecidableEq σ] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ) {l l' : ν} (h : l' ≠ l) :
    pderiv (.inr l') (v211985 R l) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ hm)
  cases o <;> simp_all

theorem w440826 (R : ν → MvPolynomial (Option σ) ℤ) (k : μ → ν) (l : μ) :
    rename (Sum.map id k) (v211985 (R ∘ k) l) = v211985 R (k l) := by
  simp only [v211985, rename_rename, Function.comp_apply]
  rw [show (Sum.map id k ∘ fun o : Option σ => o.elim (.inr l) .inl) = fun o => o.elim (.inr (k l)) .inl from
    funext fun o => by cases o <;> rfl]

theorem w570700 [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) (m : σ ⊕ μ) (l : μ) :
    aeval (x ∘ Sum.map id k) (pderiv m (v211985 (R ∘ k) l)) =
      aeval x (pderiv (Sum.map id k m) (v211985 R (k l))) := by
  rw [← w440826 R k l, pderiv_rename (Function.injective_id.sumMap hk), aeval_rename]

theorem w555124 [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) :
    Matrix.of (fun i j => aeval (x ∘ Sum.map id k) (pderiv (.inr j) (v211985 (R ∘ k) i))) =
      Matrix.diagonal fun i => aeval x (pderiv (.inr (k i)) (v211985 R (k i))) := by
  ext i j
  rw [Matrix.of_apply, w570700 R hk]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.diagonal_apply_ne _ hij, Sum.map_inr, w915449 R (hk.ne (Ne.symm hij)), map_zero]

theorem w757491 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
    [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν} (hk : Function.Injective k)
    (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (h : v732650 (v211985 R) x v) :
    v732650 (v211985 (R ∘ k)) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
  obtain ⟨h0, w557112, w573381, hsum⟩ := h
  have hdiag : ∀ l, aeval x (pderiv (.inr l) (v211985 R l)) ≠ 0 := by
    have := w555124 R Function.injective_id x
    simp only [Function.comp_id, Sum.map_id_id] at this
    rw [show (Matrix.of fun i j => aeval x (pderiv (.inr j) (v211985 R i))) = _ from this,
      Matrix.det_diagonal] at w557112
    exact fun l => Finset.prod_ne_zero_iff.1 w557112 l (Finset.mem_univ l)
  refine ⟨fun l => ?_, ?_, fun s t => w573381 s t, fun s l => ?_⟩
  · rw [← aeval_rename, w440826]
    exact h0 (k l)
  · rw [w555124 R hk, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hdiag (k i)
  · rw [← hsum s (k l)]
    refine Fintype.sum_of_injective (Sum.map id k) (Function.injective_id.sumMap hk) _ _ ?_ ?_
    · rintro (t | l') hl'
      · exact absurd ⟨.inl t, rfl⟩ hl'
      · have w713276 : l' ≠ k l := fun h => hl' ⟨.inr l, by rw [h]; rfl⟩
        rw [w915449 R w713276, map_zero, mul_zero]
    · intro m
      exact congrArg (v s (Sum.map id k m) * ·) (w570700 R hk x m l)

theorem w334100 [Fintype σ] [DecidableEq σ] [Field F] {ι : Type} (x : ι → F) (v : σ → ι → F) (I : σ → ι)
    (h : w015344 x v I ≠ 0) (s : σ) : x (I s) ≠ 0 := by
  intro hs
  exact h (Matrix.det_eq_zero_of_column_eq_zero s fun t => by simp [hs])

theorem w939356 [Fintype σ] [DecidableEq σ] [Field F] [NumberField F] {k : μ → ν} (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F)
    (hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k) (c : ℝ)
    (h : w289413 (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) c) : w289413 x v c := by
  have hrange : ∀ (I : σ → σ ⊕ ν), w015344 x v I ≠ 0 → ∀ s, ∃ m, Sum.map id k m = I s := by
    intro I hI s
    have hs := w334100 x v I hI s
    rcases hIs : I s with t | l
    · exact ⟨.inl t, rfl⟩
    · obtain ⟨m, rfl⟩ := hx l (hIs ▸ hs)
      exact ⟨.inr m, rfl⟩
  intro a b ha hb
  choose a' ha' using fun w => hrange (a w) (ha w)
  choose b' hb' using fun w => hrange (b w) (hb w)
  obtain rfl : a = fun w => Sum.map id k ∘ a' w := funext fun w => funext fun s => (ha' w s).symm
  obtain rfl : b = fun w => Sum.map id k ∘ b' w := funext fun w => funext fun s => (hb' w s).symm
  exact h a' b' ha hb

end w978856

open w978856 in
theorem w399109 : w978856 := by
  intro w028192 w464681 w393412 n β σ ν _ _ _ _ R hσ hν hR F _ _ x v hT
  dsimp only
  set m := n + finrank ℚ F
  set J := ∑ i, logHeight₁ (x (.inl i)) with w513829
  have w632629 : 0 ≤ J := Finset.sum_nonneg fun i _ => Real.log_nonneg (one_le_mulHeight₁ _)
  have w432456 : 0 < w252182 m β := by unfold w252182; positivity
  have hE : 2 ^ size (w384430 m β) ≤ w160121 m β :=
    (Nat.le_add_left _ 1).trans ((Nat.le_mul_of_pos_left _ w432456).trans (w393412 m β))
  by_cases w559697 : ∃ i, x (.inl i) = 0
  · left
    obtain ⟨i, hi⟩ := w559697
    refine ⟨X i, X_ne_zero i, ⟨?_, ?_⟩, by simp [hi]⟩
    · rw [totalDegree_X]
      exact Nat.one_le_two_pow.trans hE
    · simp [support_X, Nat.one_le_two_pow]
  simp only [not_exists] at w559697
  have : DecidablePred fun l : ν => x (.inr l) ≠ 0 := Classical.decPred _
  set e := (Fintype.equivFin {l : ν // x (.inr l) ≠ 0}).symm
  set k : Fin (card {l : ν // x (.inr l) ≠ 0}) → ν := fun j => (e j).val
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  have hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k := fun l hl => ⟨e.symm ⟨l, hl⟩, by simp [k]⟩
  have hP : w945854 m β (R ∘ k) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
    refine ⟨Nat.add_le_add_right hσ _, (Fintype.card_subtype_le _).trans hν, fun l => hR (k l), ?_,
      w757491 R hk x v hT⟩
    rintro (i | j)
    · exact w559697 i
    · exact (e j).2
  have hN : (w252182 m β : ℝ) * (1 + ((2 ^ size (w384430 m β) : ℕ) : ℝ)) ≤ w160121 m β := by
    exact_mod_cast w393412 m β
  have w269974 : 0 ≤ (1 / 2 ^ β : ℝ) * J := by positivity
  by_cases w619423 : ((2 ^ size (w384430 m β) : ℕ) : ℝ) ≤ J
  · rcases w028192 F σ m β _ (R ∘ k) _ _ hP w619423 with hex | hfb
    · left
      obtain ⟨H, hH, ⟨hd, hc⟩, h0⟩ := hex
      exact ⟨H, hH, ⟨hd.trans hE, hc.trans (Nat.pow_le_pow_right two_pos hE)⟩, h0⟩
    · right
      intro a b ha hb
      have h1 := w939356 x v hx _ hfb a b ha hb
      have h2 : (0 : ℝ) ≤ w160121 m β := Nat.cast_nonneg _
      have h3 : J / 2 ^ β = (1 / 2 ^ β : ℝ) * J := by ring
      change _ ≤ _ + J / 2 ^ β at h1
      linarith
  · right
    intro a b ha hb
    have h1 := w939356 x v hx _ (w464681 F σ m β _ (R ∘ k) _ _ hP) a b ha hb
    change _ ≤ _ + (w252182 m β : ℝ) * (1 + J) at h1
    have h2 : (w252182 m β : ℝ) * (1 + J) ≤ w252182 m β * (1 + ((2 ^ size (w384430 m β) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

end w439130.V.w121505
