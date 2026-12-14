import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

namespace w810138

open Complex Matrix

variable {g : ℕ}

private lemma w881110 (n : ℤ) : ex (n : ℂ) = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by ring⟩

private lemma w356230 {M : ℕ} (hM : 0 < M) {k : ℤ}
    (h : ex (1 / (2 * M ^ 2)) = ex (k / (2 * M ^ 2))) : ∃ n : ℤ, k = 1 + 2 * M ^ 2 * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨-n, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hk : (k : ℂ) = 1 + 2 * M ^ 2 * (-n : ℤ) := by
    field_simp at hn
    push_cast
    linear_combination -hn
  exact_mod_cast hk

private lemma w804598 {M : ℕ} (hM : 0 < M) : w882505 M ∈ F.w340002 := by
  show w882505 M ∈ algebraicClosure ℚ ℂ
  rw [mem_algebraicClosure_iff']
  have hn : 0 < 2 * M ^ 2 := by positivity
  refine IsIntegral.of_pow hn ?_
  have h1 : w882505 M ^ (2 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    unfold w882505 ex
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨1, by push_cast; field_simp⟩
  rw [h1]
  exact isIntegral_one

private lemma w567041 : Countable F.w340002 := by
  have : (F.w340002 : Set ℂ) = {x : ℂ | IsAlgebraic ℚ x} := by
    ext x
    exact mem_algebraicClosure_iff
  exact Set.Countable.to_subtype (this ▸ Algebraic.countable ℚ ℂ)

private lemma w688006 {x : ℂ} (hx : IsAlgebraic F.w340002 x) : x ∈ F.w340002 := by
  have hx' : x ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 hx
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at hx'
  obtain ⟨y, rfl⟩ := hx'
  exact y.2

end w810138

theorem w810138.w231670.w251537 : w810138.w467448 → w810138.w988198 → w810138.w600746 → w810138.F.w410957 → w810138.w744651 := by
  intro w762896 w294571 w191058 w154667 g M hM w367928
  have key : ∀ σ : ℂ ≃+* ℂ, σ (w810138.w882505 M) = w810138.w882505 M → ∀ p ∈ w810138.w499241 g, ∃ p' u, w810138.w180751 σ p p' u ∧
      ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c, σ (w810138.w814753 M p c) = κ * w810138.w814753 M p' c := by
    intro σ hσ p hp
    obtain ⟨p', u, w062960, k, hu, hk⟩ := w367928 σ p hp
    refine ⟨p', u, w062960, ?_⟩
    obtain ⟨n, rfl⟩ := w810138.w356230 hM (hσ.symm.trans hk)
    obtain ⟨κ, hκ, w573381⟩ := w062960.val
    refine ⟨κ, hκ, fun c => ?_⟩
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    let y : w810138.w613553 g → ℤ := fun i => ((c i : ℕ) : ℤ)
    let m : w810138.w613553 g → ℤ := Sum.elim (fun j => 2 * (M : ℤ) * n * y (.inl j)) fun _ => 0
    have h1 := w573381 M (2 * M ^ 2) (by positivity) dvd_rfl y
    have hy : (fun i => ((y i : ℤ) : ℚ) / M) = fun i => ((c i : ℕ) : ℚ) / M := by
      funext i; simp [y]
    have hw : (fun i => ((Matrix.mulVec (u (2 * M ^ 2)) y i : ℤ) : ℚ) / M) =
        fun i => ((c i : ℕ) : ℚ) / M + m i := by
      funext i
      rw [hu]
      rcases i with j | j
      · simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.zero_mulVec, add_zero, Pi.smul_apply, smul_eq_mul, m, y, Function.comp_apply]
        push_cast
        field_simp
      · simp [m, y, Matrix.fromBlocks_mulVec]
    have h2 := (w294571 g).1 p' (fun i => ((c i : ℕ) : ℚ) / M) m
    have h3 : ((∑ j : Fin g, (((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inr j) : ℂ) -
        ((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inl j) : ℂ) +
        (m (.inl j) : ℂ) * (m (.inr j) : ℂ))) / 2) =
        ((-∑ j : Fin g, n * y (.inr j) * y (.inl j) : ℤ) : ℂ) := by
      have w406952 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      simp only [m, y, Sum.elim_inl, Sum.elim_inr]
      push_cast
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
      ring
    rw [h3, w810138.w881110, one_mul] at h2
    rw [hy, hw] at h1
    unfold w810138.w814753
    rw [h1, h2]
  refine ⟨fun σ hσ p hp => ?_, fun p hp c₀ c => ?_⟩
  · obtain ⟨p', u, w062960, κ, hκ, w573381⟩ := key σ hσ p hp
    refine ⟨p', u, w062960, hp, w062960.tgt, κ⁻¹, inv_ne_zero hκ, ?_⟩
    funext c
    simp [w573381 c, hκ]
  · have hE := w810138.w567041
    refine w810138.w688006 ((w154667 w810138.F.w340002 hE).2.1 _ ?_)
    refine ((w762896 g).1.image fun q => w810138.v455516 M c₀ q c).mono ?_
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨p', u, w062960, κ, hκ, w573381⟩ := key σ (hσ _ (w810138.w804598 hM)) p hp.1
    refine ⟨p', w191058 g σ p p' u w062960 hp, ?_⟩
    simp only [w810138.v455516, map_div₀, w573381]
    rw [mul_div_mul_left _ _ hκ]
