module
public import P.M16493
public import P.M74540

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w702789 {c : ℕ} {w : w178017 L} {cp : v916385 w.toExt} {p : v921748 L} (S : w379801 w.tov166225 cp p)
    (hS : w740655 c w S) : w810210 c w S := by
  intro sc g hR hp σ₀ σ₁ _ _ _ _ j hcard τ w681938 hφ hf l Lw w660186 hout hL w222182 N _ w743383 w700772 _ _ _ _ X T₀ T₁ w796717 w882960
    w015004 w340002 _ U hU hU₀ hU₁ hQb hE hN hN' u u' hu hu' w382363 w319582 V₀ V₀' w846249 w276190 hq hq' x x' hx hx'
  have hβ := g.w751549
  have hη := g.w890138
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w944431 : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have w578199 : ∀ i, (w681938 (some (.inr j), τ)).f i ≤ (w681938 (none, τ)).f i ∧
      (w681938 (none, τ)).f i ≤ (w681938 (some (.inr j), τ)).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + Lw
    · rw [w660186 i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have w475534 : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) :=
    w883580.w114482 g (by omega)
  have hhi : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := w883580.w114482 g (show min (l + Lw) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have w694113 : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have w502249 : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      ((p.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + Lw) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + Lw := by
      exact_mod_cast (show min (l + Lw) g.K ≤ min l g.K + Lw by omega)
    linarith
  have w133056 : ∀ m μ, (w681938 (some (.inr j), τ)).w321324 m μ ≤ (w681938 (none, τ)).w321324 m μ ∧
      (w681938 (none, τ)).w321324 (m + 1) μ ≤ (w681938 (some (.inr j), τ)).w321324 m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.w158275 i
    · obtain ⟨i, hi, w494011⟩ := hμ
      have key : ∀ (s : v088177 g) (m : ℕ), s.w321324 m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => w883580.w649655 s hi w494011 m
      simp only [key, hφ]
      exact ⟨w883580.w568834 (w578199 i).1, w883580.w264468 (w578199 i).2⟩
    · push_neg at hμ
      simp only [w883580.w156374 _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((w681938 (none, τ)).w321324 m μ : ℝ) - (w681938 (some (.inr j), τ)).w321324 m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((w681938 (none, τ)).w321324 m μ : ℝ) - (w681938 (some (.inr j), τ)).w321324 m μ) ∧
        g.β * (((w681938 (none, τ)).w321324 m μ : ℝ) - (w681938 (some (.inr j), τ)).w321324 m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.w158275 i
    · obtain ⟨i, hi, w494011⟩ := hμ
      have key : ∀ (s : v088177 g) (m : ℕ), s.w321324 m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => w883580.w649655 s hi w494011 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + Lw
      · have hfi := w660186 i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (w681938 (some (.inr j), τ)).f i := by
          by_contra w713276
          rcases Nat.lt_or_gt_of_ne w713276 with h1 | h1
          · simp [h1, show m < (w681938 (some (.inr j), τ)).f i + 1 by omega] at hd
          · simp [show ¬ m < (w681938 (some (.inr j), τ)).f i + 1 by omega,
              show ¬ m < (w681938 (some (.inr j), τ)).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((w681938 (some (.inr j), τ)).f i)), if_neg (lt_irrefl ((w681938 (some (.inr j), τ)).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := w494011.1
        have w989617 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := w494011.2
        have e1 := w883580.w114482 g (show min l g.K ≤ i by omega)
        have e2 := w883580.w114482 g (show i + 1 ≤ min (l + Lw) g.K by omega)
        rw [Nat.cast_succ] at e2
        have w694113 : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le w944431, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [w883580.w156374 _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  have heq : ∀ τ', τ' ≠ τ → (w681938 (none, τ')).w321324 = (w681938 (some (.inr j), τ')).w321324 := by
    intro τ' hτ'
    funext m μ
    unfold v088177.w321324
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφ (none, τ') i, hφ (some (.inr j), τ') i, w222182 τ' hτ' i]
  let w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002 :=
    { j := j, τ := τ, card := hcard, a := fun α => (w681938 α).w321324,
      w321324 := fun α => w883580.w647445 (w681938 α) (hf α), w877958 := fun α => w883580.w521950 (w681938 α),
      le_one := fun α => w883580.w467919 (w681938 α), w056814 := g.β, w163821 := le_rfl,
      w288613 := le_mul_of_one_le_right hβ.le w944431, int := w133056, w938749 := fun m μ hd => (hdiff m μ hd).2,
      eq := heq, X := X, T₀ := T₀, T₁ := T₁, w630560 := w796717, w590745 := w882960, w405995 := w015004, U := U, w154405 := hU,
      w459856 := hU₀, w380393 := hU₁, w725041 := hQb, w290250 := hE, w868008 := ⟨hN, hN'⟩ }
  exact hS sc g hR hp σ₀ σ₁ w743383 w700772 N w340002 w696289 _ _ hlo w475534 hhi w502249 (fun m μ hd => (hdiff m μ hd).1)
    u u' hu hu' w382363 w319582 V₀ V₀' w846249 w276190 hq hq' x x' hx hx'

theorem w851361 (hH : w416668 L) :
    ∃ c : ℕ, ∀ (w : w178017 L) (cp : v916385 w.toExt) (p : v921748 L) (S : w379801 w.tov166225 cp p), w810210 c w S := by
  obtain ⟨c, hc⟩ := w884403 hH
  exact ⟨c, fun w cp p S => w702789 S (hc w cp p S)⟩

end w920300.v705012
