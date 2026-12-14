import P.M91338
import P.M26894

section

noncomputable section

namespace w403962.w494645

open w357961 w357961.w560388.w846893 Polynomial w403962.v608917

def w474531 (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * w474531 G c j

theorem w726324 (G c : ℕ) : Monotone (w474531 G c) :=
  monotone_nat_of_le_succ fun j => by simp only [w474531]; nlinarith

def w226398 (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, w685856 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    w685856 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    w685856 p K n x c (WittVector.teichmuller p u) → w685856 p K n x c' θ

theorem w296889 (G c n : ℕ) : w226398 G c n (w474531 G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg w432456 hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  have hc (j : ℕ) : (c : ℝ) ≤ w474531 G c j := by
    exact_mod_cast w726324 G c (Nat.zero_le j)
  have hlt {i j : ℕ} (h : i < j) : (w130215 θ j).coeff i = θ.coeff i := by simp [w130215, h]
  have w112245 {i j : ℕ} (h : j ≤ i) : (w130215 θ j).coeff i = 0 := by
    simp [w130215, Nat.not_lt.2 h]
  have key (j : ℕ) : w685856 p K n x (w474531 G c j) (w130215 θ (j + 1)) := by
    induction j with
    | zero =>
      have h : w130215 θ 1 = WittVector.teichmuller p (θ.coeff 0) := by
        ext (_ | i) <;> simp [w130215, WittVector.teichmuller_coeff_pos]
      rw [h]
      exact hθ
    | succ j ih =>
      intro l hl
      rcases lt_trichotomy l (j + 1) with hlj | rfl | hlj
      · have h := ih l hl
        rw [hlt hlj] at h
        rw [hlt (by omega)]
        exact w251555 p K n x
          (by gcongr; exact_mod_cast w726324 G c (Nat.le_succ j)) h
      · rw [hlt (by omega)]
        have w759487 := w233931 (j := j + 1) g θ (by omega)
        rw [w432456, WittVector.zero_coeff] at w759487
        have hD : u ^ p ^ (j + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (j + 1) = 1 := by
          rw [← mul_pow, hu, one_pow]
        have w671225 : θ.coeff (j + 1) =
            -(u ^ p ^ (j + 1) * (g.eval (w130215 θ (j + 1))).coeff (j + 1)) := by
          linear_combination u ^ p ^ (j + 1) * w759487.symm - θ.coeff (j + 1) * hD
        have w916552 := w115614 (hu' 0 (by omega)) (p ^ (j + 1))
        rw [WittVector.teichmuller_coeff_zero] at w916552
        have w000881 := w685856.eval g (fun k => (hg k).mono (hc j)) ih hG (j + 1) hl
        rw [w671225]
        refine Submodule.neg_mem _ (w251555 p K n x ?_ (w346921 w916552 w000881))
        calc _ = ((c + (G + 1) * w474531 G c j : ℕ) : ℝ) * (p : ℝ) ^ (j + 1 + 1) / p ^ n := by
              push_cast; ring
          _ ≤ _ := by gcongr; simp only [w474531]; omega
      · rw [w112245 (by omega)]
        exact Submodule.zero_mem _
  intro j hj
  simpa [hlt (Nat.lt_succ_of_lt hj)] using key n j hj

theorem w560487 : w688792 :=
  fun G c n => ⟨w474531 G c n, w296889 G c n⟩

end w403962.w494645
