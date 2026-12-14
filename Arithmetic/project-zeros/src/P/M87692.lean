module
public import P.M03453
public import P.M49606
public import P.M72666
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

def w933556 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q Q₂ : ℕ} [NeZero w272274] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → h * sc.T ^ 2 * Q₂ ≤ Q → w683295 ≤ Real.log w272274 →
    Real.log w272274 ≤ US → 2 * Real.log w272274 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → w683295 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
      (∀ J₂ : ∀ x : w386538 Φ β r, w.w514595 sc Q₂ ((w053920 (β := β) h η k₀ x).w321324 h η),
        Le w961946 (w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322)) (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)
          ((C * w648824.v670591 sc 6 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (w386538 Φ β r)))) ∧
      Le w961946 (w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322))
        (w889322.w780036 1 : w889322 w (w502244.Box fun _ : w386538 Φ β r => Q₂)) (C * w648824.v670591 sc 6 * Real.sqrt (Fintype.card (w386538 Φ β r))) ∧
      Le (fun a d => w961946 a (-d)) (w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322))
        (w889322.w780036 1 : w889322 w (w502244.Box fun _ : w386538 Φ β r => Q₂)) (C * w648824.v670591 sc 6 * Real.sqrt (Fintype.card (w386538 Φ β r)))

theorem w038202 : w933556 := by
  obtain ⟨c₁, C₁, h₁⟩ := w275768.w477105
  obtain ⟨c₂, C₂, h₂⟩ := w275768.w890895
  refine ⟨max c₁ c₂, max (max C₁ C₂) 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q Q₂ _ _ _ R₀ hN hR w556976 hQ w020212 w778875 hL2 w100591 w777387 w056735 hY hR₁ hR₂ J
  have ho := h₁ hN (w111917.mono (le_max_left _ _) hR) w556976 hQ w020212 w778875 hL2 w100591 w777387 w056735 hY hR₁ hR₂ J
  have hp := h₂ hN (w111917.mono (le_max_right _ _) hR) w556976 hQ w020212 w778875 hL2 w100591 w777387 w056735 hR₁ hR₂ J
  have he : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg (by linarith [sc.w487912]) _
  have w022138 : w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 := by
    unfold w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.w487912]) (by norm_num)
  have hη : 0 ≤ η := hN.w890138.le
  have hM := Real.sqrt_nonneg (Fintype.card (w386538 Φ β r) : ℝ)
  have w156941 := Real.sqrt_nonneg ((r : ℝ) * Θ)
  have w819175 : (0 : ℝ) ≤ max (max C₁ C₂) 0 := le_max_right _ _
  have w821773 : C₁ ≤ max (max C₁ C₂) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have w221389 : C₂ ≤ max (max C₁ C₂) 0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have w222260 : C₂ * w648824.v670591 sc 5 * Real.sqrt (Fintype.card (w386538 Φ β r)) ≤
      max (max C₁ C₂) 0 * w648824.v670591 sc 6 * Real.sqrt (Fintype.card (w386538 Φ β r)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul w221389 w022138 he w819175) hM
  refine ⟨fun J₂ => w879698 (ho J₂) ?_, w879698 hp.1 w222260, w879698 hp.2 w222260⟩
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right w821773 (he.trans w022138))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w821773 hη) w156941)) hM

end w920300.v468098
