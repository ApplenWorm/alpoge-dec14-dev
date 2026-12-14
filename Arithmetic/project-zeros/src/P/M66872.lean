module

public import P.M03453
public import P.M87692
public import P.M63429
public import P.M61340
public import P.M10273
public import P.M55310
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w432712

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

def w877228 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q Q₂ q₂ : ℕ} [NeZero w272274] [NeZero Q] [NeZero Q₂] [NeZero q₂] {R₀ : ℕ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → h * sc.T ^ 2 * Q₂ ≤ Q → w683295 ≤ Real.log w272274 →
    Real.log w272274 ≤ US → 2 * Real.log w272274 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → w683295 ≤ Real.log Q₂ →
    Real.log Q₂ ≤ US → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ → zc ≤ Real.log q₂ → (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ →
    w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
      ∀ ζ₂ : ∀ x : w386538 Φ β r, w551197 w sc q₂ ((w053920 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (ζ₂ x)) →
        Le w961946 (w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322)) (w889322.v361912 fun x => (ζ₂ x).tow889322)
          ((C * w648824.v670591 sc 8 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (w386538 Φ β r)))

set_option maxHeartbeats 800000 in
theorem w509993 : w877228 := by
  obtain ⟨cH, w722121, hH⟩ := w038202
  obtain ⟨w908345, w825489, w132871⟩ := w540196
  obtain ⟨cS, w176785, hCS, w285604⟩ := w014735.w367628
  refine ⟨max cH (max w908345 cS), 2 * |w722121| + |w825489| * w176785 + |w825489|, by positivity, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q Q₂ q₂ _ _ _ _ R₀ hN hR w556976 hQ hA1 hA2 w427030 hB1 w347809 w789047 hY
    w094685 w423175 hR₀ w546219 J ζ₂ hζ₂
  have w051453 := w111917.mono (le_max_left _ _) hR
  have hRT := w111917.mono (le_max_of_le_right (le_max_left _ _)) hR
  have hRS := w111917.mono (le_max_of_le_right (le_max_right _ _)) hR
  obtain ⟨h1, -, h3⟩ := hH hN w051453 w556976 hQ hA1 hA2 w427030 hB1 w347809 w789047 hY hR₀ w546219 J
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have hMod := w036501 (q' := Q) hN.h_pos hN.w879364 R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322) le_rfl
  have ha : 0 ≤ 2 / (w841399 h * w288658 β r) := by
    have hh := hN.h_pos
    unfold w841399
    positivity
  have w807069 := w132871 (σ := w386538 Φ β r) (g := w053920 (β := β) h η k₀) hRT.env hRT.w746093
    (fun x => w784141.w923595 hN.h_pos hN.w890138 hN.w751549 hN.w496059 hN.w879364 hN.w721048 x)
    w094685 w423175 w347809 w789047 hRT.w716809 ha (by norm_num) h1 h3 hMod ζ₂ hζ₂
  by_cases w646646 : Fintype.card (w386538 Φ β r) = 0
  · haveI : IsEmpty (w386538 Φ β r) := Fintype.card_eq_zero_iff.mp w646646
    refine ⟨w807069.1, fun A X _ => ?_⟩
    have hA : (fun o => w961946 (A o) (X o)) = A := funext fun o => funext fun α => isEmptyElim α
    have hz : Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) = 0 := by rw [w646646]; simp
    simp only [hA, dist_self, hz, mul_zero, le_refl]
  have hM1 : 1 ≤ (Fintype.card (w386538 Φ β r) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr w646646
  have w522455 : 0 ≤ Real.log (w272274 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne w272274))
  have w478351 : Real.log (∏ _x : w386538 Φ β r, (w272274 : ℝ)) = Fintype.card (w386538 Φ β r) * Real.log w272274 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have w509288 : (0 : ℝ) ≤ Fintype.card (w386538 Φ β r) := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.log (∏ _x : w386538 Φ β r, (w272274 : ℝ)) := by rw [w478351]; positivity
  have hS1 : Real.log (∏ _x : w386538 Φ β r, (w272274 : ℝ)) ≤ Fintype.card (w386538 Φ β r) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [w478351]
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) w509288
  have w862524 := w285604 hN hRS hM1 hS0 hS1
  have w032394 : ∀ {k k' : ℕ}, k ≤ k' → w648824.v670591 sc k ≤ w648824.v670591 sc k' := fun hk => by
    unfold w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782
      (neg_le_neg (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk))
  have w238005 : 0 ≤ w648824.v670591 sc 5 := by unfold w648824.v670591; positivity
  have w273365 : 0 ≤ w648824.v670591 sc 6 := by unfold w648824.v670591; positivity
  have w470346 : w648824.v670591 sc 6 ≤ w648824.v670591 sc 8 := w032394 (by norm_num)
  have w849395 : w648824.v670591 sc 5 ≤ w648824.v670591 sc 8 := w032394 (by norm_num)
  have hs : 0 ≤ Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) := Real.sqrt_nonneg _
  have hp : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.w890138.le (Real.sqrt_nonneg _)
  have hκ : 0 ≤ w883580.w001460 (Fintype.card (w386538 Φ β r) * sc.T ^ (-10 : ℝ)) (Real.log (∏ _x : w386538 Φ β r, (w272274 : ℝ))) :=
    Real.sqrt_nonneg _
  have a1 : w722121 * w648824.v670591 sc 6 * Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) ≤
      |w722121| * w648824.v670591 sc 8 * Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self w722121) w470346 w273365 (abs_nonneg _)) hs
  have a2 : w722121 * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) ≤
      |w722121| * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hp) hs
  have a3 : w825489 * (2 / (w841399 h * w288658 β r) + 2 * w883580.w001460 (Fintype.card (w386538 Φ β r) * sc.T ^ (-10 : ℝ))
        (Real.log (∏ _x : w386538 Φ β r, (w272274 : ℝ)))) ≤
      |w825489| * (w176785 * w648824.v670591 sc 8 * Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left w862524 (abs_nonneg _))
  have w560602 : w825489 * w648824.v670591 sc 5 * Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) ≤
      |w825489| * w648824.v670591 sc 8 * Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self w825489) w849395 w238005 (abs_nonneg _)) hs
  have w491196 : |w722121| ≤ 2 * |w722121| + |w825489| * w176785 + |w825489| := by
    have := abs_nonneg w825489
    have := mul_nonneg (abs_nonneg w825489) hCS
    linarith [abs_nonneg w722121]
  have w531508 : |w722121| * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) ≤
      (2 * |w722121| + |w825489| * w176785 + |w825489|) * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w491196 hp) hs
  refine v477383.w879698 w807069 ?_
  linarith [a1, a2, a3, w560602, w531508]

end w920300.v468098.w432712
