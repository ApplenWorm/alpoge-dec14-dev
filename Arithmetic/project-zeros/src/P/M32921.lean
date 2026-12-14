module

public import P.M03453
public import P.M16458
public import P.M02800
public import P.M53465
public import P.M58629

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w451662

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

theorem w760476 : w512535.w312645 := by
  obtain ⟨w067778, hK⟩ := w426205.w223940
  refine ⟨max w067778 4000, 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q q₁ w397086 _ _ _ _ hN hR w556976 w468123 w313704 hY w941798 w926128 _h₁ _h₂
    _h₃ w311956 J v B' Z w182151
  have w890153 : w648824.w841544 sc := hR.env.w350050
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w337467 : 0 ≤ w648824.v670591 sc 5 := by unfold w648824.v670591; exact Real.rpow_nonneg w404670.le _
  have hn : 0 ≤ w225675 ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y
      (fun o => w961946 (B' o) (Z o))) := dist_nonneg
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  ·
    have hW : IsEmpty (w386538 Φ β r) := by unfold w386538; infer_instance
    have hsum : (∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η)
        ((w772776 (β := β) h η k₀ x).w321324 h η)) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hsum, Real.sqrt_zero]
    linarith
  have w463283 : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.w219237
  have w522455 : Real.log w272274 ≤ sc.T ^ (1 / 1000 : ℝ) := w926128.trans hR.w716809
  have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · have w414016 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have h2 : 10 * sc.Y ^ sc.n * sc.T     ≤ 10 * sc.Y ^ sc.n * sc.T ^ 2 :=
        mul_le_mul_of_nonneg_left w414016 (by linarith)
      linarith
    · have h2 : sc.Y ^ sc.n * sc.T < 0 := mul_neg_of_neg_of_pos hy w404670
      have h3 : 0 < sc.τ * Q := mul_pos sc.w282656 w307765
      linarith
  obtain ⟨w196975, w639965⟩ := hK hN (hR.mono (le_max_left w067778 4000)) w941798 w926128 J
  have hX : w369767 (fun o => w961946 (B' o) (Z o)) := v477383.w723595 v307400.w876560 _ w182151
  have hl := w512535.w264021 hN w890153 w463283 J w196975 w639965 w556976 hQ' w522455 v _ hX
  have w653026 : (1 : ℝ) ≤ (w288658 β r : ℝ) := by
    have := w512535.w091742 hN
    unfold w288658
    exact_mod_cast (by omega : 1 ≤ w021946 β r + 2 * r)
  have w401770 : (0 : ℝ) < (w288658 β r : ℝ) := by linarith
  have hδ : (w288658 β r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)) / (w288658 β r : ℝ) =
      w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    rw [mul_assoc]
    exact mul_div_cancel_left₀ _ w401770.ne'
  rw [hδ] at hl
  have hsq : Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    calc Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) ≤ Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt w463283
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w404670.le]
        norm_num
  have he1 : w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) ≤ w648824.v670591 sc 5 := by
    have hpos : 0 ≤ w648824.v670591 sc 1 := by unfold w648824.v670591; exact Real.rpow_nonneg w404670.le _
    calc w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) ≤ w648824.v670591 sc 1 * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq hpos
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by
          unfold w648824.v670591
          rw [Real.rpow_add w404670]
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = w648824.v670591 sc 5 := by unfold w648824.v670591; rfl
  have w343772 : w648824.v670591 sc 5 / (w288658 β r : ℝ) ≤ w648824.v670591 sc 5 := div_le_self w337467 w653026
  linarith

theorem w514378 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q q₁ w397086 : ℕ} [NeZero w272274] [NeZero Q] [NeZero q₁] [NeZero w397086],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * w397086 ≤ q₁ →
    sc.T ^ C * w397086 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → w683295 ≤ Real.log w272274 → Real.log w272274 ≤ US →
    zc ≤ Real.log q₁ → zc ≤ Real.log w397086 → w683295 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
      ∀ (v : Fin 3) (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q) (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086),
        w369767 (fun o => (B' o, Z o)) →
          ∑ x : w386538 Φ β r, w883580.w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η) ((w772776 (β := β) h η k₀ x).w321324 h η) ≤
            w225675 ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y
                    (fun o => w961946 (B' o) (Z o))) ^ 2 + C * w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ) := by
  obtain ⟨c, C, hC⟩ := w512535.w178027 w760476
  refine ⟨c, C, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q q₁ w397086 _ _ _ _ hN hR w556976 hq₁ w103354 hY h₁ h₂ h₃ h₄ h₅ h₆
    J v B' Z hU
  have h := hC hN hR w556976 hq₁ w103354 hY h₁ h₂ h₃ h₄ h₅ h₆ J v B' Z hU
  linarith

end w920300.v468098.w990366.w451662
