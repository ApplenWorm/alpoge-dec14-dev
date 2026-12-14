module

public import P.M03453
public import P.M53109
public import P.M25223
public import P.M99308
public import P.M61340
public import P.M95025
public import P.M43662
public import P.M99637
public import P.M58629
import P.M68071
import P.M74183
import P.M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w811111

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

def w809060 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q q₁ w397086 : ℕ} [NeZero w272274] [NeZero Q] [NeZero q₁] [NeZero w397086] {R₀ : ℕ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 → 1 ≤ (Fintype.card (w386538 Φ β r) : ℝ) →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * w397086 ≤ q₁ →
    sc.T ^ C * w397086 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → w683295 ≤ Real.log w272274 →
    Real.log w272274 + Real.log h + 40 * Real.log sc.T ≤ US → Real.log w272274 ≤ US → 2 * Real.log w272274 ≤ sc.T ^ (1 / 1000 : ℝ) →
    zc ≤ Real.log q₁ → zc ≤ Real.log w397086 → w683295 ≤ Real.log Q → Real.log q₁ ≤ z →
    w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
      ∀ ζ : ∀ x : w386538 Φ β r, w551197 w sc q₁ ((w772776 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (ζ x)) →
        ∀ (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q) (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086),
          w369767 (fun o => (B' o, Z o)) →
            dist ((w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
                w851296 w.A.tow058570 B')
              ((w655082 h w397086 R₀ (w889322.v361912 fun x => (ζ x).tow889322)).Y Z ⊞₂ w851296 w.A.tow058570 B') ≤
              C * w648824.v670591 sc 8 * Real.sqrt (Fintype.card (w386538 Φ β r))

theorem w539091 : w809060 := by
  obtain ⟨c₁, C₁, hL⟩ := w792318
  obtain ⟨c₂, C₂, hI⟩ := w172654.w928659
  obtain ⟨c₃, w870891⟩ := w616383.w824610
  refine ⟨max c₁ (max c₂ c₃) + 1,
    max C₁ (max C₂ (100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5))),
    le_trans (by positivity) ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q q₁ w397086 _ _ _ _ R₀ hN hR hM1 w556976 hq₁ w103354 hτ w403622 w521918 w985037
    w667311 w337044 w170545 w497336 w475613 hR₀ w541601 J ζ hζ B' Z w182151
  set K := max C₁ (max C₂ (100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5))) with hK
  set M : ℝ := (Fintype.card (w386538 Φ β r) : ℝ) with w357003
  have hE := hR.env
  have w017283 : (10 : ℝ) ^ 5000 ≤ sc.T := hE.w350050.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w017283
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have hR1 := w111917.mono ((le_max_left c₁ (max c₂ c₃)).trans (Nat.le_succ _)) hR
  have w043364 := w111917.mono (((le_max_left c₂ c₃).trans (le_max_right _ _)).trans (Nat.le_succ _)) hR
  have w121251 := w111917.mono (((le_max_right c₂ c₃).trans (le_max_right _ _)).trans (Nat.le_succ _)) hR
  have w022175 : ∀ C' : ℝ, C' ≤ K → sc.T ^ C' * w397086 ≤ Q := fun C' hC' =>
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le w857782 hC') (Nat.cast_nonneg _)) w103354
  have w561763 : C₁ ≤ K := le_max_left _ _
  have w813808 : C₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have w646646 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have w630804 : 1 ≤ Real.sqrt M := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  have w032394 : ∀ k, 0 ≤ w648824.v670591 sc k := fun k => w990366.w027765.w354834 sc k
  have h₀ : ∀ v : Fin 3, dist ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y
        (fun o => w961946 (B' o) (Z o)) ⊞₂ w851296 w.A.tow058570 B')
      ((w803705 (some (w592841 v)) w397086 (w889322.v361912 fun x => (ζ x).tow889322)).Y Z ⊞₂ w851296 w.A.tow058570 B') ≤
      |C₁| * w648824.v670591 sc 6 * Real.sqrt M := fun v =>
    (hL hN hR1 w556976 hq₁ (w022175 C₁ w561763) hτ w403622 w521918 w337044 w170545 w497336 w475613 J ζ hζ v B' Z w182151).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (w032394 6)) (Real.sqrt_nonneg _))
  have h₁ := (hI hN w043364 w556976 (w022175 C₂ w813808) w170545 hτ w403622 w985037 w667311 w497336 hR₀ w541601 J B' Z w182151).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) (w032394 7)) w646646)
  have w546997 : Real.log q₁ ≤ US := by
    have a1 := hR.w883062
    have a2 := hR.w211571
    have a3 := Real.log_nonneg w857782
    have w560602 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg w404670.le _
    linarith only [w475613, a1, a2, a3, w560602]
  have hIR := w870891 (Q := Q) (w397086 := w397086) hN w121251 w985037 w546997 hR₀ J ζ hζ
  have w112154 : sc.T ≤ h := by
    have a1 := hE.w935568
    exact le_trans (le_self_pow₀ w857782 (by omega)) a1
  have w767044 : 0 < h := lt_of_lt_of_le w404670 w112154
  have w653026 : (1 : ℝ) ≤ w288658 β r := by
    have := hN.w879364
    have : 1 ≤ w288658 β r := by unfold w288658; omega
    exact_mod_cast this
  have w832663 : 0 < w841399 h * w288658 β r := by
    unfold w841399
    positivity
  set t : ℝ≥0 := Real.toNNReal (w841399 h * w288658 β r) with w467053
  have ht : 0 < t := Real.toNNReal_pos.mpr w832663
  have w733085 : (t : ℝ) = w841399 h * w288658 β r := Real.coe_toNNReal _ w832663.le
  have htT : sc.T ≤ (t : ℝ) := by
    rw [w733085]
    unfold w841399
    nlinarith only [w653026, w767044, w112154]
  have hc := w648824.w928772 (k := 3) (by norm_num) w073045 w993558 ht
    (fun i => w803705 (some (w592841 i)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322))
    (fun i => w803705 (some (w592841 i)) w397086 (w889322.v361912 fun x => (ζ x).tow889322))
    (fun p => w961946 p.1 p.2) v307400.w876560
    (mul_nonneg (mul_nonneg (abs_nonneg _) (w032394 6)) (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (w032394 5)) (fun i => (hIR i).1) (fun i => (hIR i).2) w182151 h₀ h₁
  have w993488 := w406946.w345579 w857782 (show 6 ≤ 8 by norm_num)
  have w925458 := w406946.w345579 w857782 (show 5 ≤ 6 by norm_num)
  have w054070 := w406946.w345579 w857782 (show 5 ≤ 8 by norm_num)
  have w240912 : 1 / sc.T ≤ w648824.v670591 sc 6 := by
    unfold w648824.v670591
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w882907 : Real.sqrt (w648824.v670591 sc 7) ≤ w648824.v670591 sc 8 := by
    unfold w648824.v670591
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w404670.le]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w927392 : Real.sqrt (w648824.v670591 sc 6 * sc.T ^ (1 / 2000 : ℝ)) ≤ w648824.v670591 sc 8 := by
    unfold w648824.v670591
    rw [← Real.rpow_add w404670, Real.sqrt_eq_rpow, ← Real.rpow_mul w404670.le]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w038255 : 1 / (t : ℝ) ≤ w648824.v670591 sc 6 := (one_div_le_one_div_of_le w404670 htT).trans w240912
  have w213914 : w369767 B' := (w250976.1 w182151).1
  have hf : (1 : ℝ) ≤ 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 := by
    have a := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := w021946 β r)
    have b : (1 : ℝ) ≤ w021946 β r + 1 := by
      have := (Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ w021946 β r)
      linarith only [this]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) (one_le_pow₀ w857782)
  have w307765 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have w714690 : (Q : ℝ) ≤ w272274 := le_trans (le_mul_of_one_le_left w307765.le hf) w556976
  have w914004 : Real.log Q ≤ Real.log w272274 := Real.log_le_log w307765 w714690
  have w382820 : (Fintype.card (w502244.Box fun _ : w386538 Φ β r => Q) : ℝ) = (Q : ℝ) ^ Fintype.card (w386538 Φ β r) := by
    rw [Fintype.card_pi]
    push_cast [ZMod.card, Finset.prod_const, Finset.card_univ]
    rfl
  have hH : H B' ≤ M * Real.log Q := by
    have := w883580.w340130 w213914.1
    rw [w382820, Real.log_pow] at this
    exact this
  have hu0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
  have w632604 : w225675 (w851296 w.A.tow058570 B') ^ 2 ≤ M * sc.T ^ (1 / 1000 : ℝ) := by
    rw [w761826 w213914.1]
    refine hH.trans (mul_le_mul_of_nonneg_left ?_ w646646)
    have := Real.log_nonneg (show (1 : ℝ) ≤ w272274 from le_trans (by exact_mod_cast NeZero.one_le) w714690)
    linarith only [w914004, w667311, this]
  have hu : Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) = sc.T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w404670.le]
    norm_num
  have hv1 : 1 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  have w484146 : w225675 (w851296 w.A.tow058570 B') + 1 ≤ 2 * (Real.sqrt M * sc.T ^ (1 / 2000 : ℝ)) := by
    have a : w225675 (w851296 w.A.tow058570 B') ≤ Real.sqrt M * sc.T ^ (1 / 2000 : ℝ) := by
      rw [← hu, ← Real.sqrt_mul w646646]
      exact (le_abs_self _).trans (Real.abs_le_sqrt w632604)
    have b : 1 ≤ Real.sqrt M * sc.T ^ (1 / 2000 : ℝ) := one_le_mul_of_one_le_of_one_le w630804 hv1
    linarith only [a, b]
  have w587418 : 0 ≤ w225675 (w851296 w.A.tow058570 B') + 1 := by
    unfold w357961.w903466.w225675
    positivity
  have hA : |C₁| * w648824.v670591 sc 6 * Real.sqrt M + 4 * w648824.v670591 sc 5 + 1 / (t : ℝ) ≤
      (|C₁| + 5) * w648824.v670591 sc 6 * Real.sqrt M := by
    have w399631 : w648824.v670591 sc 6 ≤ w648824.v670591 sc 6 * Real.sqrt M := le_mul_of_one_le_right (w032394 6) w630804
    linarith only [w399631, w925458, w038255]
  have w728137 : (|C₁| * w648824.v670591 sc 6 * Real.sqrt M + 4 * w648824.v670591 sc 5 + 1 / (t : ℝ)) *
      (w225675 (w851296 w.A.tow058570 B') + 1) ≤
      (2 * (|C₁| + 5)) * M * (w648824.v670591 sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by
    have p0 : 0 ≤ (|C₁| + 5) * w648824.v670591 sc 6 * Real.sqrt M :=
      mul_nonneg (mul_nonneg (by positivity) (w032394 6)) (Real.sqrt_nonneg _)
    calc _ ≤ ((|C₁| + 5) * w648824.v670591 sc 6 * Real.sqrt M) * (2 * (Real.sqrt M * sc.T ^ (1 / 2000 : ℝ))) :=
          mul_le_mul hA w484146 w587418 p0
      _ = 2 * (|C₁| + 5) * (Real.sqrt M * Real.sqrt M) * (w648824.v670591 sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt w646646]
  have w977415 : Real.sqrt ((|C₁| * w648824.v670591 sc 6 * Real.sqrt M + 4 * w648824.v670591 sc 5 + 1 / (t : ℝ)) *
      (w225675 (w851296 w.A.tow058570 B') + 1)) ≤ Real.sqrt (2 * (|C₁| + 5)) * Real.sqrt M * w648824.v670591 sc 8 := by
    calc _ ≤ Real.sqrt ((2 * (|C₁| + 5)) * M * (w648824.v670591 sc 6 * sc.T ^ (1 / 2000 : ℝ))) := Real.sqrt_le_sqrt w728137
      _ = Real.sqrt (2 * (|C₁| + 5)) * Real.sqrt M * Real.sqrt (w648824.v670591 sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by
          rw [Real.sqrt_mul (x := 2 * (|C₁| + 5) * M) (by positivity),
            Real.sqrt_mul (x := 2 * (|C₁| + 5)) (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left w927392 (by positivity)
  have he1 : Real.sqrt (|C₂| * w648824.v670591 sc 7 * M) ≤ Real.sqrt |C₂| * w648824.v670591 sc 8 * Real.sqrt M := by
    rw [Real.sqrt_mul (x := |C₂| * w648824.v670591 sc 7) (mul_nonneg (abs_nonneg _) (w032394 7)),
      Real.sqrt_mul (x := |C₂|) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w882907 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have i0 : |C₁| * w648824.v670591 sc 6 * Real.sqrt M ≤ |C₁| * w648824.v670591 sc 8 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w993488 (abs_nonneg _)) (Real.sqrt_nonneg _)
  have w743392 : w648824.v670591 sc 8 ≤ w648824.v670591 sc 8 * Real.sqrt M := le_mul_of_one_le_right (w032394 8) w630804
  have w594884 : 100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5) ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  have w430520 := mul_le_mul_of_nonneg_right w594884 (mul_nonneg (w032394 8) (Real.sqrt_nonneg M))
  refine hc.trans ?_
  linarith only [i0, he1, w977415, w054070, w993488, w038255, w743392, w430520]

end w920300.v468098.w811111
