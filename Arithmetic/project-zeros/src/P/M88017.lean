module
public import P.M03453
public import P.M54249
public import P.M26606
public import P.M72227
public import P.M11007
public import P.M70885
public import P.M09147
public import P.M01534
public import P.M77284
public import P.M28342
public import P.M43662

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

def w102091 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q q₁ w397086 : ℕ} [NeZero w272274] [NeZero Q] [NeZero q₁] [NeZero w397086],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * w397086 ≤ q₁ →
    sc.T ^ C * w397086 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → w683295 ≤ Real.log w272274 → Real.log w272274 + Real.log h + 40 * Real.log sc.T ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log w397086 → w683295 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
      ∀ ζ : ∀ x : w386538 Φ β r, w551197 w sc q₁ ((w772776 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (ζ x)) →
        ∀ (v : Fin 3) (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q) (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086),
          w369767 (fun o => (B' o, Z o)) →
            w225675 ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y (fun o => w961946 (B' o) (Z o))) ^ 2 - C * w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ) ≤ w530770 (((w803705 (some (w592841 v)) w397086 (w889322.v361912 fun x => (ζ x).tow889322)).Y Z) ⊞₂ (w851296 w.A.tow058570 B')) ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y (fun o => w961946 (B' o) (Z o)))

set_option maxHeartbeats 800000 in
theorem w053455 : w102091 := by
  obtain ⟨w809109, hL⟩ := w027765.w292984
  obtain ⟨cS, w176785, hS⟩ := w027765.w381272
  obtain ⟨cN, w240050, w194011⟩ := w027765.v798563
  obtain ⟨w010438, w450218, hB⟩ := w027765.w483221
  refine ⟨max (max w809109 cS) (max (max cN w010438) 2000),
    max 10 (|w240050| + 14 * Real.sqrt |w450218| + 3 * Real.sqrt |w450218| * |w176785|), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q q₁ w397086 _ _ _ _ hN hR w556976 hq₁ hQ hY hl₁ hl₂ w016268 w931845 w003373 w187761
    J ζ hζ v B' Z hU
  have w333706 := hR.mono ((le_max_left w809109 cS).trans (le_max_left _ _))
  have hRS := hR.mono ((le_max_right w809109 cS).trans (le_max_left _ _))
  have w266954 := hR.mono ((le_max_left cN w010438).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have w544230 := hR.mono ((le_max_right cN w010438).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have w912962 : 2000 ≤ max (max w809109 cS) (max (max cN w010438) 2000) := (le_max_right _ 2000).trans (le_max_right _ _)
  set K : ℝ := |w240050| + 14 * Real.sqrt |w450218| + 3 * Real.sqrt |w450218| * |w176785| with hK
  set M : ℝ := (Fintype.card (w386538 Φ β r) : ℝ) with w357003
  have w890153 : w648824.w841544 sc := hR.env.w350050
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w625586 : M ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.w219237
  have w646646 : 0 ≤ M := Nat.cast_nonneg _
  have hUS : US ≤ sc.T ^ (1 / 1000 : ℝ) := hR.w716809
  have w523725 : sc.T ^ 2 ≤ h :=
    le_trans (pow_le_pow_right₀ w857782 (le_trans (by norm_num) w912962)) hR.env.w935568
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) w523725
  have w570767 : 0 ≤ Real.log h := Real.log_nonneg w420040
  have hf : (1 : ℝ) ≤ 4 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [(Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ _)]))
      (one_le_pow₀ w857782)
  have w332728 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w454340 : (0 : ℝ) < w397086 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w397086)
  have w714690 : (Q : ℝ) ≤ w272274 := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf) w556976
  have w938761 : Real.log w272274 ≤ US := by linarith
  have w497336 : Real.log Q ≤ US := (Real.log_le_log w332728 w714690).trans w938761
  obtain ⟨Q₂, w877360, Q₃, i₁, i₂, i₃, hQ₂, w434419, w400020, w755585, w778875, w314530, w462078, ⟨J₂⟩, ⟨w072758⟩⟩ :=
    hL hN w333706 w556976 hl₁ hl₂ w187761
  obtain ⟨A, hAU⟩ := w027765.w215328 (Q₂ := Q₂) B' Z hU
  have w173544 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have w819439 : (0 : ℝ) < w877360 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w877360)
  have w327497 : (Q₂ : ℝ) ≤ w877360 := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf) w434419
  have w785628 : Real.log w877360 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w796580 : 0 ≤ Real.log w877360 := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne w877360))
  have w617001 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := (Real.log_le_log w173544 w327497).trans w785628
  have w082945 : Real.log Q₃ ≤ sc.T ^ (1 / 1000 : ℝ) := w462078.trans hUS
  have w943554 : (Q : ℝ) * sc.T ^ 4 ≤ Q₂ := by
    calc (Q : ℝ) * sc.T ^ 4 = sc.T ^ 2 * sc.T ^ 2 * Q := by ring
      _ ≤ h * sc.T ^ 2 * Q := by gcongr
      _ ≤ Q₂ := hQ₂
  set C : ℝ := max 10 K with w517777
  have w240611 : (10 : ℝ) ≤ C := le_max_left _ _
  have w807069 : (1 : ℝ) ≤ sc.T ^ C := Real.one_le_rpow w857782 (by linarith)
  have w122910 : (w397086 : ℝ) ≤ Q := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) w807069) hQ
  have w463283 : M ≤ sc.T ^ C := w625586.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by linarith))
  have w196902 : M * w397086 ≤ Q := le_trans (mul_le_mul_of_nonneg_right w463283 (Nat.cast_nonneg _)) hQ
  have w313956 := w027765.w410547 w912962 hN hR
  have w230038 := w027765.w796006 w890153 hN.w879364 w313956 w625586 J₂ w072758 ζ hζ w755585 w082945 w400020 w785628 w617001 hq₁
    w943554 w122910 w196902 v A B' Z hAU
  have w965514 := hS hN hRS w556976 w434419 hY hQ₂ hl₁ w938761 w778875 w314530 J J₂ v A B' Z hAU
  have w194282 := w194011 hN w266954 w556976 w434419 hY hQ₂ hl₁ w938761 w778875 w314530 J J₂ v A B' Z hAU
  have w259668 := hB hN w544230 w434419 w778875 w314530 w497336 w016268 w187761 J₂ ζ hζ v A B' Z hAU
  have hSp := w027765.split (w803705 (some (w592841 v)) Q₂ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322))
    (w803705 (some (w592841 v)) w397086 (w889322.v361912 fun x => (ζ x).tow889322)) (w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322))
    A B' Z hAU
  have hC := w027765.w834302 _ _ _ _ le_rfl le_rfl hSp.1 hSp.2.1 hSp.2.2.1 hSp.2.2.2
  have w574061 := w027765.w354834 sc 5
  have hκ₁ : w001460 (sc.T ^ (-3 : ℝ)) (M * Real.log w877360) ≤ w648824.v670591 sc 5 := by
    refine w027765.w413609 w890153 (by positivity)
      (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)) (by positivity) ?_
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      rw [← Real.rpow_add w404670]
      exact (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)).trans
        (Real.rpow_one _).le
    exact (mul_le_mul w625586 w785628 w796580 (by positivity)).trans e
  have hτ₂ : M * w397086 / Q ≤ sc.T ^ (-2 : ℝ) := by
    rw [div_le_iff₀ w332728]
    have e1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (-2 : ℝ) * sc.T ^ C := by
      rw [← Real.rpow_add w404670]; exact Real.rpow_le_rpow_of_exponent_le w857782 (by linarith)
    calc M * w397086 ≤ sc.T ^ (1 / 1000 : ℝ) * w397086 := mul_le_mul_of_nonneg_right w625586 (Nat.cast_nonneg _)
      _ ≤ sc.T ^ (-2 : ℝ) * sc.T ^ C * w397086 := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg _)
      _ = sc.T ^ (-2 : ℝ) * (sc.T ^ C * w397086) := by ring
      _ ≤ sc.T ^ (-2 : ℝ) * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hκ₂ : w001460 (M * w397086 / Q) (M * Real.log w877360) ≤ w648824.v670591 sc 5 := by
    refine w027765.w413609 w890153 (by positivity) hτ₂ (by positivity) ?_
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      rw [← Real.rpow_add w404670]
      exact (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)).trans
        (Real.rpow_one _).le
    exact (mul_le_mul w625586 w785628 w796580 (by positivity)).trans e
  have w653026 : (1 : ℝ) ≤ w288658 β r := by
    have : 1 ≤ w288658 β r := by unfold w288658; have := hN.w879364; omega
    exact_mod_cast this
  have w194284 : w648824.v670591 sc 5 / (w288658 β r : ℝ) ≤ w648824.v670591 sc 5 := div_le_self w574061 w653026
  have w133927 : w648824.v670591 sc 1 * Real.sqrt M ≤ w648824.v670591 sc 5 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (w027765.w953316 sc) (Real.sqrt_nonneg _)
  have t1 : 2 * w648824.v670591 sc 1 * Real.sqrt M ≤ 2 * w648824.v670591 sc 5 * Real.sqrt M := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left w133927 (by norm_num)
  have t2 : 8 * w001460 (sc.T ^ (-3 : ℝ)) (M * Real.log w877360) ≤ 8 * w648824.v670591 sc 5 :=
    mul_le_mul_of_nonneg_left hκ₁ (by norm_num)
  have w823203 : 2 * w648824.v670591 sc 5 / (w288658 β r : ℝ) ≤ 2 * w648824.v670591 sc 5 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left w194284 (by norm_num)
  have w748634 : 2 * w001460 (M * w397086 / Q) (M * Real.log w877360) ≤ 2 * w648824.v670591 sc 5 :=
    mul_le_mul_of_nonneg_left hκ₂ (by norm_num)
  have w943137 : 2 * w648824.v670591 sc 5 * Real.sqrt M + 8 * w648824.v670591 sc 5 + 2 * w648824.v670591 sc 5 + 2 * w648824.v670591 sc 5 =
      2 * w648824.v670591 sc 5 * Real.sqrt M + 12 * w648824.v670591 sc 5 := by ring
  have hδ := w230038.trans ((add_le_add (add_le_add (add_le_add t1 t2) w823203) w748634).trans w943137.le)
  have hA := w027765.w986281 (w603083 _) w404670.le w646646 w259668.1
  have hX := w027765.w986281 (w603083 _) w404670.le w646646 w259668.2.1
  have hF := w027765.w986281 (w603083 _) w404670.le w646646 w259668.2.2
  have hP := (w920300.w648824.w662499.w342624 ((w803705 (some (w592841 v)) Q₂ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)).Y A)
    ((w803705 (some (w592841 v)) w397086 (w889322.v361912 fun x => (ζ x).tow889322)).Y Z ⊞₂ w851296 w.A.tow058570 B')).trans
    (add_le_add le_rfl (w920300.w648824.w662499.w342624 ((w803705 (some (w592841 v)) w397086 (w889322.v361912 fun x => (ζ x).tow889322)).Y Z)
      (w851296 w.A.tow058570 B')))
  have hε := w965514.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self w176785) w574061)
    (Real.sqrt_nonneg M))
  have hfin := w027765.w785592 hC w194282 (w603083 _) hA (w603083 _) (by linarith) dist_nonneg hδ dist_nonneg hε
    (by positivity) w574061 (w027765.w830377 sc) w646646 (w920300.w648824.w662499.w170198 _)
  have hKC : K * w648824.v670591 sc 6 ^ 2 * M ≤ C * w648824.v670591 sc 6 ^ 2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) w646646
  linarith

end w920300.v468098.w990366
