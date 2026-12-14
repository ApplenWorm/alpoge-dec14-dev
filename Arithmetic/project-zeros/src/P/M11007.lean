module
public import P.M03453
public import P.M48431
public import P.M97304
public import P.M59365
public import P.M06797
public import P.M72227
public import P.M95639

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w027765

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

def w731734 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q w877360 Q₂ w397086 : ℕ} [NeZero w272274] [NeZero Q] [NeZero w877360] [NeZero Q₂] [NeZero w397086],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q₂ ≤ w877360 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    w683295 ≤ Real.log w272274 → Real.log w272274 ≤ US → w683295 ≤ Real.log w877360 → Real.log w877360 + 10 * Real.log sc.T ≤ US →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η), ∀ J₂ : ∀ x : w386538 Φ β r, w.w514595 sc w877360 ((w772776 (β := β) h η k₀ x).w321324 h η),
      ∀ (v : Fin 3) (A : w131897 → w502244.Box fun _ : w386538 Φ β r => Q₂) (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q)
          (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086), w369767 (fun o => (A o, (B' o, Z o))) →
          dist (((w803705 (some (w592841 v)) Q₂ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)).Y A) ⊞₂ ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y (fun o => w961946 (B' o) (Z o)))) (((w803705 (some (w592841 v)) Q₂ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)).Y A) ⊞₂ ((w803705 (some (w592841 v)) Q₂ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)).Y (fun o => w961946 (A o) (w961946 (B' o) (Z o))))) ≤ C * w648824.v670591 sc 5 * Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ)

set_option maxHeartbeats 800000 in
theorem w381272 : w731734 := by
  obtain ⟨w067778, hK⟩ := w920300.v468098.w137839.w675028
  obtain ⟨w593578, CP, hP⟩ := w933630.w213429
  refine ⟨max w067778 w593578, 4 + |CP|, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q w877360 Q₂ w397086 _ _ _ _ _ hN hR w556976 w434419 hY w038899 hl w898940 hl₂ w026469
    J J₂ v A B' Z hU
  have hRK := hR.mono (le_max_left w067778 w593578)
  have w586463 := hR.mono (le_max_right w067778 w593578)
  have w890153 : w648824.w841544 sc := hR.env.w350050
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w890153.1
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w724161 : Real.log w877360 ≤ US := by linarith
  set B : w131897 → w502244.Box (fun _ : w386538 Φ β r => Q) := fun o => w961946 (B' o) (Z o) with w332491
  have hAB : w369767 fun o => (A o, B o) := by
    let e : (w502244.Box (fun _ : w386538 Φ β r => Q₂)) × ((w502244.Box (fun _ : w386538 Φ β r => Q)) ×
        (w502244.Box (fun _ : w386538 Φ β r => w397086))) ≃
        ((w502244.Box (fun _ : w386538 Φ β r => Q₂)) × (w502244.Box (fun _ : w386538 Φ β r => Q))) ×
          (w502244.Box (fun _ : w386538 Φ β r => w397086)) :=
      { toFun := fun p => ((p.1, w961946 p.2.1 p.2.2), p.2.2)
        invFun := fun p => (p.1.1, (fun α => p.1.2 α - ((p.2 α).val : ZMod Q), p.2))
        left_inv := fun p => Prod.ext rfl (Prod.ext (funext fun α => by simp [w961946]) rfl)
        right_inv := fun p => Prod.ext (Prod.ext rfl (funext fun α => by simp [w961946])) rfl }
    have h2 : w369767 fun o => ((A o, B o), Z o) := w369767.comp hU (w080701.w546029 e)
    exact ((w250976 (E := fun o => (A o, B o)) (E' := Z)).1 h2).1
  have hA : w369767 A := ((w250976 (E := A) (E' := B)).1 hAB).1
  have hB : w369767 B := ((w250976 (E := A) (E' := B)).1 hAB).2.1
  have hAB' : w369767 fun o => w961946 (A o) (B o) :=
    w686590 hAB (fun b : w502244.Box (fun _ : w386538 Φ β r => Q) => fun α => ((b α).val : ZMod Q₂))
  by_cases w646646 : Fintype.card (w386538 Φ β r) = 0
  · haveI : IsEmpty (w386538 Φ β r) := Fintype.card_eq_zero_iff.mp w646646
    rw [w153456.w391010 _ A hA, w153456.w391010 _ B hB,
      w153456.w391010 _ _ hAB', dist_self]
    simp [w646646]
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr w646646)
  obtain ⟨w196975, w639965⟩ := hK hN hRK hl w898940 J
  obtain ⟨w247635, w646392⟩ := hK hN hRK hl₂ w724161 J₂
  clear hK
  have hρ : ((w288658 β r : ℝ≥0) : ℝ) ≠ 0 := by
    have : w288658 β r ≠ 0 := by
      unfold w288658
      have := hN.w879364
      omega
    exact_mod_cast this
  have w752278 : ∀ {q w866736 : ℕ} [NeZero q] [NeZero w866736]
      (w370980 : ∀ x : w386538 Φ β r, w.w514595 sc w866736 ((w772776 (β := β) h η k₀ x).w321324 h η))
      (w983255 : ∀ x : w386538 Φ β r, w.w514595 sc w866736 (w920300.v468098.w137839.w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      v477383.w623087 (w889322.smul (w288658 β r : ℝ≥0) (w889322.v361912 fun x => (w370980 x).tow223076.tow889322)) (v173046.w782227 (2 * r : ℝ≥0) w983255)
          ((w288658 β r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r))) →
        v477383.w623087 (w803705 (Φ := Φ) (β := β) (r := r) (some (w592841 v)) q (w889322.v361912 fun x => (w370980 x).tow223076.tow889322))
          (w889322.smul ((w288658 β r : ℝ≥0)⁻¹)
            (v173046.v493246 (fun _ : w386538 Φ β r => q) (some (w592841 v)) (2 * r : ℝ≥0) (v173046.w782227 (2 * r : ℝ≥0) w983255)))
          (w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r))) := by
    intro q w866736 _ _ w370980 w983255 w941490 X hX
    have hn := v477383.w623087.smul ((w288658 β r : ℝ≥0)⁻¹)
      (v173046.w074270 (q' := fun _ : w386538 Φ β r => q) (some (w592841 v)) (2 * r : ℝ≥0) w941490)
    have w974173 : (w288658 β r : ℝ) ≠ 0 := by exact_mod_cast hρ
    refine (hn X hX).trans (le_of_eq ?_)
    rw [NNReal.coe_inv, NNReal.coe_natCast, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ w974173, one_mul]
  have hS := hP hN w586463 w556976 w434419 hY w038899 hl w898940 hl₂ w724161 w196975 w247635 v A B hAB
  clear hP
  set w108872 : ℝ≥0 := (w288658 β r : ℝ≥0)⁻¹ with w550054
  set x₂ := (v173046.v493246 (fun _ : w386538 Φ β r => Q₂) (some (w592841 v)) (2 * r : ℝ≥0) (v173046.w782227 (2 * r : ℝ≥0) w247635)).Y A
  set y₁ := (v173046.v493246 (fun _ : w386538 Φ β r => Q) (some (w592841 v)) (2 * r : ℝ≥0) (v173046.w782227 (2 * r : ℝ≥0) w196975)).Y B
  set y₂ := (v173046.v493246 (fun _ : w386538 Φ β r => Q₂) (some (w592841 v)) (2 * r : ℝ≥0)
    (v173046.w782227 (2 * r : ℝ≥0) w247635)).Y (fun o => w961946 (A o) (B o))
  have w653026 : (w108872 : ℝ) ≤ 1 := by
    rw [w550054, NNReal.coe_inv]
    refine inv_le_one_of_one_le₀ ?_
    have : 1 ≤ w288658 β r := by
      unfold w288658
      have := hN.w879364
      omega
    exact_mod_cast this
  have hmid : dist (w108872 • x₂ ⊞₂ w108872 • y₁) (w108872 • x₂ ⊞₂ w108872 • y₂) ≤ |CP| * w648824.v670591 sc 5 := by
    rw [← w903466.w658576, ← w903466.w658576, w903466.w889043]
    have h0 : 0 ≤ dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) := dist_nonneg
    calc (w108872 : ℝ) * dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) ≤ 1 * dist (x₂ ⊞₂ y₁) (x₂ ⊞₂ y₂) :=
          mul_le_mul_of_nonneg_right w653026 h0
      _ ≤ CP * w648824.v670591 sc 5 := by rw [one_mul]; exact hS
      _ ≤ |CP| * w648824.v670591 sc 5 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)
  have w133927 : w648824.v670591 sc 1 ≤ w648824.v670591 sc 5 := by
    unfold w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w337467 : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg (by linarith) _
  set M := Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) with hM
  set a := (w803705 (Φ := Φ) (β := β) (r := r) (some (w592841 v)) Q₂ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)).Y A
    with ha
  set b := (w803705 (Φ := Φ) (β := β) (r := r) (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y B
    with hb
  set c := (w803705 (Φ := Φ) (β := β) (r := r) (some (w592841 v)) Q₂ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)).Y
    (fun o => w961946 (A o) (B o)) with hc
  have n₁ : dist b (w108872 • y₁) ≤ w648824.v670591 sc 1 * M := w752278 J w196975 w639965 B hB
  have n₂ : dist a (w108872 • x₂) ≤ w648824.v670591 sc 1 * M := w752278 J₂ w247635 w646392 A hA
  have n₃ : dist c (w108872 • y₂) ≤ w648824.v670591 sc 1 * M := w752278 J₂ w247635 w646392 _ hAB'
  have w802460 : w648824.v670591 sc 1 * M ≤ w648824.v670591 sc 5 * M := mul_le_mul_of_nonneg_right w133927 (Real.sqrt_nonneg _)
  have w565682 : |CP| * w648824.v670591 sc 5 ≤ |CP| * (w648824.v670591 sc 5 * M) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right w337467 hM1) (abs_nonneg _)
  have hsplit : (4 + |CP|) * w648824.v670591 sc 5 * M = 4 * (w648824.v670591 sc 5 * M) + |CP| * (w648824.v670591 sc 5 * M) := by ring
  calc dist (a ⊞₂ b) (a ⊞₂ c)
      ≤ dist (a ⊞₂ b) (w108872 • x₂ ⊞₂ w108872 • y₁) + dist (w108872 • x₂ ⊞₂ w108872 • y₁) (w108872 • x₂ ⊞₂ w108872 • y₂) +
          dist (w108872 • x₂ ⊞₂ w108872 • y₂) (a ⊞₂ c) := dist_triangle4 _ _ _ _
    _ ≤ (dist a (w108872 • x₂) + dist b (w108872 • y₁)) + |CP| * w648824.v670591 sc 5 +
          (dist (w108872 • x₂) a + dist (w108872 • y₂) c) :=
        add_le_add_three (w903466.w933315 _ _ _ _) hmid (w903466.w933315 _ _ _ _)
    _ ≤ (4 + |CP|) * w648824.v670591 sc 5 * M := by
        rw [dist_comm (w108872 • x₂) a, dist_comm (w108872 • y₂) c, hsplit]
        linarith

end w920300.v468098.w990366.w027765
