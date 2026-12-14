module
public import P.M03453
public import P.M97304
public import P.M82399
public import P.M94936
public import P.M60352
public import P.M88786
public import P.M67785
public import P.M00916
public import P.M62203

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w027765

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.v477383 w920300.v468098

variable {w : w883580.w178017} {sc : w816080} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]

theorem w820180 {ι : Type} [Fintype ι] (E : ι → w131897 → Prop) :
    v780494 (fun ω => ∃ i, E i ω) ≤ ∑ i, v780494 (E i) := by
  have h : {ω | ∃ i, E i ω} = ⋃ i ∈ (Finset.univ : Finset ι), {ω | E i ω} := by ext ω; simp
  unfold v780494
  rw [h]
  exact measureReal_biUnion_finset_le _ _

theorem w686590 {Δ : Type} [Fintype Δ] {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {A : w131897 → ∀ α, ZMod (q α)} {V : w131897 → Δ} (h : w369767 fun o => (A o, V o))
    (g : Δ → ∀ α, ZMod (q α)) : w369767 fun o => A o + g (V o) := by
  let e : (∀ α, ZMod (q α)) × Δ ≃ (∀ α, ZMod (q α)) × Δ :=
    { toFun := fun p => (p.1 + g p.2, p.2)
      invFun := fun p => (p.1 - g p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : w369767 fun o => (A o + g (V o), V o) := w369767.comp h (w080701.w546029 e)
  exact ((w250976 (E := fun o => A o + g (V o)) (E' := V)).1 h2).1

theorem w152004 (w890153 : w648824.w841544 sc) :
    sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := w890153.1
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h2 : (2 : ℝ) ≤ sc.T ^ (8 / 1000 : ℝ) := by
    have w754179 : (10 : ℝ) ^ (5000 * (8 / 1000 : ℝ)) ≤ sc.T ^ (8 / 1000 : ℝ) := by
      rw [Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hT) (by norm_num)
    have : (10 : ℝ) ^ (5000 * (8 / 1000 : ℝ)) = 10 ^ (40 : ℝ) := by norm_num
    rw [this] at w754179
    have w560937 : (2 : ℝ) ≤ 10 ^ (40 : ℝ) := by
      have : (10 : ℝ) ^ (40 : ℝ) = 10 ^ (40 : ℕ) := by norm_cast
      rw [this]; norm_num
    linarith
  have e1 : sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) = 2 * sc.T ^ (2 / 1000 : ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add w404670]; norm_num
  have e2 : sc.T ^ (1 / 100 : ℝ) = sc.T ^ (8 / 1000 : ℝ) * sc.T ^ (2 / 1000 : ℝ) := by
    rw [← Real.rpow_add w404670]; norm_num
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg w404670.le _)

theorem w796006 (w890153 : w648824.w841544 sc) (hr : 1 ≤ r)
    (w313956 : (w288658 β r : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hM : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : w386538 Φ β r → ℕ → ℝ → ℝ≥0} {w877360 Q₃ Q₂ Q q₁ w397086 : ℕ} [NeZero w877360] [NeZero Q₃] [NeZero Q₂] [NeZero Q]
    [NeZero q₁] [NeZero w397086]
    (J₂ : ∀ x, w.w514595 sc w877360 (a x)) (w072758 : ∀ x, w.w514595 sc Q₃ (a x))
    (ζ : ∀ x, w551197 w sc q₁ (a x)) (hζ : ∀ x, w648824.w464626 (ζ x))
    (h23 : (w877360 : ℝ) * sc.T ^ 10 ≤ Q₃) (w082945 : Real.log Q₃ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h12 : (q₁ : ℝ) * sc.T ^ 10 ≤ w877360) (w785628 : Real.log w877360 ≤ sc.T ^ (1 / 1000 : ℝ))
    (w617001 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (w884245 : 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * w397086 ≤ q₁) (hQ₂ : (Q : ℝ) * sc.T ^ 4 ≤ Q₂)
    (w809369 : (w397086 : ℝ) ≤ Q) (w071167 : (Fintype.card (w386538 Φ β r) : ℝ) * w397086 ≤ Q) (v : Fin 3)
    (A : w131897 → w502244.Box fun _ : w386538 Φ β r => Q₂) (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q)
    (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086) (hU : w369767 fun o => (A o, (B' o, Z o))) :
    dist ((w803705 (some (w592841 v)) Q₂ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)).Y A ⊞₂
        ((w803705 (some (w592841 v)) w397086 (w889322.v361912 fun x => (ζ x).tow889322)).Y Z ⊞₂ w851296 w.A.tow058570 B'))
      ((w803705 (some (w592841 v)) Q₂ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)).Y
          (fun o => w961946 (A o) (w961946 (B' o) (Z o))) ⊞₂
        ((w803705 (some (w592841 v)) w397086 (w889322.v361912 fun x => (ζ x).tow889322)).Y Z ⊞₂ w851296 w.A.tow058570 B')) ≤
      2 * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)) +
        8 * w001460 (sc.T ^ (-3 : ℝ)) ((Fintype.card (w386538 Φ β r) : ℝ) * Real.log w877360) +
        2 * w648824.v670591 sc 5 / (w288658 β r : ℝ) +
        2 * w001460 ((Fintype.card (w386538 Φ β r) : ℝ) * w397086 / Q)
          ((Fintype.card (w386538 Φ β r) : ℝ) * Real.log w877360) := by
  classical
  set M : ℝ := (Fintype.card (w386538 Φ β r) : ℝ) with w357003
  set ρ : ℝ≥0 := (w288658 β r : ℝ≥0) with w782590
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w776071 : ∀ x, Le (w648824.w549808 w877360 q₁) (J₂ x).tow223076.tow889322 (ζ x).tow889322 (w648824.v670591 sc 1) := fun x =>
    w648824.w719659 (fun _ _ => le_rfl) (J₂ x) (J₂ x) h23 w082945 (w072758 x) (hζ x) h12 w785628 w890153
  have hpi := w361091 (act := fun _ => w648824.w549808 w877360 q₁) w776071
  have he1 : 0 ≤ w648824.v670591 sc 1 := by unfold w648824.v670591; exact Real.rpow_nonneg (by linarith) _
  have w337467 : 0 ≤ w648824.v670591 sc 5 := by unfold w648824.v670591; exact Real.rpow_nonneg (by linarith) _
  have hsq : Real.sqrt (∑ _x : w386538 Φ β r, w648824.v670591 sc 1 ^ 2) = w648824.v670591 sc 1 * Real.sqrt M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he1, mul_comm]
  rw [hsq] at hpi
  have hbase : Le w961946 (w889322.v361912 fun x => (J₂ x).tow223076.tow889322) (w889322.v361912 fun x => (ζ x).tow889322)
      (w648824.v670591 sc 1 * Real.sqrt M) := hpi
  set S : ℝ := M * Real.log w877360 with w677583
  have hS : ∑ _x : w386538 Φ β r, Real.log (w877360 : ℝ) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w245098 := w171939 ρ (w648824.w992261 w890153 hM (fun _ => w785628) J₂ hS)
  have w707685 := w196144 hbase ρ
  have w414577 : Real.log (∏ _x : w386538 Φ β r, (w877360 : ℝ)) ≤ S := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
  have w573381 : ∀ u : ℤ, some (w592841 v) = some u → |u| ≤ 2 := by
    intro u hu
    rw [Option.some_inj] at hu
    subst hu
    fin_cases v <;> simp [w592841]
  have w351038 : (w021946 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T := by
    have h1 : (w021946 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) = w288658 β r := by
      push_cast [w288658]; ring
    rw [h1]
    exact w313956.trans (Real.rpow_le_self_of_one_le w857782 (by norm_num))
  have w216720 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ w857782
  have w957931 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
  have w531548 : (0 : ℝ) ≤ w397086 := Nat.cast_nonneg _
  have w293485 : ∀ _α : w386538 Φ β r, (w397086 : ℝ) * sc.T ^ 4 ≤ Q₂ := fun _ =>
    (mul_le_mul_of_nonneg_right w809369 (by positivity)).trans hQ₂
  have hq'' : ∀ _α _β : w386538 Φ β r, 3 ^ w021946 β r * (w021946 β r + 1) * (w397086 : ℝ) * sc.T ^ 4 ≤ q₁ := by
    intro _ _
    refine le_trans ?_ w884245
    have w341115 : (3 : ℝ) ^ w021946 β r ≤ 4 ^ w021946 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hr0 : (0 : ℝ) ≤ w021946 β r + 1 := by positivity
    calc 3 ^ w021946 β r * (w021946 β r + 1) * (w397086 : ℝ) * sc.T ^ 4
        = 3 ^ w021946 β r * (w021946 β r + 1) * (sc.T ^ 4 * w397086) := by ring
      _ ≤ 4 ^ w021946 β r * (w021946 β r + 1) * (sc.T ^ 10 * w397086) := by
          gcongr
      _ = 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * w397086 := by ring
  have w646646 : 0 ≤ M := Nat.cast_nonneg _
  have w268660 : Real.log (∏ _α : w386538 Φ β r, (Q₂ : ℝ)) + Real.log (∏ _α : w386538 Φ β r, (w877360 : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Real.log_pow, Real.log_pow, Finset.card_univ]
    have hl : Real.log Q₂ + Real.log w877360 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by linarith
    have hT' : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Fintype.card (w386538 Φ β r) : ℕ) : ℝ) * Real.log Q₂ + ((Fintype.card (w386538 Φ β r) : ℕ) : ℝ) * Real.log w877360
        = M * (Real.log Q₂ + Real.log w877360) := by rw [w357003]; ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) := by
          have w308160 : 0 ≤ Real.log Q₂ + Real.log w877360 := by
            have a1 : (1 : ℝ) ≤ Q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
            have a2 : (1 : ℝ) ≤ w877360 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
            have := Real.log_nonneg a1; have := Real.log_nonneg a2; linarith
          exact mul_le_mul hM hl w308160 hT'
      _ ≤ sc.T ^ (1 / 100 : ℝ) := w152004 w890153
  have w303042 := v173046.w338911 (Q' := fun _ => Q₂) (q' := fun _ => w397086) w890153 (some (w592841 v)) w573381
    (2 * r : ℝ≥0) w351038 _ _ w707685 w245098 w414577 w293485 hq'' w268660 hM
  have w110546 := w196144 w303042 (ρ⁻¹)
  have w829011 : (Q : ℝ) ≤ Q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w216720) hQ₂
  have w119461 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)) w829011).trans w617001
  have w599185 : ∀ (γ : w502244.Box fun _ : w386538 Φ β r => Q) (α : w386538 Φ β r),
      (|v173046.lift γ α| : ℝ) * sc.T ^ 4 ≤ ((fun _ => Q₂) α : ℕ) := by
    intro γ α
    have w961853 : (|v173046.lift γ α| : ℝ) ≤ Q := by
      simp only [v173046.lift, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (ZMod.val_lt (γ α)).le
    exact (mul_le_mul_of_nonneg_right w961853 (by positivity)).trans hQ₂
  have w423175 : Real.log (∏ _α : w386538 Φ β r, (w877360 : ℝ)) + Real.log (∏ _α : w386538 Φ β r, (Q₂ : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by linarith [w268660]
  have hΓ : Real.log (Fintype.card (w502244.Box fun _ : w386538 Φ β r => Q)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hc : Fintype.card (w502244.Box fun _ : w386538 Φ β r => Q) = Q ^ Fintype.card (w386538 Φ β r) := by
      simp [w502244.Box, Fintype.card_pi, ZMod.card]
    rw [hc]
    push_cast
    rw [Real.log_pow]
    have h0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
    have hT' : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Fintype.card (w386538 Φ β r) : ℕ) : ℝ) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * sc.T ^ (1 / 1000 : ℝ)) :=
          mul_le_mul hM (by linarith) h0 hT'
      _ ≤ sc.T ^ (1 / 100 : ℝ) := w152004 w890153
  have w238992 := v173046.w234445 (q' := fun _ => Q₂) w890153 (some (w592841 v)) (2 * r : ℝ≥0) w351038
    (w889322.smul ρ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)) (fun γ => v173046.lift γ) w599185 w423175 hΓ hM
  have w469865 := w196144 w238992 (ρ⁻¹)
  set x₂ := w803705 (β := β) (some (w592841 v)) Q₂ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322) with hx₂
  set w296434 := w803705 (β := β) (some (w592841 v)) w397086 (w889322.v361912 fun x => (ζ x).tow889322) with hxo
  set pa : w889322 w (w502244.Box fun _ : w386538 Φ β r => Q) :=
    w889322.smul ρ⁻¹ (v173046.w968287 ((w021946 β r : ℝ≥0) + (2 * r : ℝ≥0)) fun γ => v173046.lift γ) with hpa
  have w850461 : Le w961946 x₂ w296434 _ := w110546
  have w973044 : Le (fun Z γ => v173046.w177996 Z (v173046.lift γ)) x₂ pa _ := w469865
  have hc1 := v455543
    (w854150 w850461 (w650351 (Φ := w502244.Box fun _ : w386538 Φ β r => Q)))
    (v663963 Prod.fst (w668252 (Φ := w502244.Box fun _ : w386538 Φ β r => w397086)) pa)
  have w752278 : w623087 (add (v663963 Prod.fst (w668252 (Φ := w502244.Box fun _ : w386538 Φ β r => w397086)) pa)
      (v663963 Prod.snd (w650351 (Φ := w502244.Box fun _ : w386538 Φ β r => Q)) w296434))
      (add (v663963 Prod.snd (w650351 (Φ := w502244.Box fun _ : w386538 Φ β r => Q)) w296434)
      (v663963 Prod.fst (w668252 (Φ := w502244.Box fun _ : w386538 Φ β r => w397086)) pa)) 0 := by
    intro X _
    show dist (_ ⊞₂ _) (_ ⊞₂ _) ≤ 0
    rw [w661912, dist_self]
  have w009678 := w958393 (v455543
    (w854150 w973044 (w668252 (Φ := w502244.Box fun _ : w386538 Φ β r => w397086)))
    (v663963 Prod.snd (w650351 (Φ := w502244.Box fun _ : w386538 Φ β r => Q)) w296434)) w752278
  have hcomp := w172352 hc1 w009678
  have w000881 := hcomp.2 A (fun o => (B' o, Z o)) hU
  have hlift : w851296 w.A.tow058570 (fun o => v173046.lift (B' o)) = w851296 w.A.tow058570 B' := by
    refine w715882 (fun ω ω' h => by simp only [h]) (fun ω ω' h => ?_)
    funext α
    have h1 := congrFun h α
    simp only [v173046.lift, Nat.cast_inj] at h1
    exact ZMod.val_injective _ h1
  have w401770 : (ρ : ℝ≥0) ≠ 0 := by
    rw [w782590]; unfold w288658; positivity
  have w167635 : (add (v663963 Prod.snd (w650351 (Φ := w502244.Box fun _ : w386538 Φ β r => Q)) w296434)
      (v663963 Prod.fst (w668252 (Φ := w502244.Box fun _ : w386538 Φ β r => w397086)) pa)).Y
        (fun o => (B' o, Z o)) = w296434.Y Z ⊞₂ w851296 w.A.tow058570 B' := by
    show w296434.Y (fun o => Z o) ⊞₂ pa.Y (fun o => B' o) = _
    congr 1
    show ρ⁻¹ • (((w021946 β r : ℝ≥0) + (2 * r : ℝ≥0)) • w851296 w.A.tow058570 fun o => v173046.lift (B' o)) = _
    have hsum : (w021946 β r : ℝ≥0) + (2 * r : ℝ≥0) = ρ := by rw [w782590]; push_cast [w288658]; ring
    rw [hsum, smul_smul, inv_mul_cancel₀ w401770, one_smul, hlift]
  rw [w167635] at w000881
  set V : w131897 → (w502244.Box fun _ : w386538 Φ β r => Q) × (w502244.Box fun _ : w386538 Φ β r => w397086) :=
    fun o => (B' o, Z o) with hV
  set X₁ : w131897 → w502244.Box fun _ : w386538 Φ β r => Q₂ :=
    fun o => v173046.w177996 (w961946 (A o) (Z o)) (v173046.lift (B' o)) with hX₁
  set X₂ : w131897 → w502244.Box fun _ : w386538 Φ β r => Q₂ := fun o => w961946 (A o) (w961946 (B' o) (Z o)) with hX₂
  have w534626 : w369767 X₁ := by
    have := w686590 (A := A) (V := V) hU
      (fun d α => (((d.2 α).val : ℕ) : ZMod Q₂) + (((d.1 α).val : ℤ) : ZMod Q₂))
    convert this using 2 with o
    funext α
    simp only [X₁, V, v173046.w177996, w961946, v173046.lift, Pi.add_apply]
    ring
  have w861297 : w369767 X₂ := by
    have := w686590 (A := A) (V := V) hU (fun d α => (((w961946 d.1 d.2 α).val : ℕ) : ZMod Q₂))
    convert this using 2 with o
    funext α
    rfl
  have w406998 : w369767 V := ((w250976 (E := A) (E' := V)).1 hU).2.1
  have w721131 : ∀ α : w386538 Φ β r, w369767 fun o => (B' o α, Z o α) := by
    let e : (w502244.Box fun _ : w386538 Φ β r => Q) × (w502244.Box fun _ : w386538 Φ β r => w397086) ≃
        (∀ _ : w386538 Φ β r, ZMod Q × ZMod w397086) :=
      { toFun := fun p α => (p.1 α, p.2 α)
        invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
        left_inv := fun p => rfl
        right_inv := fun f => rfl }
    have h1 : w369767 fun o α => (B' o α, Z o α) := w369767.comp w406998 (w080701.w546029 e)
    exact ((w834876 (E := fun α o => (B' o α, Z o α))).1 h1).1
  have hsub : ∀ o, X₁ o ≠ X₂ o → ∃ α, Q ≤ (B' o α).val + (Z o α).val := by
    intro o ho
    by_contra hn
    simp only [not_exists, not_le] at hn
    apply ho
    funext α
    have hz : (Z o α).val < Q := lt_of_lt_of_le (ZMod.val_lt _) (by exact_mod_cast w809369)
    have w808970 : (((Z o α).val : ZMod Q)).val = (Z o α).val := ZMod.val_natCast_of_lt hz
    have w081924 : (B' o α + ((Z o α).val : ZMod Q)).val = (B' o α).val + (Z o α).val := by
      rw [ZMod.val_add_of_lt (by rw [w808970]; exact hn α), w808970]
    simp only [X₁, X₂, v173046.w177996, w961946, v173046.lift, w081924]
    push_cast
    ring
  have w069565 : v780494 (fun o => X₁ o ≠ X₂ o) ≤ M * w397086 / Q := by
    calc v780494 (fun o => X₁ o ≠ X₂ o) ≤ v780494 (fun o => ∃ α, Q ≤ (B' o α).val + (Z o α).val) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ α, v780494 (fun o => Q ≤ (B' o α).val + (Z o α).val) := w820180 _
      _ ≤ ∑ _α : w386538 Φ β r, (w397086 : ℝ) / Q :=
          Finset.sum_le_sum fun α _ => w502244.w561867.w664886 _ _ (w721131 α)
      _ = M * w397086 / Q := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have w597882 := w171939 ρ⁻¹ (v173046.w201624 (q' := fun _ => Q₂) (some (w592841 v)) (2 * r : ℝ≥0)
    (w889322.smul ρ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)) w414577)
  have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w551961 : 0 ≤ M * w397086 / Q := by positivity
  have hτ1 : M * w397086 / Q ≤ 1 := (div_le_one w307765).2 w071167
  have hm := w597882 X₁ X₂ w534626 w861297 _ w551961 hτ1 w069565
  have w887066 : ((ρ : ℝ≥0) : ℝ) = (w288658 β r : ℝ) := by rw [w782590]; rfl
  have w157310 : (0 : ℝ) < (w288658 β r : ℝ) := by
    have : (0 : ℝ) < ((ρ : ℝ≥0) : ℝ) := by positivity
    rwa [w887066] at this
  have hinv : ((ρ⁻¹ : ℝ≥0) : ℝ) = (w288658 β r : ℝ)⁻¹ := by rw [NNReal.coe_inv, w887066]
  have hsum : ((w021946 β r : ℝ) + ((2 * (r : ℝ≥0) : ℝ≥0) : ℝ)) = (w288658 β r : ℝ) := by
    push_cast [w288658]; ring
  rw [← w357003] at w000881
  have hm' : dist (x₂.Y X₁) (x₂.Y X₂) ≤ 2 * w001460 (M * w397086 / Q) S := by
    refine hm.trans (le_of_eq ?_)
    rw [hinv, hsum]
    field_simp
    ring
  have w597734 : dist (x₂.Y A ⊞₂ (w296434.Y Z ⊞₂ w851296 w.A.tow058570 B'))
      (x₂.Y X₁ ⊞₂ (w296434.Y Z ⊞₂ w851296 w.A.tow058570 B')) ≤
      2 * w648824.v670591 sc 1 * Real.sqrt M + 8 * w001460 (sc.T ^ (-3 : ℝ)) S + 2 * w648824.v670591 sc 5 / (w288658 β r : ℝ) := by
    refine w000881.trans (le_of_eq ?_)
    rw [hinv, w887066]
    field_simp
    ring
  have w046396 := w933315 (x₂.Y X₁) (w296434.Y Z ⊞₂ w851296 w.A.tow058570 B') (x₂.Y X₂)
    (w296434.Y Z ⊞₂ w851296 w.A.tow058570 B')
  rw [dist_self, add_zero] at w046396
  have w631905 := dist_triangle (x₂.Y A ⊞₂ (w296434.Y Z ⊞₂ w851296 w.A.tow058570 B'))
    (x₂.Y X₁ ⊞₂ (w296434.Y Z ⊞₂ w851296 w.A.tow058570 B')) (x₂.Y X₂ ⊞₂ (w296434.Y Z ⊞₂ w851296 w.A.tow058570 B'))
  linarith

end w920300.v468098.w990366.w027765
