module
public import P.M03453
public import P.M82399
public import P.M67785
public import P.M14048
public import P.M88703
public import P.M23067
public import P.M22294
public import P.M61340
public import P.M45275
public import P.M61051
public import P.M31082
public import P.M48199
public import P.M72247
public import P.M37323
public import P.M83755

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w275768

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098 w920300.w142571

def w175096 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q Q₂ : ℕ} [NeZero w272274] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → h * sc.T ^ 2 * Q₂ ≤ Q → w683295 ≤ Real.log w272274 →
    Real.log w272274 ≤ US → 2 * Real.log w272274 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → w683295 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
      Le w961946 (w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322))
        (w889322.w780036 1 : w889322 w (w502244.Box fun _ : w386538 Φ β r => Q₂)) (C * w648824.v670591 sc 5 * Real.sqrt (Fintype.card (w386538 Φ β r))) ∧
      Le (fun a d => w961946 a (-d)) (w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322))
        (w889322.w780036 1 : w889322 w (w502244.Box fun _ : w386538 Φ β r => Q₂)) (C * w648824.v670591 sc 5 * Real.sqrt (Fintype.card (w386538 Φ β r)))

section Aux

variable {w : w883580.w178017}

private theorem w394943 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : w889322 w Γ}
    {y y' : w889322 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hact : act = act') (hy : ∀ X, y.Y X = y'.Y X)
    (hδ : δ ≤ δ') : Le act' ξ y' δ' := by
  subst hact
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun A X w611673 => ?_⟩
  rw [← hy X]
  exact (h2 A X w611673).trans hδ

private theorem w044754 {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ] {Q q : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
    {act : w502244.Box Q → w502244.Box q → w502244.Box Q} {ξ : w889322 w (w502244.Box Q)} {y : w889322 w (w502244.Box q)} :
    Le act ξ y 0 := by
  refine ⟨fun d => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩,
    fun A X _ => ?_⟩
  have hA : (fun o => act (A o) (X o)) = A := funext fun o => Subsingleton.elim _ _
  rw [hA, dist_self]

private theorem w167565 {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} {R R' o o' : ℝ} (h : w790130 y R o)
    (hy : ∀ X, y.Y X = y'.Y X) (hR : R ≤ R') (ho : o ≤ o') : w790130 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, by rw [← hy X]; exact hd.trans ho⟩

private theorem w511749 {Γ : Type} [Fintype Γ] : v542217 (v477383.v665726 : w889322 w Γ) 0 0 0 :=
  fun _ _ => ⟨0, IsRat.v665726 w.w727006, by simp [v477383.v665726]⟩


private theorem w723981 {sc : w816080} (w890153 : w648824.w841544 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ}
    {r : ℕ} {q Q Q₂ : ℕ} [NeZero q] [NeZero Q] [NeZero Q₂] (v : v617641) (w401770 : 0 < w288658 β r)
    (Y : w889322 w (w502244.Box fun _ : w386538 Φ β r => q))
    (g : w502244.Box (fun _ : w386538 Φ β r => Q₂) → w502244.Box (fun _ : w386538 Φ β r => Q₂))
    (hg : Function.Injective g) (hρ : (w021946 β r : ℝ) + 2 * r ≤ sc.T) (hQ : (Q₂ : ℝ) * sc.T ^ 4 ≤ Q)
    (hq : Real.log (∏ _α : w386538 Φ β r, (q : ℝ)) + Real.log (∏ _α : w386538 Φ β r, (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card (w502244.Box fun _ : w386538 Φ β r => Q₂)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun a d => w961946 a (g d)) (w803705 (β := β) v Q Y)
      (w889322.w780036 1 : w889322 w (w502244.Box fun _ : w386538 Φ β r => Q₂)) (w648824.v670591 sc 5) := by
  have w216720 : (0 : ℝ) ≤ sc.T ^ 4 := by have := sc.w487912; positivity
  have hE := v173046.w234445 (w := w) (q := fun _ : w386538 Φ β r => q) (q' := fun _ => Q) w890153 v
    (2 * r : ℝ≥0) (by push_cast; exact hρ) (w889322.smul (w288658 β r : ℝ≥0) Y) (fun γ => v173046.lift (g γ))
    (fun γ α => by
      have w573381 : ((g γ α).val : ℝ) ≤ Q₂ := by exact_mod_cast (ZMod.val_lt (g γ α)).le
      have habs : (|(v173046.lift (g γ) α : ℤ)| : ℝ) = ((g γ α).val : ℝ) := by
        unfold v173046.lift
        rw [Int.cast_natCast]
        exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [habs]
      exact le_trans (mul_le_mul_of_nonneg_right w573381 w216720) hQ) hq hΓ hnm
  have hS := w196144 hE ((w288658 β r : ℝ≥0)⁻¹)
  have he : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg (by linarith [sc.w487912]) _
  refine w394943 hS ?_ ?_ ?_
  · funext a d
    funext α
    simp [v173046.w177996, v173046.lift, w961946]
  · intro X
    have hinj : Function.Injective fun γ => v173046.lift (g γ) := by
      intro a b hab
      apply hg
      funext α
      have h1 := congrFun hab α
      simp only [v173046.lift, Nat.cast_inj] at h1
      exact ZMod.val_injective _ h1
    have hF : w851296 w.A.tow058570 (fun o => v173046.lift (g (X o))) = w851296 w.A.tow058570 X :=
      w715882 (fun ω ω' h => by show v173046.lift (g (X ω)) = v173046.lift (g (X ω')); rw [h]) (fun ω ω' h => hinj h)
    show ((w288658 β r : ℝ≥0)⁻¹) • ((((w021946 β r : ℕ) : ℝ≥0) + 2 * (r : ℝ≥0)) •
      w851296 w.A.tow058570 fun o => v173046.lift (g (X o))) = (1 : ℝ≥0) • w851296 w.A.tow058570 X
    rw [smul_smul, hF]
    congr 1
    have w713276 : (w288658 β r : ℝ≥0) ≠ 0 := by exact_mod_cast w401770.ne'
    rw [show ((w021946 β r : ℕ) : ℝ≥0) + 2 * (r : ℝ≥0) = (w288658 β r : ℝ≥0) by simp [w288658]]
    exact inv_mul_cancel₀ w713276
  · have w653026 : ((w288658 β r : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ w288658 β r := by exact_mod_cast w401770
      push_cast
      exact inv_le_one_of_one_le₀ this
    calc (((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * w648824.v670591 sc 5 ≤ 1 * w648824.v670591 sc 5 :=
          mul_le_mul_of_nonneg_right w653026 he
      _ = w648824.v670591 sc 5 := one_mul _

end Aux


set_option maxHeartbeats 800000 in
theorem w890895 : w175096 := by
  refine ⟨4000, 300, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q Q₂ _ _ _ R₀ hN hR w556976 hQ w020212 w778875 w528399 w100591 w777387 w056735
    hR₁ hR₂ J
  by_cases w646646 : Fintype.card (w386538 Φ β r) = 0
  · have : IsEmpty (w386538 Φ β r) := Fintype.card_eq_zero_iff.mp w646646
    rw [w646646, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    refine ⟨?_, ?_⟩
    · exact w044754 (σ := w386538 Φ β r) (Q := fun _ => Q) (q := fun _ => Q₂)
    · exact w044754 (σ := w386538 Φ β r) (Q := fun _ => Q) (q := fun _ => Q₂)
        (act := fun a d => w961946 a (-d))
  have hM1 : (1 : ℝ) ≤ Fintype.card (w386538 Φ β r) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr w646646
  have hE := hR.env
  have w401770 : 0 < w288658 β r := by
    have := hN.w879364
    unfold w288658
    omega
  set t : ℝ≥0 := Real.toNNReal (w841399 h * w288658 β r) with w467053
  obtain ⟨w102513, w523725, w112154, w626430⟩ := w614177 hE.w350050.1 hE.w935568 hE.w919198
  obtain ⟨hu0, w109153, w070823, w391890⟩ := w054082 hE.w350050.1
  set u : ℝ := sc.T ^ (1 / 1000 : ℝ) with hu
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w102513
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w743664 := sc.w935568
  have w417284 : (1 : ℝ) ≤ sc.G := w857782.trans w743664
  have w736210 : (0 : ℝ) < sc.G := lt_of_lt_of_le one_pos w417284
  have w529805 : sc.T ≤ sc.G ^ 2 := w743664.trans (le_self_pow₀ w417284 (by norm_num))
  set M : ℝ := (Fintype.card (w386538 Φ β r) : ℝ) with w357003
  have w344452 : M ≤ u := hE.w219237
  have w463283 : M ≤ sc.T := w344452.trans w070823
  have w839736 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have w522455 : Real.log w272274 ≤ u := w778875.trans hR.w716809
  have w797581 : Real.log Q₂ ≤ u := w056735.trans hR.w716809
  have w332728 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have w714690 : (Q : ℝ) ≤ w272274 := by
    have hF : (1 : ℝ) ≤ 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 := by
      have h1 : (1 : ℝ) ≤ 4 ^ w021946 β r := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ w021946 β r + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (w021946 β r)]
      have h3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    calc (Q : ℝ) = 1 * Q := (one_mul _).symm
      _ ≤ 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right hF w332728.le
      _ ≤ w272274 := w556976
  have w119461 : Real.log Q ≤ u := (Real.log_le_log w332728 w714690).trans w522455
  have hcard : Real.log (Fintype.card (w502244.Box fun _ : w386538 Φ β r => Q₂)) = M * Real.log Q₂ := by
    rw [show Fintype.card (w502244.Box fun _ : w386538 Φ β r => Q₂) = Q₂ ^ Fintype.card (w386538 Φ β r) by
      simp [w502244.Box, Fintype.card_pi, ZMod.card, Finset.prod_const]]
    rw [Nat.cast_pow, Real.log_pow]
  have w199363 : ∀ {L : ℝ}, L ≤ u → M * L ≤ u * u := fun hL =>
    (mul_le_mul_of_nonneg_left hL w839736).trans (mul_le_mul_of_nonneg_right w344452 hu0)
  have w726565 : u * u ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul w070823 w070823 hu0 w404670.le
  have w728137 : ∀ n : ℕ, Real.log (∏ _α : w386538 Φ β r, (n : ℝ)) = M * Real.log n := by
    intro n
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hβ := hN.w751549
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have w498171 : (r : ℝ) ≤ w021946 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ w021946 β r := Nat.le_ceil _
    have h2 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := mul_le_mul_of_nonneg_left hN.w496059 hr0
      linarith only [this, hr0]
    linarith only [h1, h2]
  have w758833 : (20 : ℝ) ≤ Θ := by
    have h1 := hR.w146718
    have h2 : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith only [hN.w496059]
    linarith only [h1, h2]
  have w671688 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith only [w758833]) (by norm_num)) hE.w412723
  have w887066 : (w288658 β r : ℝ) = w021946 β r + 2 * r := by simp [w288658]
  have w313956 : (w021946 β r : ℝ) + 2 * r ≤ sc.T := by
    have w076686 : (w021946 β r : ℝ) ≤ Θ := hR.w776342
    have h3 := mul_le_mul_of_nonneg_right w758833 (by linarith only [w758833] : (0 : ℝ) ≤ Θ)
    have e : Θ * Θ = Θ ^ 2 := by ring
    linarith only [w076686, h3, e, w671688, w498171, w758833]
  have w653026 : (1 : ℝ) ≤ w288658 β r := by rw [w887066]; linarith only [w498171, hr1]
  have w123418 : (w288658 β r : ℝ) ≤ sc.T := by rw [w887066]; exact w313956
  have w832663 : 0 < w841399 h * w288658 β r := by
    unfold w841399; have := hN.h_pos; positivity
  have ht : 0 < t := by rw [w467053]; exact Real.toNNReal_pos.mpr w832663
  have w733085 : (t : ℝ) = w841399 h * w288658 β r := Real.coe_toNNReal _ w832663.le
  have w415140 : sc.T ≤ (t : ℝ) := by
    rw [w733085]
    refine w112154.trans ?_
    unfold w841399
    have := hN.h_pos
    nlinarith only [w653026, this]
  have w018434 : 1 / sc.T ≤ w648824.v670591 sc 5 := by
    unfold w648824.v670591
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w307251 : sc.G ^ 2 ≤ R₀ / (t : ℝ) := by
    rw [le_div_iff₀ (by rw [w733085]; exact w832663), w733085]
    have e : sc.G ^ 2 * (w841399 h * w288658 β r) = w841399 h * w288658 β r * sc.G ^ 2 := by ring
    linarith only [e, hR₁]
  have htT : (1 / t : ℝ) ≤ w648824.v670591 sc 5 := (one_div_le_one_div_of_le w404670 w415140).trans w018434
  have w817782 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos w736210).trans (by linarith only)
  have w378882 : sc.T / (1 / sc.G ^ 2) = sc.T * sc.G ^ 2 := by field_simp
  have w406982 : Real.log (sc.T / (1 / sc.G ^ 2)) ≤ 3 * sc.G := by
    rw [w378882]
    have h2 : sc.T * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right w743664 (sq_nonneg sc.G)
      have e : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
      linarith only [this, e]
    calc Real.log (sc.T * sc.G ^ 2) ≤ Real.log (sc.G ^ 3) := Real.log_le_log (by positivity) h2
      _ = 3 * Real.log sc.G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * sc.G := by linarith only [w817782]
  have w262360 : 0 ≤ Real.log (sc.T / (1 / sc.G ^ 2)) := by
    apply Real.log_nonneg
    rw [w378882]
    exact one_le_mul_of_one_le_of_one_le w857782 (one_le_pow₀ w417284)
  have hQ₂ : (Q₂ : ℝ) * sc.T ^ 4 ≤ Q :=
    calc (Q₂ : ℝ) * sc.T ^ 4 = sc.T ^ 2 * (sc.T ^ 2 * Q₂) := by ring
      _ ≤ h * (sc.T ^ 2 * Q₂) := mul_le_mul_of_nonneg_right w523725 (by positivity)
      _ = h * sc.T ^ 2 * Q₂ := by ring
      _ ≤ Q := hQ
  have hq : Real.log (∏ _α : w386538 Φ β r, (w272274 : ℝ)) + Real.log (∏ _α : w386538 Φ β r, (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [w728137, w728137, w109153]
    linarith only [w199363 w522455, w199363 w119461, w391890]
  have hΓ : Real.log (Fintype.card (w502244.Box fun _ : w386538 Φ β r => Q₂)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    rw [hcard, w109153]
    linarith only [w199363 w797581, w391890, mul_nonneg hu0 hu0]
  obtain ⟨w169531, w546018, w956140, w479963, w549701⟩ := w830655 (T := sc.T) (G := sc.G) (M := M) (ρ := (w288658 β r : ℝ))
    (L := Real.log (sc.T / (1 / sc.G ^ 2))) w102513 w626430 w743664 w839736 w463283 w653026 w123418 w262360 w406982
  set K : ℝ := 10 ^ 4 * (M * (sc.G + 1) + 1) * Real.log (sc.G ^ 3) with hK
  obtain ⟨hK0, w343127, w285132⟩ := w168126 (T := sc.T) (G := sc.G) (M := M) (ρ := (w288658 β r : ℝ))
    w102513 w626430 w743664 w839736 w463283 w653026 w123418 hK
  have w441559 : sc.e ≤ (sc.T ^ 2)⁻¹ :=
    hE.w174030.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num)))
  obtain ⟨w116081, w092801⟩ := w834721 (M := M) w102513 w626430 w743664 w463283 sc.w126749.le w441559
  have hr : v477383.w142918 (sc.G ^ 20) (sc.G ^ 2) (1 / sc.G ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith only [le_self_pow₀ w417284 (show 20 ≠ 0 by norm_num), w102513, w743664]
    · linarith only [le_self_pow₀ w417284 (show 2 ≠ 0 by norm_num), w102513, w743664]
    · exact pow_le_pow_right₀ w417284 (by norm_num)
    · rw [← pow_mul]; exact pow_le_pow_right₀ w417284 (by norm_num)
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ w417284
    · rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ w417284 (by norm_num)) hE.w694232
  have hpi := w575884 (w := w) (sc := sc) J (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ w417284 (show 3 ≠ 0 by norm_num), w102513, w743664])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ w417284 (by norm_num)) hE.w694232) hK0 w546018 w343127 le_rfl
  have w039994 : ∀ i : Fin 3, w790130 (w803705 (β := β) (some (w592841 i)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322))
      (R₀ / t) (3 * w648824.v670591 sc 5) := by
    intro i
    have hH : Real.log (∏ _α : w386538 Φ β r, (w272274 : ℝ)) ≤ sc.T ^ 2 := by
      rw [w728137]; exact (w199363 w522455).trans w726565
    have hl := w920300.v468098.w414654.w298626 hr (some (w592841 i)) Q (Y := w889322.v361912 fun x => (J x).tow223076.tow889322)
      (σ := sc.T) hN.w879364 w857782 w529805 hH (w123418.trans w529805) w169531 w956140 w285132 hpi
    exact w167565 (w920300.w502244.w325189 hl) (fun _ => rfl) (w479963.trans w307251)
      (by linarith only [w116081, w018434])
  have w193870 : w790130 (w889322.w780036 1 : w889322 w (w502244.Box fun _ : w386538 Φ β r => Q₂)) (R₀ / t) (3 * w648824.v670591 sc 5) := by
    have hH : ∀ X : w131897 → w502244.Box (fun _ : w386538 Φ β r => Q₂), w369767 X →
        H (fun o => id (X o)) ≤ sc.T ^ 2 := by
      intro X hX
      have h1 : H X ≤ Real.log (Fintype.card (w502244.Box fun _ : w386538 Φ β r => Q₂)) := w357961.w075803.w110713.w093035 hX.1
      rw [hcard] at h1
      exact h1.trans ((w199363 w797581).trans w726565)
    have hz := v477383.w927296 hr (1 : ℝ≥0) (by simp only [NNReal.coe_one]; exact one_le_pow₀ w417284)
      (id : w502244.Box (fun _ : w386538 Φ β r => Q₂) → _) w857782 w529805 hH (by positivity) (by positivity)
      (w511749 (w := w))
    refine w167565 (w920300.w502244.w325189 hz) (fun X => w305512 _) ?_ ?_
    · have := w549701.trans w307251
      simp only [NNReal.coe_one]
      linarith only [this]
    · simp only [NNReal.coe_one]
      linarith only [w092801, w018434]
  have he : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg w404670.le _
  have key : ∀ g : w502244.Box (fun _ : w386538 Φ β r => Q₂) → w502244.Box (fun _ : w386538 Φ β r => Q₂),
      Function.Injective g →
      Le (fun a d => w961946 a (g d)) (w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322))
        (w889322.w780036 1 : w889322 w (w502244.Box fun _ : w386538 Φ β r => Q₂))
        (300 * w648824.v670591 sc 5 * Real.sqrt (Fintype.card (w386538 Φ β r))) := by
    intro g hg
    have w068746 : ∀ i : Fin 3, Le (fun a d => w961946 a (g d))
        (w803705 (β := β) (some (w592841 i)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322))
        (w889322.w780036 1 : w889322 w (w502244.Box fun _ : w386538 Φ β r => Q₂)) (w648824.v670591 sc 5) := fun i =>
      w723981 hE.w350050 _ w401770 _ g hg w313956 hQ₂ hq hΓ hE.w219237
    have hc := w322387 w073045 w993558 (by norm_num) ht (R := R₀) (R' := R₀)
      (ξ := fun i => w803705 (β := β) (some (w592841 i)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322))
      (y := fun _ => (w889322.w780036 1 : w889322 w (w502244.Box fun _ : w386538 Φ β r => Q₂))) w068746 w039994 (fun _ => w193870)
    have hn := w914079 w073045 w993558 (by norm_num) ht
      (R := R₀) (w889322.w780036 1 : w889322 w (w502244.Box fun _ : w386538 Φ β r => Q₂)) w193870
    have hfin := w958393 hc hn
    refine w879698 hfin ?_
    have hsq : 1 ≤ Real.sqrt (Fintype.card (w386538 Φ β r)) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hM1
    have w715732 : (100 : ℝ) / t ≤ 100 * w648824.v670591 sc 5 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htT (by norm_num)
    have w209487 : (22 : ℝ) / t ≤ 22 * w648824.v670591 sc 5 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htT (by norm_num)
    calc w648824.v670591 sc 5 + 20 * (3 * w648824.v670591 sc 5) + 100 / (t : ℝ) + 2 * (2 * (3 * w648824.v670591 sc 5) + 22 / (t : ℝ))
        ≤ 300 * w648824.v670591 sc 5 * 1 := by linarith
      _ ≤ 300 * w648824.v670591 sc 5 * Real.sqrt (Fintype.card (w386538 Φ β r)) := by gcongr
  exact ⟨key id Function.injective_id, key (fun d => -d) neg_injective⟩

end w920300.v468098.w275768
