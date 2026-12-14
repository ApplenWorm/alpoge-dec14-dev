module

public import P.M48366
public import P.M64267
public import P.M02454
public import P.M88786
public import P.M18884
public import P.M50030

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w087084

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017} {sc : w816080}

private theorem w956199 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : w889322 w Γ}
    {y : w889322 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') : Le act ξ y δ' :=
  ⟨h.1, fun A X w611673 => (h.2 A X w611673).trans hδ⟩

private theorem w179712 (hT : w841544 sc) {Q : ℕ} [NeZero Q] (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc Q a) : v477383.v974137 J.tow223076.tow889322 (Real.log Q) 8 (v670591 sc 1) := by
  have w857782 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    Real.one_le_rpow (by linarith [sc.w487912]) (by norm_num)
  have hpi := w992261 (σ := Unit) hT (by simpa using w857782) (Q := fun _ => Q) (fun _ => w869645)
    (a := fun _ => a) (fun _ => J) (S := Real.log Q) (by simp)
  intro X X' hX hX' τ h0 h1 hpr
  let f := (Equiv.funUnique Unit (ZMod Q)).symm
  have hu : ∀ Z : w131897 → ZMod Q, w369767 Z → w369767 (f ∘ Z) := fun Z w512847 => w512847.comp (w546029 f)
  have w713911 : v780494 (fun o => (f ∘ X) o ≠ (f ∘ X') o) ≤ τ := by
    have he : (fun o => (f ∘ X) o ≠ (f ∘ X') o) = fun o => X o ≠ X' o := by
      funext o; simp only [Function.comp, ne_eq, f.injective.eq_iff]
    rw [he]; exact hpr
  have h := hpi (f ∘ X) (f ∘ X') (hu X hX) (hu X' hX') τ h0 h1 w713911
  have hY : ∀ Z : w131897 → ZMod Q,
      (w889322.v361912 fun _ : Unit => J.tow223076.tow889322).Y (f ∘ Z) = J.tow223076.tow889322.Y Z := by
    intro Z
    show w381257 Finset.univ (fun α : Unit => J.tow223076.tow889322.Y fun o => (f ∘ Z) o α) = _
    rw [w352282.w191323 (Finset.mem_univ ()) (fun i _ hi => absurd (Subsingleton.elim i ()) hi)]
    congr 1
  rw [hY, hY] at h
  simpa using h

private theorem w798091 (Q q : ℕ) [NeZero Q] [NeZero q] :
    v527728 (fun p : ZMod Q × ZMod q => w549808 Q q p.1 p.2) := by
  intro c
  let e : {p : ZMod Q × ZMod q // w549808 Q q p.1 p.2 = c} ≃ ZMod q :=
    { toFun := fun p => p.1.2
      invFun := fun A => ⟨(c - ((A.val : ℕ) : ZMod Q), A), by simp [w549808]⟩
      left_inv := by
        rintro ⟨⟨B, A⟩, h⟩
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        rw [← h]; simp [w549808]
      right_inv := fun A => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private theorem w084408 {Q q q' : ℕ} [NeZero Q] [NeZero q] [NeZero q'] (w985840 : q' ≤ q) :
    ((Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        w549808 Q q' (w549808 Q q p.1 p.2.1) p.2.2 ≠ w549808 Q q p.1 (w549808 q q' p.2.1 p.2.2)).card : ℝ) ≤
      ((q' : ℝ) / q) * (Fintype.card (ZMod Q) * Fintype.card (ZMod q) * Fintype.card (ZMod q')) := by
  have hsub : (Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        w549808 Q q' (w549808 Q q p.1 p.2.1) p.2.2 ≠ w549808 Q q p.1 (w549808 q q' p.2.1 p.2.2)) ⊆
      (Finset.univ : Finset (ZMod Q)) ×ˢ ((Finset.univ.filter fun A : ZMod q => q ≤ A.val + q') ×ˢ
        (Finset.univ : Finset (ZMod q'))) := by
    rintro ⟨B, A, d⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, and_true]
    by_contra hlt
    apply hp
    have hd : d.val < q' := ZMod.val_lt d
    have w877104 : (((d.val : ℕ) : ZMod q)).val = d.val := by
      rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have hsum : (A + ((d.val : ℕ) : ZMod q)).val = A.val + d.val := by
      rw [ZMod.val_add_of_lt (by rw [w877104]; omega), w877104]
    simp only [w549808, hsum]
    push_cast; ring
  have hA : (Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card ≤ q' := by
    calc (Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card ≤ (Finset.Ico (q - q') q).card := by
          refine Finset.card_le_card_of_injOn (fun A => A.val) ?_ ?_
          · intro A hA
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
            simp only [Finset.mem_coe, Finset.mem_Ico]
            have := ZMod.val_lt A
            omega
          · intro A _ A' _ h; exact ZMod.val_injective q h
      _ = q' := by simp only [Nat.card_Ico]; omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ] at hc
  simp only [ZMod.card] at hc ⊢
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc' : ((Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        w549808 Q q' (w549808 Q q p.1 p.2.1) p.2.2 ≠ w549808 Q q p.1 (w549808 q q' p.2.1 p.2.2)).card : ℝ) ≤
      (Q : ℝ) * (q' * q') := by
    have h2 : Q * ((Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card * q') ≤ Q * (q' * q') :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA)
    exact_mod_cast hc.trans h2
  calc _ ≤ (Q : ℝ) * (q' * q') := hc'
    _ = (q' : ℝ) / q * (Q * q * q') := by field_simp

private theorem w754256 (hT : w841544 sc) {τ S : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-20 : ℝ))
    (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    v670591 sc 1 + 2 * (1 / sc.T) + v670591 sc 1 + 8 * w001460 τ S ≤ v670591 sc 2 := by
  have w004267 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) w004267
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w004267
  have w341115 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-3 : ℝ) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-20 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hτ (by norm_num)
      _ = sc.T ^ (-15 : ℝ) := by rw [← Real.rpow_mul w735590.le]; norm_num
      _ ≤ sc.T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w438600 : τ * S ≤ sc.T ^ (-3 : ℝ) := by
    calc τ * S ≤ sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul hτ hS hS0 (Real.rpow_nonneg w735590.le _)
      _ = sc.T ^ (-19 : ℝ) := by rw [← Real.rpow_add_one w735590.ne']; norm_num
      _ ≤ sc.T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w694113 : sc.T ^ (-3 : ℝ) = 1 / sc.T ^ 3 := by
    rw [Real.rpow_neg w735590.le, one_div]; norm_num
  have hk : w001460 τ S ≤ 1 / sc.T := by
    unfold w001460
    rw [show 1 / sc.T = √((1 / sc.T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [w694113] at w341115 w438600
    have h4 : 4 * (1 / sc.T ^ 3) ≤ (1 / sc.T) ^ 2 := by
      have w944431 : 0 < sc.T ^ 2 := by positivity
      have w828013 : sc.T ^ 3 = sc.T * sc.T ^ 2 := by ring
      rw [div_pow, one_pow, w828013, mul_one_div, div_le_div_iff₀ (by positivity) w944431]
      nlinarith
    linarith
  have h32 := w423526.w650363 hT
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 9 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos w735590 _
  have w000959 : sc.T = u ^ 9 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w735590.le]; norm_num
  have w037412 : v670591 sc 1 = (u ^ 3)⁻¹ := by
    unfold v670591
    rw [pow_one, Real.rpow_neg w735590.le, hu, ← Real.rpow_natCast, ← Real.rpow_mul w735590.le]; norm_num
  have w138878 : v670591 sc 2 = u⁻¹ := by
    unfold v670591
    rw [Real.rpow_neg w735590.le, hu]; norm_num
  have w109153 : 10 ≤ u := by
    by_contra h
    rw [not_le] at h
    have hlt : u ^ 9 < 10 ^ 9 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [w000959] at w004267
    exact (not_le.2 hlt) w004267
  have h3 : 3 * v670591 sc 1 ≤ v670591 sc 2 := by
    have hu2 : (3 : ℝ) ≤ u ^ 2 := by nlinarith
    have hu3 : 3 * u ≤ u ^ 3 := by nlinarith
    rw [w037412, w138878, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ hu0]
    linarith
  have w801486 : 0 ≤ v670591 sc 1 := by rw [w037412]; positivity
  have w754179 : 2 * (1 / sc.T) + 8 * (1 / sc.T) ≤ v670591 sc 1 := by
    have : 2 * (1 / sc.T) + 8 * (1 / sc.T) ≤ 32 / sc.T := by
      rw [div_eq_mul_one_div 32]; nlinarith [one_div_pos.2 w735590]
    linarith
  nlinarith

theorem w234383 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {a b : ℕ → ℝ → ℝ≥0},
    (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.w514595 sc Q a)
    (_J' : w.w514595 sc Q b) {Q₂ : ℕ} [NeZero Q₂] (w210099 : w.w514595 sc Q₂ a) {ζ : w551197 w sc q a} {ζ' : w551197 w sc q' b}, w464626 ζ → w464626 ζ' →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → w841544 sc →
    Le (w549808 q q') ζ.tow889322 ζ'.tow889322 (v670591 sc 2) := by
  refine ⟨20, ?_⟩
  intro w sc a b hab q q' Q _ _ _ J J' Q₂ _ J₂ ζ ζ' hζ hζ' w985840 w071167 w829011 w435889 w869645 hT
  have w004267 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w004267
  have w735590 : 0 < sc.T := by linarith
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w944487 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have w787238 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ w857782
  have w957931 : sc.T ^ 10 ≤ sc.T ^ 20 := pow_le_pow_right₀ w857782 (by norm_num)
  have w651162 : (q' : ℝ) ≤ q := le_trans (le_mul_of_one_le_right w944487.le w787238) w985840
  have w609449 : q' ≤ q := by exact_mod_cast w651162
  have w826017 : (q' : ℝ) * sc.T ^ 10 ≤ Q := by
    have h1 : (q' : ℝ) * sc.T ^ 10 ≤ q' * sc.T ^ 20 := mul_le_mul_of_nonneg_left w957931 w944487.le
    have h2 : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right w190203.le (one_le_pow₀ w857782)
    linarith
  have w399598 := w261272.w341620 hT
  have hr0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w735590.le _
  have w389186 : Real.log Q ≤ sc.T / 2 := by linarith
  have hle : Le (w549808 Q q') J.tow223076.tow889322 ζ'.tow889322 (v670591 sc 1) :=
    w809118.w803293 hab J J' w829011 w435889 J₂ hζ' w826017 w869645 hT
  have w640850 : ∀ d : ZMod q', Function.Bijective fun A : ZMod q => w549808 q q' A d :=
    fun d => (Equiv.addRight (((d.val : ℕ) : ZMod q))).bijective
  have w752278 : v477383.w623087 (v477383.w062687 1 Prod.fst
      (v477383.v663963 (fun p : ZMod Q × ZMod q => w549808 Q q p.1 p.2) (w798091 Q q) J.tow223076.tow889322))
      (v477383.w062687 1 Prod.fst (v477383.v663963 Prod.snd v477383.w650351 ζ.tow889322)) (1 / sc.T) := by
    intro P hP
    have hP' : w369767 fun o => ((P o).1, (P o).2) := hP
    have h := ζ.cell Q w071167 w389186 J (fun o => (P o).1) (fun o => (P o).2) hP'
    have w800729 : v156606 (fun o => (P o).1) (w136914 fun o => (P o).2) = fun o => w549808 Q q (P o).1 (P o).2 := by
      funext o; simp [w549808, v156606, w136914]
    rw [w800729] at h
    show dist (J.tow223076.tow889322.Y (fun o => w549808 Q q (P o).1 (P o).2) ⊞₂
        (1 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (P o).1))
      (ζ.tow889322.Y (fun o => (P o).2) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => (P o).1) ≤ 1 / sc.T
    rw [one_smul]
    exact h
  have w245098 := w179712 hT w869645 J
  have w725415 := w084408 (Q := Q) w609449
  have hτ1 : (q' : ℝ) / q ≤ 1 := by rw [div_le_one w190203]; exact w651162
  have hd := v477383.w975252 w640850 (w798091 Q q) 1 w752278 w245098 (div_nonneg w944487.le w190203.le) hτ1
    (by convert w725415 using 3; ext p; simp) hle
  refine w956199 hd (w754256 hT (div_nonneg w944487.le w190203.le) ?_ ?_ ?_)
  · rw [show sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ by rw [Real.rpow_neg w735590.le]; norm_cast]
    rw [div_le_iff₀ w190203, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
  · linarith

end w920300.w648824.w087084
