module

public import P.M04396
public import P.M63696
public import P.M08298
public import P.M18884
public import P.M67785
public import P.M88786
public import P.M31719
public import P.M24298
public import P.M83637

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w991946

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

private theorem w999614 {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → Type} [∀ i, Fintype (Z i)]
    [∀ i, DecidableEq (Z i)] (α : ι) (P : Z α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun b : (∀ i, Z i) => P (b α)).card * Fintype.card (Z α) =
      (Finset.univ.filter P).card * Fintype.card (∀ i, Z i) := by
  have w181343 : (Finset.univ.filter fun b : (∀ i, Z i) => P (b α)) =
      Fintype.piFinset (Function.update (fun i => (Finset.univ : Finset (Z i))) α (Finset.univ.filter P)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i = α
      · subst hi; simpa using h
      · simp [Function.update_of_ne hi]
    · intro h
      simpa using h α
  rw [w181343, Fintype.card_piFinset, Fintype.card_pi,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ α),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ α) (fun i => Fintype.card (Z i))]
  simp only [Function.update_self]
  rw [Finset.prod_congr rfl (g := fun i => Fintype.card (Z i)) (fun i hi => by
    rw [Function.update_of_ne (by simpa using hi)]; rfl)]
  ring

private theorem w741048 {Q m : ℕ} [NeZero Q] :
    (Finset.univ.filter fun x : ZMod Q => Q < x.val + m).card ≤ m := by
  have hinj : Set.InjOn (fun x : ZMod Q => x.val + m - Q)
      (Finset.univ.filter fun x : ZMod Q => Q < x.val + m : Set (ZMod Q)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    apply ZMod.val_injective
    simp only at hxy
    omega
  calc _ ≤ (Finset.range m).card := Finset.card_le_card_of_injOn _ (fun x hx => by
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_coe,
            Finset.mem_range] at hx ⊢
          have := ZMod.val_lt x
          omega) hinj
    _ = m := Finset.card_range m

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

omit [Fintype σ] [DecidableEq σ] in
private theorem w126060 {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun b : (∀ α, ZMod (Q α)) => w961946 b d :=
  (Equiv.addRight fun α => (((d α).val : ℕ) : ZMod (Q α))).bijective

private theorem w925179 (hT : w841544 sc) {M S c : ℝ} (hM1 : M = 0 ∨ 1 ≤ M) (hM : M ≤ 2 * sc.T ^ (1 / 1000 : ℝ))
    (hS0 : 0 ≤ S) (hS : S ≤ M * sc.T ^ (1 / 1000 : ℝ)) (hc0 : 0 ≤ c) (hc : c ≤ 25 / sc.T) :
    2 * (M * c) + 8 * w001460 (M * sc.T ^ (-4 : ℝ)) S ≤ v670591 sc 1 * √M := by
  have w754179 : (1 : ℝ) ≤ (10 : ℝ) ^ 5000 := one_le_pow₀ (by norm_num)
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans w754179 hT.1
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  rcases hM1 with h0 | h1
  · subst h0
    simp [w001460, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)]
  have w646646 : (0 : ℝ) ≤ M := le_trans zero_le_one h1
  have w254762 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have w463283 : M ≤ sc.T := by
    have := w920300.w648824.w261272.w341620 hT
    have := Real.rpow_nonneg w404670.le (1 / 1000 : ℝ)
    linarith
  set τ := M * sc.T ^ (-4 : ℝ) with w357142
  have w551961 : 0 ≤ τ := mul_nonneg w646646 (Real.rpow_nonneg w404670.le _)
  have w363802 : τ ≤ sc.T ^ (-3 : ℝ) := by
    have w694113 : sc.T * sc.T ^ (-4 : ℝ) = sc.T ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = 1 + -4 by norm_num, Real.rpow_add w404670, Real.rpow_one]
    rw [← w694113]
    exact mul_le_mul_of_nonneg_right w463283 (Real.rpow_nonneg w404670.le _)
  have w462571 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-1 : ℝ) := by
    have h := Real.rpow_le_rpow w551961 w363802 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul w404670.le] at h
    refine h.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have w438600 : τ * S ≤ sc.T ^ (-1 : ℝ) := by
    have hS2 : S ≤ sc.T * sc.T := hS.trans (mul_le_mul w463283 w254762 (Real.rpow_nonneg w404670.le _) w404670.le)
    have e1 : sc.T ^ (-3 : ℝ) * (sc.T * sc.T) = sc.T ^ (-1 : ℝ) := by
      rw [show (-1 : ℝ) = -3 + 1 + 1 by norm_num, Real.rpow_add w404670, Real.rpow_add w404670, Real.rpow_one]
      ring
    rw [← e1]
    exact mul_le_mul w363802 hS2 hS0 (Real.rpow_nonneg w404670.le _)
  have w117673 : (sc.T ^ (-(1 / 2) : ℝ)) ^ 2 = sc.T ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have hk : w001460 τ S ≤ 2 * sc.T ^ (-(1 / 2) : ℝ) := by
    unfold w001460
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, w117673]
    have h4 : (0 : ℝ) ≤ sc.T ^ (-1 : ℝ) := Real.rpow_nonneg w404670.le _
    nlinarith
  have w526117 : M * c ≤ 50 * sc.T ^ (-(1 / 2) : ℝ) := by
    have hsq : sc.T ^ (1 / 1000 : ℝ) * sc.T⁻¹ ≤ sc.T ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add w404670]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    calc M * c ≤ (2 * sc.T ^ (1 / 1000 : ℝ)) * (25 / sc.T) :=
          mul_le_mul hM hc hc0 (mul_nonneg (by norm_num) (Real.rpow_nonneg w404670.le _))
      _ = 50 * (sc.T ^ (1 / 1000 : ℝ) * sc.T⁻¹) := by ring
      _ ≤ 50 * sc.T ^ (-(1 / 2) : ℝ) := by linarith
  have w911673 : (1000 : ℝ) ≤ sc.T ^ (1 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (1000 : ℝ) ^ (6 : ℕ))
      (le_trans (by rw [show (1000 : ℝ) ^ (6 : ℕ) = 10 ^ 18 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1 : (1000 : ℝ) ^ (6 : ℕ) ≤ sc.T) (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hsplit : sc.T ^ (-(1 / 2) : ℝ) = sc.T ^ (-(1 / 3) : ℝ) * (sc.T ^ (1 / 6 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg w404670.le, ← Real.rpow_add w404670]; norm_num
  have w032394 : v670591 sc 1 = sc.T ^ (-(1 / 3) : ℝ) := by unfold v670591; norm_num
  have hsq : 1 ≤ √M := Real.one_le_sqrt.mpr h1
  have w076856 : 0 ≤ sc.T ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg w404670.le _
  have hinv : (sc.T ^ (1 / 6 : ℝ))⁻¹ ≤ 1 / 1000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; exact w911673
  have w137697 : 116 * sc.T ^ (-(1 / 2) : ℝ) ≤ sc.T ^ (-(1 / 3) : ℝ) := by
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hinv w076856
    nlinarith
  rw [w032394]
  calc 2 * (M * c) + 8 * w001460 τ S ≤ 116 * sc.T ^ (-(1 / 2) : ℝ) := by
        have := Real.rpow_nonneg w404670.le (-(1 / 2) : ℝ); linarith
    _ ≤ sc.T ^ (-(1 / 3) : ℝ) := w137697
    _ ≤ sc.T ^ (-(1 / 3) : ℝ) * √M := le_mul_of_one_le_right w076856 hsq

private theorem w875664 (hT : w841544 sc) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (hq : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α) :
    ((Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
        w961946 (w961946 p.1 p.2.1) p.2.2 ≠ w961946 p.1 (w961946 p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * sc.T ^ (-4 : ℝ)) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := by
  classical
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  set A : σ → Finset ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) := fun α =>
    Finset.univ ×ˢ ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α) ×ˢ Finset.univ)
    with w948971
  have hsub : (Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
      w961946 (w961946 p.1 p.2.1) p.2.2 ≠ w961946 p.1 (w961946 p.2.1 p.2.2)) ⊆ Finset.univ.biUnion A := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, w948971, Finset.mem_product, Finset.mem_filter]
    by_contra hcon
    have w264725 : ∀ α, (p.2.1 α).val + q α ≤ Q α := fun α => not_lt.mp fun h => hcon ⟨α, by simp [h]⟩
    apply hp
    funext α
    have hlt : (p.2.1 α).val + (p.2.2 α).val < Q α := by
      have h1 := w264725 α
      have h2 := ZMod.val_lt (p.2.2 α)
      omega
    have hd : (((p.2.2 α).val : ℕ) : ZMod (Q α)).val = (p.2.2 α).val := by
      rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have h1 : (p.2.1 α + (((p.2.2 α).val : ℕ) : ZMod (Q α))).val = (p.2.1 α).val + (p.2.2 α).val := by
      rw [ZMod.val_add_of_lt (by rw [hd]; exact hlt), hd]
    simp only [w961946]
    rw [h1]
    push_cast
    ring
  have hA : ∀ α, ((A α).card : ℝ) ≤ sc.T ^ (-4 : ℝ) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := by
    intro α
    have hc := w999614 (Z := fun α => ZMod (Q α)) α (fun x : ZMod (Q α) => Q α < x.val + q α)
    have ht := w741048 (Q := Q α) (m := q α)
    rw [ZMod.card] at hc
    have hc' : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) * Q α ≤
        q α * Fintype.card (∀ α, ZMod (Q α)) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hc
      simp only [Nat.cast_mul] at this
      rw [this]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
    have w332728 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have w679150 : (q α : ℝ) ≤ Q α * sc.T ^ (-4 : ℝ) := by
      rw [Real.rpow_neg w404670.le, show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [le_mul_inv_iff₀ (by positivity)]
      exact hq α
    have hfb : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) ≤
        sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α)) := by
      have h3 : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) * Q α ≤
          (sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α))) * Q α := by
        calc _ ≤ _ := hc'
          _ ≤ (Q α * sc.T ^ (-4 : ℝ)) * Fintype.card (∀ α, ZMod (Q α)) :=
            mul_le_mul_of_nonneg_right w679150 (by positivity)
          _ = _ := by ring
      exact le_of_mul_le_mul_right h3 w332728
    simp only [w948971, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    have h0 : (0 : ℝ) ≤ Fintype.card (∀ α, ZMod (Q₀ α)) := by positivity
    have h4 : (0 : ℝ) ≤ Fintype.card (∀ α, ZMod (q α)) := by positivity
    calc (Fintype.card (∀ α, ZMod (Q₀ α)) : ℝ) *
          (((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) *
            Fintype.card (∀ α, ZMod (q α)))
        ≤ (Fintype.card (∀ α, ZMod (Q₀ α)) : ℝ) *
          ((sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α))) * Fintype.card (∀ α, ZMod (q α))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfb h4) h0
      _ = _ := by ring
  calc _ ≤ ((Finset.univ.biUnion A).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((A α).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _α : σ, sc.T ^ (-4 : ℝ) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := Finset.sum_le_sum fun α _ => hA α
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem w358042 (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) (y : w889322 w (∀ α, ZMod (q α))) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    [∀ α, NeZero (Q α)] (w002768 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.w514595 sc (Q₀ α) (p α))
    (h₀ : Le w961946 (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) y (δ * √(Fintype.card σ)))
    (hq : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α) (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (J : ∀ α, w.w514595 sc (Q α) (p α)) :
    Le w961946 (w889322.v361912 fun α => (J α).tow223076.tow889322) y ((δ + 2 * v670591 sc 1) * √(Fintype.card σ)) := by
  classical
  have hj := w920300.w505899.w729184 (Q₀ := Q₀) (Q := Q)
  have hMod := w206569.w992261 hT hσ w002768 J₀ (le_refl (∑ α, Real.log (Q₀ α)))
  have hn := w920300.w505899.w303273 hT hQ w002768 J₀ J
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w242663 : (0 : ℝ) ≤ Fintype.card σ * sc.T ^ (-4 : ℝ) := by positivity
  have hτ₁ : (Fintype.card σ : ℝ) * sc.T ^ (-4 : ℝ) ≤ 1 := by
    have w348468 : (0 : ℝ) < sc.T := by linarith
    have w951793 : 2 * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      have := w261272.w341620 hT
      have := Real.rpow_nonneg w348468.le (1 / 1000 : ℝ)
      linarith
    calc (Fintype.card σ : ℝ) * sc.T ^ (-4 : ℝ) ≤ sc.T * sc.T ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right (hσ.trans w951793) (by positivity)
      _ = sc.T ^ (1 + -4 : ℝ) := by rw [Real.rpow_add w348468, Real.rpow_one]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have hτ : ((Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
        w961946 (w961946 p.1 p.2.1) p.2.2 ≠ w961946 p.1 (w961946 p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * sc.T ^ (-4 : ℝ)) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) :=
    w875664 hT hq
  have key := v477383.w975252 (w654877 := ∀ α, ZMod (Q₀ α)) (Γ := ∀ α, ZMod (Q₀ α)) (Γ' := ∀ α, ZMod (Q α))
    (Δ := ∀ α, ZMod (q α)) (act := fun b d => w961946 b d) (act' := fun b d => w961946 b d)
    (j := fun a => w961946 a.1 a.2) (ξ := w889322.v361912 fun α => (J₀ α).tow223076.tow889322)
    (w005195 := w889322.v361912 fun α => (J α).tow223076.tow889322) (y := y)
    (fun d => w126060 d) hj 1 hn hMod w242663 hτ₁ (by convert hτ) h₀
  refine w879698 key ?_
  have hM1 : (Fintype.card σ : ℝ) = 0 ∨ 1 ≤ (Fintype.card σ : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h | h
    · left; simp [h]
    · right; exact_mod_cast h
  have hS0 : (0 : ℝ) ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => w002768 α
      _ = (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  set v := sc.T⁻¹ with w573381
  have w961853 : 0 < v := inv_pos.mpr w404670
  have w674706 : v * sc.T = 1 := inv_mul_cancel₀ w404670.ne'
  have hv1 : v ≤ 1 / 100 := by
    rw [w573381, one_div]; exact inv_anti₀ (by norm_num) sc.w487912
  have w216720 : (sc.T ^ 4)⁻¹ = v ^ 4 := by rw [w573381, inv_pow]
  have w509497 : sc.τ ≤ v ^ 4 := by
    have h2 : sc.e / sc.T ≤ v := by
      rw [div_eq_mul_inv, ← w573381]
      have := sc.w174030
      calc sc.e * v ≤ 1 * v := mul_le_mul_of_nonneg_right (this.trans (by
            rw [one_div]; exact inv_le_one_of_one_le₀ w857782)) w961853.le
        _ = v := one_mul v
    exact sc.w840497.trans (pow_le_pow_left₀ (div_nonneg sc.w126749.le w404670.le) h2 4)
  have hf : w176568 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T ≤ 3 * (2 * v) := by
    rw [w216720]
    have hx0 : 0 ≤ 2 * v ^ 4 + sc.τ := by have := sc.w282656; positivity
    have hx3 : 2 * v ^ 4 + sc.τ ≤ 3 * v ^ 4 := by linarith
    have w085552 : v ^ 4 ≤ v ^ 2 * (1 / 100) ^ 2 := by
      rw [show v ^ 4 = v ^ 2 * v ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w961853.le hv1 2) (by positivity)
    apply w101608 hx0 (by positivity)
    · nlinarith
    · nlinarith
    · have hs : √(2 * v ^ 4 + sc.τ) * sc.T ≤ 1 := by
        have hle : 2 * v ^ 4 + sc.τ ≤ v ^ 2 := by nlinarith
        have h1 : √(2 * v ^ 4 + sc.τ) ≤ v := by
          calc √(2 * v ^ 4 + sc.τ) ≤ √(v ^ 2) := Real.sqrt_le_sqrt hle
            _ = v := Real.sqrt_sq w961853.le
        calc √(2 * v ^ 4 + sc.τ) * sc.T ≤ v * sc.T := mul_le_mul_of_nonneg_right h1 w404670.le
          _ = 1 := w674706
      calc (2 * v ^ 4 + sc.τ) * sc.T = √(2 * v ^ 4 + sc.τ) * (√(2 * v ^ 4 + sc.τ) * sc.T) := by
            rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √(2 * v ^ 4 + sc.τ) * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = √(2 * v ^ 4 + sc.τ) := mul_one _
  have he : 50 * sc.e ≤ v := by
    have w739633 : sc.T ^ (-20 : ℝ) ≤ sc.T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have h2 : sc.T ^ (-2 : ℝ) = v ^ 2 := by
      rw [Real.rpow_neg w404670.le, w573381, inv_pow]; norm_cast
    have : v ^ 2 ≤ v * (1 / 100) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hv1 w961853.le
    linarith [hT.2.2]
  have hc0 : (0 : ℝ) ≤ 50 * sc.e + 4 * w176568 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := by
    have := sc.w126749; unfold w176568; positivity
  have hc : 50 * sc.e + 4 * w176568 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T ≤ 25 / sc.T := by
    rw [div_eq_mul_inv, ← w573381]; linarith
  have hb := w925179 hT hM1 hσ hS0 hS hc0 hc
  have w354342 : (δ + 2 * v670591 sc 1) * √(Fintype.card σ : ℝ) =
      δ * √(Fintype.card σ : ℝ) + v670591 sc 1 * √(Fintype.card σ : ℝ) + v670591 sc 1 * √(Fintype.card σ : ℝ) := by ring
  rw [w354342]
  linarith

end w920300.w648824.w991946
