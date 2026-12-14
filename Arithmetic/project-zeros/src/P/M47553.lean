module

public import P.M04396
public import P.M63696
public import P.M08298
public import P.M60352
public import P.M88786
public import P.M33401
public import P.M63204
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383


private theorem w324958 (q p : ℕ) [NeZero q] [NeZero p] :
    (Finset.univ.filter fun x : ZMod q × ZMod p => q ≤ x.1.val + x.2.val).card ≤ p * p := by
  classical
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun x : ZMod q × ZMod p => q ≤ x.1.val + x.2.val)
    (t := Finset.range p ×ˢ Finset.range p)
    (fun x : ZMod q × ZMod p => (x.2.val, x.1.val + x.2.val - q)) (by
      intro x hx
      have hx' : q ≤ x.1.val + x.2.val := (Finset.mem_filter.1 hx).2
      have h1 := ZMod.val_lt x.1
      have h2 := ZMod.val_lt x.2
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      omega) (by
      intro x hx y hy hxy
      have hx' : q ≤ x.1.val + x.2.val := (Finset.mem_filter.1 hx).2
      have hy' : q ≤ y.1.val + y.2.val := (Finset.mem_filter.1 hy).2
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h3 : x.1.val = y.1.val := by omega
      exact Prod.ext (ZMod.val_injective _ h3) (ZMod.val_injective _ h1))
  simpa [Finset.card_product] using h

private theorem w676679 {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (p α)] (α : σ) :
    ((Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) ≤
      (p α : ℝ) / q α *
        (Fintype.card ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) : ℝ) := by
  classical
  let f : ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) →+ ZMod (q α) × ZMod (p α) :=
    ((Pi.evalAddMonoidHom (fun β => ZMod (q β)) α).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))).prod
      ((Pi.evalAddMonoidHom (fun β => ZMod (p β)) α).comp
        ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
  have hf : ∀ t, f t = (t.2.1 α, t.2.2 α) := fun t => rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨x, y⟩
    exact ⟨(0, Pi.single α x, Pi.single α y), by simp [hf]⟩
  set k := (Finset.univ.filter fun t => f t = 0).card with hk
  have w423081 : ∀ h, (Finset.univ.filter fun t => f t = h).card = k := fun h =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hsurj h) (hsurj 0)
  have hG : Fintype.card ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) =
      q α * p α * k := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp only [w423081, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, smul_eq_mul]
  have hS : (Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val).card =
      (Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val).card * k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f)
      (t := Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val) (by
        intro t ht
        simpa [hf] using ht)]
    rw [Finset.sum_const_nat]
    intro h hh
    rw [← w423081 h, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro t _
    constructor
    · exact fun h' => h'.2
    · intro h'
      refine ⟨?_, h'⟩
      have := (Finset.mem_filter.1 hh).2
      rw [hf] at h'
      subst h'
      exact this
  have hB := w324958 (q α) (p α)
  have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [hS, hG]
  push_cast
  have hB' : ((Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val).card : ℝ)
      ≤ p α * p α := by exact_mod_cast hB
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc _ ≤ (p α * p α : ℝ) * k := mul_le_mul_of_nonneg_right hB' w532320
    _ = _ := by field_simp

private theorem w874841 {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (p α)] :
    ((Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        w961946 (w961946 t.1 t.2.2) t.2.1 ≠ w961946 t.1 (w961946 t.2.1 t.2.2)).card : ℝ) ≤
      (∑ α, (p α : ℝ) / q α) * (Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α)) *
        Fintype.card (∀ α, ZMod (p α))) := by
  classical
  set G := (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))
  have hsub : (Finset.univ.filter fun t : G =>
        w961946 (w961946 t.1 t.2.2) t.2.1 ≠ w961946 t.1 (w961946 t.2.1 t.2.2)) ⊆
      Finset.univ.biUnion fun α => Finset.univ.filter fun t : G =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_biUnion]
    by_contra hno
    push Not at hno
    apply ht.2
    funext α
    have hlt : (t.2.1 α).val + (t.2.2 α).val < q α := by
      have := hno α (Finset.mem_univ _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
      exact this
    have hc : (t.2.2 α).val < q α := by omega
    simp only [w961946]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  have hcard : Fintype.card G = Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α)) *
      Fintype.card (∀ α, ZMod (p α)) := by
    simp only [G, Fintype.card_prod, mul_assoc]
  calc ((Finset.univ.filter fun t : G =>
        w961946 (w961946 t.1 t.2.2) t.2.1 ≠ w961946 t.1 (w961946 t.2.1 t.2.2)).card : ℝ)
      ≤ ((Finset.univ.biUnion fun α => Finset.univ.filter fun t : G =>
          q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((Finset.univ.filter fun t : G => q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ α, (p α : ℝ) / q α * (Fintype.card G : ℝ) :=
        Finset.sum_le_sum fun α _ => w676679 α
    _ = _ := by
        rw [← Finset.sum_mul, hcard]
        push_cast
        ring


variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem w570579 (hT : w841544 sc) : 6 * v670591 sc 1 ≤ w729643 sc := by
  have w216720 : (10 : ℝ) ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by norm_num) w216720
  have w857782 : 1 ≤ sc.T := le_trans (by norm_num) w216720
  have e1 : v670591 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold v670591; norm_num
  have w694113 : w729643 sc = sc.T ^ (8 / 27 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) := by
    unfold w729643 v670591
    rw [← Real.rpow_add w404670]
    norm_num
  have w911673 : (6 : ℝ) ≤ sc.T ^ (8 / 27 : ℝ) := by
    have w462571 : (sc.T ^ (8 / 27 : ℝ)) ^ (4 : ℕ) = sc.T ^ (32 / 27 : ℝ) := by
      rw [← Real.rpow_mul_natCast w404670.le]
      norm_num
    have w112245 : (6 : ℝ) ^ (4 : ℕ) ≤ (sc.T ^ (8 / 27 : ℝ)) ^ (4 : ℕ) := by
      rw [w462571]
      calc (6 : ℝ) ^ (4 : ℕ) ≤ sc.T := le_trans (by norm_num) w216720
        _ = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ sc.T ^ (32 / 27 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).1 w112245
  rw [e1, w694113]
  exact mul_le_mul_of_nonneg_right w911673 (by positivity)

private theorem w558118 (hT : w841544 sc) {M τ S : ℝ} (hM : M = 0 ∨ 1 ≤ M) (w551961 : 0 ≤ τ)
    (hτ : τ ≤ M * (sc.T ^ 10)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    8 * w001460 τ S ≤ v670591 sc 1 * √M := by
  have w216720 : (10 : ℝ) ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by norm_num) w216720
  have w857782 : 1 ≤ sc.T := le_trans (by norm_num) w216720
  have he0 : 0 ≤ v670591 sc 1 := by unfold v670591; positivity
  have w646646 : 0 ≤ M := by rcases hM with h | h <;> linarith
  have hinner : 64 * (3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ v670591 sc 1 ^ 2 * M := by
    rcases hM with h0 | h1
    · have : τ = 0 := le_antisymm (by rw [h0] at hτ; simpa using hτ) w551961
      rw [this, h0, Real.zero_rpow (by norm_num)]
      simp
    · have hinv : (sc.T ^ 10)⁻¹ = sc.T ^ (-10 : ℝ) := by
        rw [Real.rpow_neg w404670.le]
        norm_cast
      have w530139 : τ ^ ((3 : ℝ) / 4) ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
        calc τ ^ ((3 : ℝ) / 4) ≤ (M * sc.T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow w551961 (by rw [← hinv]; exact hτ) (by norm_num)
          _ = M ^ ((3 : ℝ) / 4) * (sc.T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) :=
              Real.mul_rpow w646646 (by positivity)
          _ = M ^ ((3 : ℝ) / 4) * sc.T ^ (-15 / 2 : ℝ) := by
              rw [← Real.rpow_mul w404670.le]
              norm_num
          _ ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc M ^ ((3 : ℝ) / 4) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
                _ = M := Real.rpow_one M
      have htS : τ * S ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
        calc τ * S ≤ (M * sc.T ^ (-10 : ℝ)) * sc.T :=
              mul_le_mul (by rw [← hinv]; exact hτ) hS hS0 (by positivity)
          _ = M * sc.T ^ (-9 : ℝ) := by
              rw [mul_assoc]
              congr 1
              calc sc.T ^ (-10 : ℝ) * sc.T = sc.T ^ (-10 : ℝ) * sc.T ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = sc.T ^ (-9 : ℝ) := by rw [← Real.rpow_add w404670]; norm_num
          _ ≤ M * sc.T ^ (-15 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)) w646646
      have w441559 : v670591 sc 1 ^ 2 = sc.T ^ (41 / 6 : ℝ) * sc.T ^ (-15 / 2 : ℝ) := by
        unfold v670591
        rw [← Real.rpow_mul_natCast w404670.le, ← Real.rpow_add w404670]
        norm_num
      have w619423 : (256 : ℝ) ≤ sc.T ^ (41 / 6 : ℝ) := by
        calc (256 : ℝ) ≤ sc.T := le_trans (by norm_num) w216720
          _ = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ sc.T ^ (41 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      have hp : 0 ≤ sc.T ^ (-15 / 2 : ℝ) := by positivity
      rw [w441559]
      have hMp : 0 ≤ M * sc.T ^ (-15 / 2 : ℝ) := mul_nonneg w646646 hp
      nlinarith [mul_le_mul_of_nonneg_right w619423 hMp]
  unfold w001460
  have w008945 : (8 : ℝ) = √64 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [w008945, ← Real.sqrt_mul (by norm_num)]
  calc √(64 * (3 * τ ^ ((3 : ℝ) / 4) + τ * S)) ≤ √(v670591 sc 1 ^ 2 * M) := Real.sqrt_le_sqrt hinner
    _ = v670591 sc 1 * √M := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq he0]

theorem w264325 (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p' : σ → ℕ → ℝ → ℝ≥0} (hp : ∀ α m μ, p' α m μ ≤ p α m μ)
    (hU : U ≤ sc.T ^ (1 / 1000 : ℝ)) (y : w889322 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) →
      ∀ α, Nonempty (w.w514595 sc (Q α) (p α)) ∧ Nonempty (w.w514595 sc (Q α) (p' α)))
    (h : w974681 sc p y lo U δ) : w974681 sc p' y lo (U - 5 * Real.log sc.T) (2 * δ + w729643 sc) := by

  classical
  intro Q _ hQq w669174 J'
  set T := sc.T with w954161
  have w216720 : (10 : ℝ) ^ 4 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have w404670 : 0 < T := lt_of_lt_of_le (by norm_num) w216720
  have w857782 : 1 ≤ T := le_trans (by norm_num) w216720
  have w154330 : 0 ≤ Real.log T := Real.log_nonneg w857782
  have w203211 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have w850987 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = T := Real.rpow_one T
  have w332728 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm1 : ∀ α, 1 ≤ (Q α : ℝ) * T ^ 4 := fun α =>
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      (one_le_pow₀ w857782)
  let Q₀ : σ → ℕ := fun α => ⌈(Q α : ℝ) * T ^ 4⌉₊
  have w608666 : ∀ α, (Q α : ℝ) * T ^ 4 ≤ Q₀ α := fun α => Nat.le_ceil _
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨by
    have : (0 : ℝ) < Q₀ α := lt_of_lt_of_le (by linarith [hm1 α]) (w608666 α)
    exact_mod_cast this.ne'⟩
  have w051052 : ∀ α, (Q α : ℝ) ≤ Q₀ α := fun α =>
    le_trans (le_mul_of_one_le_right (w332728 α).le (one_le_pow₀ w857782)) (w608666 α)
  have w977650 : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    have w974735 : (Q₀ α : ℝ) ≤ 2 * ((Q α : ℝ) * T ^ 4) := by
      have := (Nat.ceil_lt_add_one (by linarith [hm1 α] : (0 : ℝ) ≤ (Q α : ℝ) * T ^ 4)).le
      linarith [hm1 α]
    calc Real.log (Q₀ α) ≤ Real.log (2 * ((Q α : ℝ) * T ^ 4)) :=
          Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) w974735
      _ = Real.log 2 + (Real.log (Q α) + 4 * Real.log T) := by
          rw [Real.log_mul (by norm_num) (mul_pos (w332728 α) (pow_pos w404670 4)).ne',
            Real.log_mul (w332728 α).ne' (pow_pos w404670 4).ne',
            Real.log_pow]
          push_cast
          ring
      _ ≤ U := by linarith [(w669174 α).2]
  have w771675 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (w669174 α).1.trans (Real.log_le_log (w332728 α) (w051052 α))
  have w636459 : ∀ α, (q α : ℝ) * T ^ 10 ≤ Q₀ α := fun α => (hQq α).trans (w051052 α)
  have w002768 : ∀ α, Real.log (Q₀ α) ≤ T ^ (1 / 1000 : ℝ) := fun α => (w977650 α).trans hU
  have w127002 : ∀ α, Real.log (Q α) ≤ U := fun α => by linarith [(w669174 α).2]
  have J₀ : ∀ α, w.w514595 sc (Q₀ α) (p' α) := fun α =>
    Classical.choice (hex Q₀ w636459 (fun α => ⟨w771675 α, w977650 α⟩) α).2
  have w275744 : ∀ α, w.w514595 sc (Q α) (p α) := fun α =>
    Classical.choice (hex Q hQq (fun α => ⟨(w669174 α).1, w127002 α⟩) α).1
  have h₂ := h Q hQq (fun α => ⟨(w669174 α).1, w127002 α⟩) w275744
  have h₁ : Le w961946 (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) (w889322.v361912 fun α => (w275744 α).tow223076.tow889322)
      (Real.sqrt (∑ _α : σ, v670591 sc 1 ^ 2)) :=
    w920300.v477383.w361091 fun α => w575921 (hp α) (J₀ α) (w275744 α) (w608666 α) hT (w002768 α)
  set M : ℝ := (Fintype.card σ : ℝ) with w357003
  set S : ℝ := ∑ α, Real.log (Q₀ α) with w677583
  set τ : ℝ := ∑ α, (q α : ℝ) / Q α with w357142
  have w646646 : 0 ≤ M := Nat.cast_nonneg _
  have w463283 : M ≤ T := hσ.trans w850987
  have w071167 : ∀ α, (q α : ℝ) / Q α ≤ (T ^ 10)⁻¹ := fun α => by
    rw [div_le_iff₀ (w332728 α), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQq α
  have w551961 : 0 ≤ τ := Finset.sum_nonneg fun α _ => by positivity
  have w616357 : τ ≤ M * (T ^ 10)⁻¹ := by
    calc τ ≤ ∑ _α : σ, (T ^ 10)⁻¹ := Finset.sum_le_sum fun α _ => w071167 α
      _ = M * (T ^ 10)⁻¹ := by simp [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ1 : τ ≤ 1 := by
    refine w616357.trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc M ≤ T := w463283
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
  have hST : S ≤ T := by
    calc S ≤ ∑ _α : σ, T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => w002768 α
      _ = M * T ^ (1 / 1000 : ℝ) := by simp [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg w404670.le _)
      _ = T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add w404670]; norm_num
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = T := Real.rpow_one T
  have w245098 := w992261 hT hσ w002768 J₀ (S := S) le_rfl
  have w725415 := w874841 (Q := Q₀) (q := Q) (p := q)
  have hc := w920300.v477383.w544287 (act := w961946) (w840240 := w961946) (w647265 := w961946) h₁ h₂
    (fun d => (Equiv.addRight (fun α => (((d α).val : ℕ) : ZMod (Q₀ α)))).bijective) w551961 hτ1
    (by
      convert w725415 using 3
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) w245098
  have hq4 : ∀ α, (q α : ℝ) * T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (by positivity)) (hQq α)
  have w509288 : M = 0 ∨ 1 ≤ M := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · left; simp [M, h0]
    · right
      show (1 : ℝ) ≤ (Fintype.card σ : ℝ)
      exact_mod_cast h0
  have hk := w558118 hT w509288 w551961 w616357 hS0 hST
  have he0 : 0 ≤ v670591 sc 1 := by unfold v670591; positivity
  have hsq : Real.sqrt (∑ _α : σ, v670591 sc 1 ^ 2) = v670591 sc 1 * √M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul w646646, Real.sqrt_sq he0,
      mul_comm]
  have h₀ : Le w961946 (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) y
      ((2 * δ + 4 * v670591 sc 1) * √M) := by
    refine w920300.v477383.w879698 hc ?_
    rw [hsq]
    nlinarith [hk]
  have hd := w920300.w648824.w975252 hT hσ y w002768 J₀ h₀ hq4 w608666 J'
  refine w920300.v477383.w879698 hd ?_
  have w911673 := w570579 hT
  have w630804 : 0 ≤ √M := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right w911673 w630804]

end w920300.w648824
