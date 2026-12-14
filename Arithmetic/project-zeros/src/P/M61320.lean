module
public import P.M94630
public import P.M52545
public import P.M27767
public import P.M44414
public import P.M26885
public import P.M23301
public import P.M81353
public import P.M37323
public import P.M92413
public import P.M30268
public import P.M16394

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

private theorem w350906 {q w856897 q' P Ω : ℕ} [NeZero q] [NeZero w856897] [NeZero q'] (x₁ : ZMod q) (e : ZMod w856897)
    (x' : ZMod q') (hP : P ∣ w856897) (w976298 : Ω ∣ q) (w926297 : ¬ Ω ≤ x₁.val % Ω + w856897 * q') :
    (((x₁ + (e.val : ZMod q) + ((w856897 * x'.val : ℕ) : ZMod q)).val : ZMod P),
        (x₁ + (e.val : ZMod q) + ((w856897 * x'.val : ℕ) : ZMod q)).val / Ω) =
      ((((x₁.val + e.val : ℕ)) : ZMod P), x₁.val / Ω) := by
  have he : e.val < w856897 := ZMod.val_lt e
  have hx' : x'.val < q' := ZMod.val_lt x'
  have hx₁ : x₁.val < q := ZMod.val_lt x₁
  have hs : e.val + w856897 * x'.val < w856897 * q' := by
    have : w856897 * x'.val + w856897 ≤ w856897 * q' := by
      calc w856897 * x'.val + w856897 = w856897 * (x'.val + 1) := by ring
        _ ≤ w856897 * q' := Nat.mul_le_mul_left _ hx'
    omega
  have w461513 : 0 < Ω := by
    rcases Nat.eq_zero_or_pos Ω with h | h
    · subst h; simp at w926297
    · exact h
  have w245098 := Nat.div_add_mod' x₁.val Ω
  have hr := Nat.mod_lt x₁.val w461513
  have ha : x₁.val / Ω < q / Ω := Nat.div_lt_div_of_lt_of_dvd w976298 hx₁
  have hq : q / Ω * Ω = q := Nat.div_mul_cancel w976298
  have hle : (x₁.val / Ω + 1) * Ω ≤ q := by
    calc (x₁.val / Ω + 1) * Ω ≤ q / Ω * Ω := Nat.mul_le_mul_right _ ha
      _ = q := hq
  have hsum : x₁.val + (e.val + w856897 * x'.val) < q := by
    have : (x₁.val / Ω + 1) * Ω = x₁.val / Ω * Ω + Ω := by ring
    omega
  have hcast : x₁ + (e.val : ZMod q) + ((w856897 * x'.val : ℕ) : ZMod q) =
      ((x₁.val + (e.val + w856897 * x'.val) : ℕ) : ZMod q) := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  have w107972 : (x₁ + (e.val : ZMod q) + ((w856897 * x'.val : ℕ) : ZMod q)).val = x₁.val + (e.val + w856897 * x'.val) := by
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum]
  rw [w107972]
  refine Prod.ext ?_ ?_
  · have h0 : ((w856897 : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff w856897 P).2 hP
    simp only
    push_cast
    rw [h0]; ring
  · simp only
    have hx : x₁.val + (e.val + w856897 * x'.val) = (x₁.val % Ω + (e.val + w856897 * x'.val)) + Ω * (x₁.val / Ω) := by
      have := Nat.mod_add_div x₁.val Ω
      omega
    rw [hx, Nat.add_mul_div_left _ _ w461513, Nat.div_eq_of_lt (by omega), zero_add]

private theorem w372724 {q Ω L : ℕ} [NeZero q] (w976298 : Ω ∣ q) (w461513 : 0 < Ω) :
    (((Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L).card : ℕ) : ℝ) / (Fintype.card (ZMod q) : ℝ) ≤
      (L : ℝ) / Ω := by
  classical
  set f : Fin (q / Ω) × Fin L → ZMod q := fun p => ((p.1.val * Ω + (Ω - L) + p.2.val : ℕ) : ZMod q)
  have hsub : (Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L) ⊆ Finset.univ.image f := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hxq : x.val < q := ZMod.val_lt x
    have hr := Nat.mod_lt x.val w461513
    refine ⟨(⟨x.val / Ω, Nat.div_lt_div_of_lt_of_dvd w976298 hxq⟩, ⟨x.val % Ω - (Ω - L), by omega⟩), ?_⟩
    simp only [f]
    have w245098 := Nat.div_add_mod' x.val Ω
    have : x.val / Ω * Ω + (Ω - L) + (x.val % Ω - (Ω - L)) = x.val := by omega
    rw [this, ZMod.natCast_zmod_val]
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [ZMod.card, div_le_div_iff₀ w190203 (by exact_mod_cast w461513)]
  have h1 : ((q / Ω : ℕ) : ℝ) * Ω = q := by exact_mod_cast Nat.div_mul_cancel w976298
  calc ((Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L).card : ℝ) * Ω
      ≤ ((q / Ω * L : ℕ) : ℝ) * Ω := by gcongr
    _ = L * q := by rw [← h1]; push_cast; ring_nf

private theorem w473373 {Γ Δ : Type} {V : w131897 → Γ} (hV : Loc V) (f : Γ → Δ) : Loc (fun ω => f (V ω)) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun ω ω' h => congrArg f (hI h)⟩

private theorem w775159 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B :=
  measureReal_mono (fun ω hω => h ω hω)

private theorem w808520 {K : Type} [Field K] (W : w058570 K) {P q Ω : ℕ} [NeZero P] [NeZero q]
    {V : w131897 → ((ZMod P × ZMod q) × (ZMod P × ZMod q))} (hV : Loc V) {τ T : ℝ}
    (hpr : v780494 (fun ω => ((V ω).1.1, (V ω).1.2.val / Ω) ≠ ((V ω).2.1, (V ω).2.2.val / Ω)) ≤ τ)
    (hτ : τ ≤ 1 / 2) (hT : Real.log ((P : ℝ) * q) ≤ T) :
    dist (w851296 W fun ω => ((V ω).1.1, (V ω).1.2.val / Ω)) (w851296 W fun ω => ((V ω).2.1, (V ω).2.2.val / Ω)) ≤
      2 * w176568 τ T := by
  let g : ZMod P × ZMod q → ZMod P × Fin q := fun p =>
    (p.1, ⟨p.2.val / Ω, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt p.2)⟩)
  have e1 : w851296 W (fun ω => ((V ω).1.1, (V ω).1.2.val / Ω)) = w851296 W (fun ω => g (V ω).1) :=
    w572385.w148087 (fun ω ω' h => by
        simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
      (fun ω ω' h => by simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
  have e2 : w851296 W (fun ω => ((V ω).2.1, (V ω).2.2.val / Ω)) = w851296 W (fun ω => g (V ω).2) :=
    w572385.w148087 (fun ω ω' h => by
        simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
      (fun ω ω' h => by simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
  rw [e1, e2]
  refine w545772 W (w473373 hV (fun v => g v.1)) (w473373 hV (fun v => g v.2)) ?_ hτ ?_
  · refine le_trans (w775159 fun ω h => ?_) hpr
    intro h'; apply h
    simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h' ⊢; exact h'
  · simpa [Fintype.card_prod, ZMod.card] using hT

private theorem w514199 {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') :
    Loc (fun ω => (Z ω, Z' ω)) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨I', hI'⟩ := h'
  refine ⟨I ∪ I', fun ω ω' hh => ?_⟩
  exact Prod.ext (hI fun i hi => hh i (by simp [hi])) (hI' fun i hi => hh i (by simp [hi]))

private theorem w403833 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' w856897 : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (w856897 α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, w131897 → ZMod (w856897 k.1))
    (X' : ∀ k : σ × Fin N, w131897 → ZMod (q' k.1)) (hU : w369767 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    w369767 (fun ω k => w606825 ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (w856897 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((w856897 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := w357961.w075803.w110713.w523873 hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (w606825 ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, w606825]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact w572606 h1

private theorem w247561 {T β Ω L Q : ℝ} {c' : ℕ} (hc : 40 ≤ c') (hT : 100 ≤ T) (hβ : 1 ≤ β) (w976298 : 0 < Ω)
    (hL : 0 ≤ L) (h1 : L * (β * T) ^ (2 * c') ≤ Q) (h2 : Q ≤ 2 * T ^ c' * Ω) :
    L / Ω ≤ ((1 / (2 * T) ^ 3) / (2 * T)) ^ 4 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w236722 : (0 : ℝ) < T ^ c' := by positivity
  have hA : T ^ (2 * c') ≤ (β * T) ^ (2 * c') :=
    pow_le_pow_left₀ w404670.le (by nlinarith) _
  have w420806 : L * (T ^ c' * T ^ c') ≤ 2 * T ^ c' * Ω := by
    calc L * (T ^ c' * T ^ c') = L * T ^ (2 * c') := by rw [two_mul, pow_add]
      _ ≤ L * (β * T) ^ (2 * c') := mul_le_mul_of_nonneg_left hA hL
      _ ≤ Q := h1
      _ ≤ 2 * T ^ c' * Ω := h2
  have w953522 : L * T ^ c' ≤ 2 * Ω := by
    have : T ^ c' * (L * T ^ c') ≤ T ^ c' * (2 * Ω) := by nlinarith
    exact le_of_mul_le_mul_left this w236722
  have w777271 : (2 : ℝ) ^ 17 ≤ T ^ 24 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
  have w619423 : 2 * (2 * T) ^ 16 ≤ T ^ c' := by
    calc 2 * (2 * T) ^ 16 = 2 ^ 17 * T ^ 16 := by ring
      _ ≤ T ^ 24 * T ^ 16 := by gcongr
      _ = T ^ 40 := by ring
      _ ≤ T ^ c' := pow_le_pow_right₀ w857782 hc
  rw [div_le_iff₀ w976298, show ((1 / (2 * T) ^ 3) / (2 * T)) ^ 4 * Ω = Ω / (2 * T) ^ 16 by field_simp,
    le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left w619423 hL]

private theorem w850281 {T S z β M : ℝ} (hT : 100 ≤ T) (hS : 1 ≤ S) (hz : 0 ≤ z) (w055033 : z ≤ S)
    (w224482 : S ^ 4 ≤ T) (hβ : 0 < β) (w646646 : 0 ≤ M) (hM : M ≤ S * T) :
    2 * √T * M * (M * (2 * z * β * (2 * (2 * (1 / (2 * T) ^ 3) / (2 * T))))) ≤ M * β / (2 * S ^ 2) := by
  have w404670 : (0 : ℝ) < T := by linarith
  have hsq : √T ≤ T := by
    rw [Real.sqrt_le_left w404670.le]; nlinarith
  have w494859 : 0 ≤ √T := Real.sqrt_nonneg T
  have w036682 : √T * M * z * (2 * S ^ 2) ≤ T ^ 4 := by
    calc √T * M * z * (2 * S ^ 2) ≤ T * (S * T) * S * (2 * S ^ 2) := by gcongr
      _ = 2 * S ^ 4 * T ^ 2 := by ring
      _ ≤ 2 * T * T ^ 2 := by gcongr
      _ ≤ T ^ 4 := by nlinarith [pow_pos w404670 2, pow_pos w404670 3]
  have hL : 2 * √T * M * (M * (2 * z * β * (2 * (2 * (1 / (2 * T) ^ 3) / (2 * T))))) =
      M * β * (√T * M * z / T ^ 4) := by
    field_simp
  have h1 : √T * M * z / T ^ 4 ≤ 1 / (2 * S ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hL]
  calc M * β * (√T * M * z / T ^ 4) ≤ M * β * (1 / (2 * S ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = M * β / (2 * S ^ 2) := by ring

theorem w135170 (hH : w416668) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (ch : Finset σ) (q' w856897 : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (w856897 α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, w856897 α = w484347 Q A α) →
      (∀ α ∈ ch, (w856897 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, w131897 → ZMod (w856897 k.1))
      (X' : ∀ k : σ × Fin N, w131897 → ZMod (q' k.1)), w369767 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.w726261 (Q j) (w.w300709 N J (w606825 ch X₁ E X'))
        (w.v017853 N (w887499 sc g) Ω (Q j) (A j) (w606825 ch X₁ E X')) ≤
      w.w726261 (Q j) (w.w300709 N J (w606825 ch X₁ E X')) (w.w124504 (w887499 sc g) Ω (Q j) (A j) X₁ E) +
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by
  refine ⟨40, fun c' hc' w _ sc g S z hM σ _ _ N a q Ω _ hF J ch q' w856897 _ _ m Q A _ w869645 w157426 w815254 hq'
    X₁ E X' hU j => ?_⟩
  have : NeZero ((Q j : ℕ)) := ⟨(Q j).2.ne_zero⟩
  set X := w606825 ch X₁ E X' with w836095
  set W := w.A.tow058570 with hW
  set t := w887499 sc g with ht
  set s := Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A j with hs
  set w074002 : ℝ := 2 * sc.T with w944431
  set e0 : ℝ := 1 / w074002 ^ 3 with he0
  set τ₀ : ℝ := (e0 / w074002) ^ 4 with w242663
  have w651203 : w369767 (fun ω k => X k ω) := w403833 ch X₁ E X' hU
  have w013474 : ∀ k, w369767 (X₁ k) := fun k => w644756 (w572606 hU) k
  have hT : 100 ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c' := by omega
  have w813904 : sc.T ^ c' ≤ g.β := hM.w654594.2.2.2.1
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) w813904
  have hS1 : 1 ≤ S := by linarith [hM.w297860, hM.w687568]
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ hS1 (by omega)) hM.w247389
  have w224482 : S ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.w247389
  have w461513 : ∀ α, 0 < Ω α := by
    intro α
    rcases Nat.eq_zero_or_pos (Ω α) with h | h
    · have := hF.w594112 α
      rw [h, zero_dvd_iff] at this
      exact absurd this (NeZero.ne (q α))
    · exact h
  have hτ : ∀ α ∈ ch, (w856897 α * q' α : ℝ) / Ω α ≤ τ₀ := by
    intro α hα
    exact w247561 (Q := (q α : ℝ)) hc' hT w195375 (by exact_mod_cast w461513 α) (by positivity) (hq' α hα)
      (hF.w535265 α)
  have w861845 : τ₀ ≤ 1 / 2 := by
    have hu0 : 0 ≤ e0 / w074002 := by positivity
    have hu : e0 / w074002 ≤ 1 / 2 := by
      rw [he0, w944431, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ 2 * sc.T by linarith) 3]
    calc τ₀ = (e0 / w074002) ^ 4 := rfl
      _ ≤ e0 / w074002 := pow_le_of_le_one hu0 (by linarith) (by norm_num)
      _ ≤ 1 / 2 := hu
  have w463900 : ∀ α, Real.log (((Q j : ℕ) : ℝ) * q α) ≤ w074002 := by
    intro α
    have hP0 : (0 : ℝ) < ((Q j : ℕ) : ℝ) := by exact_mod_cast (Q j).2.pos
    have w190203 : (0 : ℝ) < (q α : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [Real.log_mul hP0.ne' w190203.ne']
    have h1 : Real.log ((Q j : ℕ) : ℝ) ≤ sc.T :=
      (Real.log_le_log hP0 (w869645 j).2).trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
    have h2 : Real.log (q α) ≤ sc.T := (hF.w221366 α).trans (hM.w687568.trans hST)
    rw [w944431]; linarith
  have hk : ∀ k ∈ s, dist (w851296 W fun ω => (((X k ω).val : ZMod (Q j : ℕ)), (X k ω).val / Ω k.1))
      (w851296 W fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1)) ≤
      2 * w176568 τ₀ w074002 := by
    intro k hk
    have w976842 : k.1 ∈ A j := (Finset.mem_filter.1 hk).2
    have w438335 : k.1 ∈ ch := w157426 j w976842
    have hdvd : (Q j : ℕ) ∣ w856897 k.1 := by
      rw [w815254 _ w438335, w484347]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, w976842⟩)
    refine w808520 (V := fun ω => ((((X k ω).val : ZMod (Q j : ℕ)), X k ω),
      ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), X₁ k ω))) W ?_ ?_ w861845 (w463900 k.1)
    · exact w473373 (w514199 w651203.1 hU.1) (fun p => ((((p.1 k).val : ZMod (Q j : ℕ)), p.1 k),
        ((((p.2 k).1.val + (p.2 k).2.1.val : ℕ) : ZMod (Q j : ℕ)), (p.2 k).1)))
    · refine le_trans (w775159 (B := fun ω => X₁ k ω ∈
        (Finset.univ.filter fun x : ZMod (q k.1) => Ω k.1 ≤ x.val % Ω k.1 + w856897 k.1 * q' k.1)) fun ω w713276 => ?_) ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra w926297
        apply w713276
        have := w350906 (X₁ k ω) (E k ω) (X' k ω) hdvd (hF.w594112 k.1) w926297
        simp only [X, w606825, w438335, ↓reduceIte]
        exact this
      · refine (w357961.w075803.w110713.w856947 (w013474 k) _).trans ?_
        refine (w372724 (hF.w594112 k.1) (w461513 k.1)).trans ?_
        have := hτ k.1 w438335
        push_cast at this ⊢
        exact this
  have w558979 : ∀ k, Loc (fun ω => (((X k ω).val : ZMod (Q j : ℕ)), (X k ω).val / Ω k.1)) := fun k =>
    w473373 w651203.1 (fun v => (((v k).val : ZMod (Q j : ℕ)), (v k).val / Ω k.1))
  have w240039 : ∀ k, Loc (fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1)) :=
    fun k => w473373 hU.1 (fun v => ((((v k).1.val + (v k).2.1.val : ℕ) : ZMod (Q j : ℕ)), (v k).1.val / Ω k.1))
  have hx0 : (w.v017853 N t Ω (Q j) (A j) X).v463997 = 0 :=
    w.w586851 s (fun _ => t.toNNReal) _ (fun k _ => w538099 W (w558979 k))
  have w235660 : (w.w124504 t Ω (Q j) (A j) X₁ E).v463997 = 0 :=
    w.w586851 s (fun _ => t.toNNReal) _ (fun k _ => w538099 W (w240039 k))
  have hy0 : (w.w300709 N J X).v463997 = 0 := by
    have : w.w300709 N J X = w.w664843 (fun k : σ × Fin N => J k.1) (fun _ => 1) X := by
      simp only [w178017.w300709, w178017.w664843, w178017.v377735, one_smul]
    rw [this]
    exact w.w924028 _ _ w651203
  have w526070 : w225675 (w.w300709 N J X) ≤ 2 * √sc.T * (Fintype.card (σ × Fin N) : ℝ) :=
    w066774 w sc (fun k : σ × Fin N => J k.1) X w651203
  have w012677 : 0 ≤ w176568 τ₀ w074002 := Real.sqrt_nonneg _
  have hdist : dist (w.v017853 N t Ω (Q j) (A j) X) (w.w124504 t Ω (Q j) (A j) X₁ E) ≤
      (Fintype.card (σ × Fin N) : ℝ) * ((t.toNNReal : ℝ) * (2 * w176568 τ₀ w074002)) := by
    unfold w178017.v017853 w178017.w124504
    refine (w121177 _ _ _).trans ((Finset.sum_le_sum (g := fun _ => (t.toNNReal : ℝ) * (2 * w176568 τ₀ w074002)) fun k w099518 => ?_).trans ?_)
    · exact (w903466.v039638 _ _ _).le.trans (mul_le_mul_of_nonneg_left (hk k w099518) (by positivity))
    · rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_le_univ _
  have w472331 : w176568 τ₀ w074002 ≤ 2 * e0 / w074002 :=
    w569581 (by rw [w944431]; linarith) (by positivity)
      (by rw [he0]; exact one_div_le_one_div_of_le (by positivity) (le_self_pow₀ (by rw [w944431]; linarith) (by norm_num))) (by positivity) le_rfl
  have hl := w476720 (w.A.pl (Q j)) hy0 hy0 hx0 w235660
  rw [dist_self, zero_mul, add_zero] at hl
  have hlt := (abs_le.1 hl).2
  have w846707 : 0 ≤ t := by rw [ht, w887499]; have := g.w751549; positivity
  have w669565 : (t.toNNReal : ℝ) ≤ 2 * z * g.β := by
    rw [Real.coe_toNNReal _ w846707, ht, w887499]
    have hn : (sc.n : ℝ) ≤ z := hM.w804391
    have := g.w751549
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn this.le) hM.w419725 (Real.exp_pos _).le
            (mul_nonneg (by linarith [hM.w297860]) this.le)
      _ = 2 * z * g.β := by ring
  have w646646 : (Fintype.card (σ × Fin N) : ℝ) = ((Fintype.card σ * N : ℕ) : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have w625586 : ((Fintype.card σ * N : ℕ) : ℝ) ≤ S * sc.T := by
    push_cast
    have hN : (N : ℝ) ≤ sc.T := hF.w880545.trans (by
      calc sc.T ^ (1 / 10 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
        _ = sc.T := Real.rpow_one _)
    exact mul_le_mul hF.card_le hN (by positivity) (by linarith)
  have w728137 : w225675 (w.w300709 N J X) * dist (w.v017853 N t Ω (Q j) (A j) X) (w.w124504 t Ω (Q j) (A j) X₁ E) ≤
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by
    rw [w646646] at w526070 hdist
    refine (mul_le_mul w526070 hdist dist_nonneg (by positivity)).trans ?_
    refine le_trans ?_ (w850281 hT hS1 (by linarith [hM.w297860]) hM.w687568 w224482 g.w751549 (by positivity) w625586)
    have hf2 : 2 * w176568 τ₀ w074002 ≤ 2 * (2 * (1 / (2 * sc.T) ^ 3) / (2 * sc.T)) := by
      have : 2 * e0 / w074002 = 2 * (1 / (2 * sc.T) ^ 3) / (2 * sc.T) := by rw [he0, w944431]
      linarith
    gcongr
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hM.w297860])) g.w751549.le
  unfold w178017.w726261 at hlt ⊢
  linarith

end w920300
