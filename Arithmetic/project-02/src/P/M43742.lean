import P.M39249
noncomputable section
namespace w439130.w618655
open scoped Classical

namespace w413305
variable {P : Type} [v074912 P] {V : P → Type}

theorem w549396 (hm : w080159) {P' : Type} [v074912 P'] {ρ : P' → P} {f : ∀ π, v359570 (V π) → ℝ} (h : w540363 V f)
    (hρ : w733139 ρ) : w540363 (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨n, g, t, hg, p, e⟩ := w825315 h
  exact w095253 (t.comp hρ) (hm.pull hg hρ) (fun π τ => p _ τ) fun π τ => e _ τ

theorem w164860 (hm : w080159) {f : ∀ π, v359570 (V π) → ℝ} (hf : v174850 V f) :
    w540363 V fun π τ => Real.log (f π τ) := by
  refine w095253 (n := fun _ => 0) (.const 0) (hm.mul (hm.max hf hm.one) (hm.inv (hm.max (hm.inv hf) hm.one)))
    (fun π τ => w820815 _) fun π τ => ?_
  rw [w482677 _ (w734026 hf π τ)]
  simp

theorem w506879 (hm : w080159) : w540363 V fun _ _ => 0 :=
  w095253 (n := fun _ => 0) (.const 0) hm.one (fun _ _ => one_pos) fun π τ => by simp

theorem w482368 (hm : w080159) {f₁ f₂ : ∀ π, v359570 (V π) → ℝ} (h₁ : w540363 V f₁) (h₂ : w540363 V f₂) :
    w540363 V fun π τ => f₁ π τ + f₂ π τ := by
  obtain ⟨n₁, g₁, t₁, m₁, p₁, e₁⟩ := w825315 h₁
  obtain ⟨n₂, g₂, t₂, m₂, p₂, e₂⟩ := w825315 h₂
  refine w095253 (n := fun π => n₁ π * n₂ π + n₁ π + n₂ π) (((t₁.mul t₂).add t₁).add t₂)
    (hm.mul (hm.pow m₁ (t₂.add (.const 1))) (hm.pow m₂ (t₁.add (.const 1))))
    (fun π τ => mul_pos (pow_pos (p₁ π τ) _) (pow_pos (p₂ π τ) _)) fun π τ => ?_
  rw [Real.log_mul (pow_pos (p₁ π τ) _).ne' (pow_pos (p₂ π τ) _).ne', Real.log_pow, Real.log_pow, ← e₁, ← e₂]
  push_cast
  ring

theorem w695720 (hm : w080159) {f : ∀ π, v359570 (V π) → ℝ} (h : w540363 V f) : w540363 V fun π τ => -f π τ := by
  obtain ⟨n, g, t, m, p, e⟩ := w825315 h
  refine w095253 t (hm.inv m) (fun π τ => inv_pos.2 (p π τ)) fun π τ => ?_
  rw [Real.log_inv, ← e, mul_neg]

theorem w566415 (hm : w080159) {f : ∀ π, v359570 (V π) → ℝ} {c : P → ℝ} (n : P → ℕ) (h : w540363 V f)
    (hc : w733139 c) (hn : w733139 n) (hi : ∀ π, n π ≠ 0 ∧ ∃ a : ℤ, n π * c π = a) :
    w540363 V fun π τ => c π * f π τ := by
  obtain ⟨m, g, t, hg, p, e⟩ := w825315 h
  have w563421 : w733139 fun π => (n π : ℝ) * c π := hn.v508012.w284828 hc
  refine w095253 (n := fun π => n π * (m π + 1) - 1) (hn.mul (t.add (.const 1))).v121055
    (hm.mul (hm.pow hg w563421.v365686) (hm.pow (hm.inv hg) w563421.v480196.v365686))
    (fun π τ => mul_pos (pow_pos (p π τ) _) (pow_pos (inv_pos.2 (p π τ)) _)) fun π τ => ?_
  obtain ⟨w143865, a, ha⟩ := hi π
  have hk : (⌈(n π : ℝ) * c π⌉₊ : ℝ) - (⌈-((n π : ℝ) * c π)⌉₊ : ℝ) = (n π : ℝ) * c π := by
    rw [ha, ← Int.cast_neg, Nat.ceil_intCast, Nat.ceil_intCast]
    exact_mod_cast Int.toNat_sub_toNat_neg a
  have hN : ((n π * (m π + 1) - 1 : ℕ) : ℝ) + 1 = (n π : ℝ) * ((m π : ℝ) + 1) := by
    have : 1 ≤ n π * (m π + 1) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero w143865 (Nat.succ_ne_zero _))
    rw [← Nat.cast_add_one, Nat.sub_add_cancel this]
    push_cast
    ring
  rw [Real.log_mul (pow_pos (p π τ) _).ne' (pow_pos (inv_pos.2 (p π τ)) _).ne', Real.log_pow, Real.log_pow,
    Real.log_inv, ← e, hN]
  linear_combination (-((m π : ℝ) + 1) * f π τ) * hk

theorem w889803 (hm : w080159) {f₁ f₂ : ∀ π, v359570 (V π) → ℝ} (h₁ : w540363 V f₁) (h₂ : w540363 V f₂) :
    w540363 V fun π τ => max (f₁ π τ) (f₂ π τ) := by
  obtain ⟨n₁, g₁, t₁, m₁, p₁, e₁⟩ := w825315 h₁
  obtain ⟨n₂, g₂, t₂, m₂, p₂, e₂⟩ := w825315 h₂
  refine w095253 (n := fun π => n₁ π * n₂ π + n₁ π + n₂ π) (((t₁.mul t₂).add t₁).add t₂)
    (hm.max (hm.pow m₁ (t₂.add (.const 1))) (hm.pow m₂ (t₁.add (.const 1))))
    (fun π τ => lt_max_of_lt_left (pow_pos (p₁ π τ) _)) fun π τ => ?_
  rw [w184246 _ _ (pow_pos (p₁ π τ) _) (pow_pos (p₂ π τ) _), Real.log_pow, Real.log_pow, ← e₁, ← e₂,
    mul_max_of_nonneg _ _ (by positivity)]
  congr 1 <;> push_cast <;> ring

theorem w184746 (ha : w983855) (hm : w080159) {I : P → Type} {f : ∀ π, v359570 (V π) → I π → ℝ} (hI : w133511 I)
    (hf : w540363 (fun p : Σ π, I π => V p.1) fun p τ => f p.1 τ p.2) : w540363 V fun π τ => ⨅ i, f π τ i := by
  obtain ⟨n, g, t, hg, p, e⟩ := w825315 hf
  obtain ⟨c, w525304, hc⟩ := t.v656763
  have w412504 : w733139 fun π => (c π + 1).factorial := (w525304.add (.const 1)).v038148
  have hq : w733139 fun q : (Σ π, I π) => (c q.1 + 1).factorial / (n q + 1) := (w412504.comp (w733139.v754757 .id')).v964276
  have hG := hm.pow hg hq
  have hH := (hm.many (f := fun π τ i => g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1))) hI (by
    intro P' _ ρ t' i
    exact hm.pull hG (ρ := fun π => (⟨ρ π, i π⟩ : Σ π, I π)) (t'.w734068 i))).2.1
  have hE : v174850 V fun π τ => τ.v ((if IsEmpty (I π) then 1 else 0 : ℕ) : τ.k) :=
    hm.atom (ha.nat ((w733139.const 1).v558824 fun π => by split_ifs <;> simp))
  refine w095253 (n := fun π => (c π + 1).factorial - 1) w412504.v121055 (hm.max hH hE) (fun π τ => ?_) fun π τ => ?_
  · by_cases h0 : IsEmpty (I π)
    · refine lt_max_of_lt_right ?_
      rw [if_pos h0]
      simp
    · have : Nonempty (I π) := not_isEmpty_iff.1 h0
      have := hI.1 π
      obtain ⟨i₀, e₀⟩ := exists_eq_ciInf_of_finite
        (f := fun i => g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1)))
      exact lt_max_of_lt_left (e₀ ▸ pow_pos (p ⟨π, i₀⟩ τ) _)
  · have hM : (((c π + 1).factorial - 1 : ℕ) : ℝ) + 1 = ((c π + 1).factorial : ℝ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.factorial_pos _)]
    rw [hM]
    by_cases h0 : IsEmpty (I π)
    · rw [Real.iInf_of_isEmpty, Real.iInf_of_isEmpty, if_pos h0, mul_zero, Nat.cast_one, τ.v.map_one,
        max_eq_right zero_le_one, Real.log_one]
    · have : Nonempty (I π) := not_isEmpty_iff.1 h0
      have := hI.1 π
      have w268925 : ∀ i, 0 < g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1)) := fun i => pow_pos (p ⟨π, i⟩ τ) _
      have key : ∀ i, ((c π + 1).factorial : ℝ) * f π τ i =
          Real.log (g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1))) := fun i => by
        have w070244 : ((n ⟨π, i⟩ : ℝ) + 1) * f π τ i = Real.log (g ⟨π, i⟩ τ) := e ⟨π, i⟩ τ
        have hd : n ⟨π, i⟩ + 1 ∣ (c π + 1).factorial :=
          Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_succ (hc π i))
        rw [Real.log_pow, ← w070244, ← mul_assoc]
        congr 1
        rw [← Nat.cast_add_one, ← Nat.cast_mul, Nat.div_mul_cancel hd]
      rw [Real.mul_iInf_of_nonneg (Nat.cast_nonneg _), iInf_congr key, w301258 _ w268925, if_neg h0, Nat.cast_zero,
        τ.v.map_zero, max_eq_left (Real.iInf_nonneg fun i => (w268925 i).le)]

end w413305

open w413305 in
theorem w804528 : w495903 := by
  intro ha hm
  refine
    { pull := fun h t => w549396 hm h t
      log := fun hf => w164860 hm hf
      zero := w506879 hm
      add := fun h₁ h₂ => w482368 hm h₁ h₂
      sub := fun h₁ h₂ => w175640 (w482368 hm h₁ (w695720 hm h₂)) fun _ _ => sub_eq_add_neg _ _
      neg := fun h => w695720 hm h
      smul := fun n h hc hn hi => w566415 hm n h hc hn hi
      max := fun h₁ h₂ => w889803 hm h₁ h₂
      min := fun h₁ h₂ => w175640 (w695720 hm (w889803 hm (w695720 hm h₁) (w695720 hm h₂))) fun _ _ => by
        rw [max_neg_neg, neg_neg]
      inf := ?_ }
  intro P _ V I f hI hf
  exact w184746 ha hm hI (hf (Σ π, I π) Sigma.fst (w733139.v754757 .id') Sigma.snd)

end w439130.w618655
