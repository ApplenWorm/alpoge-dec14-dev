import P.M48071
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w753068
open Matrix NumberField Finset
open Module (finrank)
open L (w954675 w178655 w804354 w108612 w846479)
open E (w870640)
open w926680 (w871141)
section
variable {n m : ℕ} {L : w148367 n} {L₁ : w148367 m} {ι κ μ : Type} {F : w870640}
end
section
variable {D D' : w063846} {i : w231743 D D'} {c q c₁ C C' q₁ : ℕ} {s : w329807 i c q} {τ : w445784 s} (κ : w886229 τ c₁ C C' q₁)
end
theorem w889554 [w399838.T.Sc] (w075365 : w210422) (w366517 : w581521.w608183.T.w697220) (w754461 : w513712) (w209878 : w424224) (w770129 : w374916) : w581521.w608183.T.w718370 := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := w366517 c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨k, hk⟩ := h₀ C C' hC
  clear h₀
  refine ⟨(k + 11) * (c * c₁), fun D D' i q s τ q₁ κ hf q₂ H a a' ta w204830 hH hN j hj y hy => ?_⟩
  replace hk := hk D D' i q s τ q₁ κ q₂ a a' ta w204830
  have w022064 := s.w022064.2.1
  have jp := w254877 κ.b s.w451517.1.fa.2.2.1
  have := congrArg (· *ᵥ y) (w946033 w770129 τ (w540095 (w540095 κ.b.rat.2.1 (w513434 (a * a'⁻¹).1)) κ.b.rat.1) (fun j hj => ?_) j hj)
  · simpa only [← mulVec_mulVec, w226395 s.R' hy, zero_mulVec] using this
  have ar := fun σ => v447657 κ w754461 (a * a'⁻¹) (mul_mem ta.1 (inv_mem w204830.1)).1.1.1 σ j
  by_contra ne
  have x0 : w596062 κ j (a * a'⁻¹) ≠ 0 := fun z => ne (w231635 fun y => by
    have e : κ.b.J * s.R'.π j * κ.b.J' * w871141 (a * a'⁻¹).1 * (κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J') = 0 := (ar (.refl ℂ)).2 z
    have := congrArg (fun X => (s.R'.π j * κ.b.J' * X * κ.b.J) *ᵥ (1 - ∑ j, s.R'.π j) *ᵥ y) e
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ κ.b.J' κ.b.J, jp.a, w371712 s.R' j jp.e, Matrix.mul_assoc _ s.ε κ.b.J', jp.c,
      Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this ⊢
    rwa [← mulVec_mulVec, ← mulVec_mulVec, w226395 s.R' (w607510 s.R' jp.e (w894294 s.R' y)), mulVec_mulVec, Matrix.mul_assoc, jp.b,
      mulVec_mulVec] at this)
  have q0 := κ.b.w910061.2.1
  have p0 := ta.2.1
  have := s.w022064.1.pt.2.2.1
  have := w022064.pt.2.2.1
  have := s.fl.1.1
  have : NumberField ↥(s.L ⊔ s.L') := {}
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have w372150 : ∀ j, w650035 (s.L ⊔ s.L' ⊔ i.F) (s.R'.π j) := fun j p r =>
    le_sup_left (a := s.L ⊔ s.L') (le_sup_right (a := s.L) ((w022064.pr j).2.2.1 p r))
  have w359042 : w650035 (s.L ⊔ s.L' ⊔ i.F) κ.b.J := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 p r)
  have w759308 : w650035 (s.L ⊔ s.L' ⊔ i.F) κ.b.J' := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 p r)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ↥(s.L ⊔ s.L' ⊔ i.F), ξ.1 = w596062 κ j (a * a'⁻¹) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := ⟨⟨_, sum_mem fun p _ =>
    w540095 (w540095 (w540095 (w540095 (w540095 (w540095 (w540095 (w372150 j) w759308) (w513434 _)) w359042) (w886285 w372150)) w759308) (w513434 _)) w359042 p p⟩ *
      q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4), by push_cast; rfl⟩
  have w105730 : ∀ σ : ℂ ≃+* ℂ, σ ξ = σ (w596062 κ j (a * a'⁻¹)) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := fun σ => by simp [hξ]
  have w590009 : 1 ≤ q₁ + q₂ + H := by omega
  have := w209878 _ ξ τ.N ((q₁ + q₂ + H : ℕ) ^ (k + 11)) (fun z => by
      have := congrArg Subtype.val z
      rw [hξ] at this
      simp [x0, q0.ne', p0.ne'] at this)
    (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN)) (fun φ => ?_) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, ?_⟩
  · rw [← pow_mul] at this
    norm_cast at this
    exact hN.not_ge (this.trans (Nat.pow_le_pow_right w590009 (Nat.mul_le_mul_left _
      ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul s.w022064.2.2 κ.num.2.2.1)))))
  · obtain ⟨σ, e⟩ := v905798 _ φ
    have := (ar σ).1.trans hH
    simp only [← e, w105730, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((q₁ + q₂ + H : ℕ) : ℝ) * (q₁ + q₂ + H : ℕ) ^ k * ((q₁ + q₂ + H : ℕ) ^ 6 * (q₁ + q₂ + H : ℕ) ^ 4) := by
          gcongr
          exacts [this.trans (Nat.cast_le.2 (by omega)), by omega, by omega, by omega]
      _ = _ := by ring
  obtain ⟨l, rfl⟩ : ∃ l' : w682678, l'.1 = l := ⟨⟨l, Fact.out⟩, rfl⟩
  show ∏ φ : _ →+* ℂ, (τ.v l).ν (φ ξ) ≤ _
  have n1 : ∀ N : ℕ, (τ.v l).ν N ≤ 1 := fun N => (w075365 2).2.1 _ _ (isIntegral_natCast N)
  rw [Rat.cast_natCast, w152785]
  split_ifs with hl
  · obtain ⟨S, hS, cS⟩ := s.fl.2.2.2.2.2.1 l (τ.v l)
    obtain ⟨-, -, -, w575353, -, rc, -⟩ := τ.pl l hl
    have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (v596482 l)
    have c1 : 0 < c := Module.finrank_pos.trans_le s.w022064.2.2
    refine w361913 _ _ s.w022064.2.2 hf S hS _ (τ.v l).ν.nonneg ξ A1 (ρ := max (τ.r l) (l.1 ^ τ.a l)⁻¹) (by positivity) ?_ fun σ => ?_
    · obtain e | e := max_choice (τ.r l) (l.1 ^ τ.a l)⁻¹ <;> rw [e]
      exacts [by rwa [← one_div, le_div_iff₀ (by positivity)],
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ A1) (by positivity)]
    have u : (τ.v l).ν (σ ξ) ≤ (τ.v l).ν (σ (w596062 κ j (a * a'⁻¹)) * q₁ ^ k) := by
      rw [w105730, map_mul]; exact mul_le_of_le_one_right ((τ.v l).ν.nonneg _) (by exact_mod_cast n1 (q₁ ^ 6 * q₂ ^ 4))
    obtain ⟨u₁, w188269⟩ := hk j hj l hl σ
    exact ⟨u.trans (u₁.trans_eq (pow_mul' _ _ _)), fun nb => (w188269 fun ⟨ρ, p, e⟩ => nb ((cS ρ p).imp fun _ w =>
      ⟨w.1, fun z m => (e z m).trans (w.2 z m)⟩)).imp u.trans fun w e => u.trans (w e)⟩
  · refine prod_le_one₀ (fun _ _ => (τ.v l).ν.nonneg _) fun φ _ => ?_
    obtain ⟨σ, e⟩ := v905798 _ φ
    have w603763 : ∀ N : ℕ, 0 < N → 0 < (τ.v l).ν N := fun N p => (τ.v l).ν.pos (Nat.cast_ne_zero.2 p.ne')
    have u₁ := w603763 _ q0
    have w188269 := w603763 _ p0
    have w889891 := fun j => w614080 σ w075365 (τ.v l).toVal (w022064.pr j).2.1 κ.num.1 q0
    have w521249 := w614080 σ w075365 (τ.v l).toVal κ.b.rat.2.2.1 dvd_rfl q0
    have w781913 := w614080 σ w075365 (τ.v l).toVal κ.b.rat.2.2.2.1 dvd_rfl q0
    have w277002 := w137032 ((one_le_inv₀ u₁).2 (n1 _)) w889891
    have G : ∀ a a', κ.w062698 q₂ a → κ.w062698 q₂ a' → w779333 (τ.v l).toVal (((τ.v l).ν q₂)⁻¹ * ((τ.v l).ν q₂)⁻¹) (w871141 (a * a'⁻¹).1) :=
      fun a a' p p' => by
        rw [← w106470 (τ.v l), map_mul, map_inv, w378530]
        exact w786225 _ (((p.2.2 l).1 hl).1.mul ((p'.2.2 l).1 hl).2 (by positivity) (by positivity))
    have := w225939 ((((((((w889891 j).mul w781913 (by positivity) (by positivity)).mul (G a a' ta w204830) (by positivity) (by positivity)).mul w521249
      (by positivity) (by positivity)).mul w277002 (by positivity) (by positivity)).mul w781913 (by positivity) (by positivity)).mul
      (G a' a w204830 ta) (by positivity) (by positivity)).mul w521249 (by positivity) (by positivity)) (by positivity)
    rw [← e, w105730, mul_right_comm, map_mul, map_mul, w596062, v767815, show (a * a'⁻¹)⁻¹ = a' * a⁻¹ by group]
    simp only [w471523, w085679, w547636, w387720, w496204, map_mul, map_pow]
    refine mul_le_one₀ ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)) (by positivity)
      (pow_le_one₀ u₁.le (n1 _))
end w581521.w608183.w753068
