module
public import P.M63480
public import P.M90161
public import P.M42796
public import P.M16074

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

private theorem w280718 {x : L} {r : ℝ} (h : ∀ φ : L →+* ℂ, ‖φ x‖ ≤ r) :
    NumberField.house x ≤ r :=
  (NumberField.canonicalEmbedding.norm_le_iff x r).2 h

private theorem w987307 {N a : ℝ} {d : ℕ} (hd : 0 < d) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (h : N ≤ a ^ d) : N ^ ((1 : ℝ) / d) ≤ a := by
  calc N ^ ((1 : ℝ) / d) ≤ (a ^ d) ^ ((1 : ℝ) / d) := Real.rpow_le_rpow hN h (by positivity)
    _ = a := by rw [one_div, Real.pow_rpow_inv_natCast ha hd.ne']

private theorem w340497 (p : v921748 L) : p.1.v113605 ≠ ⊥ := by
  intro h
  have hm : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.v113605 := w575112 p.1.ι
  rw [h, Ideal.mem_bot] at hm
  exact (Nat.cast_ne_zero.2 p.1.P.2.ne_zero) hm

namespace w656129
variable (D : w656129 w c c₁ k κ w255117 w875734)

theorem w810595 : Disjoint D.Ps D.P₂ := by
  rw [Finset.disjoint_left]
  intro p hp hp2
  exact (D.w890233 p hp).2.2.2.2 ((w178594 D.Qs p).1 hp2)

theorem w226859 : ∑ p ∈ D.P₂, w.w866283 p = Real.log D.N₀ := by
  classical
  have h := w023617 (L := L) D.Qs (fun _ => (1 : ℝ))
  rw [Finset.filter_true_of_mem fun Q hQ => (D.w552826 Q hQ).1] at h
  simp only [mul_one] at h
  have hw : ∀ p : v921748 L, w.w866283 p = Real.log (p.1.P : ℕ) / Module.finrank ℚ L := by
    intro p
    simp only [Ext.w866283]
    rw [w.v462080]
  simp only [hw]
  rw [show D.P₂ = w247074 D.Qs from rfl, h, w656129.N₀, Nat.cast_prod,
    Real.log_prod (fun Q _ => by exact_mod_cast Q.2.ne_zero)]

open Classical in
theorem w455671 (hc : 20 * c₁ + 1 ≤ c) :
    ∃ π : v921748 L → 𝓞 L, ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.w663594 p ≠ ⊥ ∧ D.w663594 p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c₁ * ((Ideal.absNorm (D.w663594 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
  have w857782 : (1 : ℝ) ≤ D.sc.T := by linarith [D.sc.w487912]
  have w404670 : (0 : ℝ) ≤ D.sc.T := by linarith
  have hT' : D.sc'.T = D.sc.T ^ 20 := D.inner'.2.2.2.2.1
  have w787238 : D.sc.T ≤ D.sc.T ^ 20 := le_self_pow₀ w857782 (by norm_num)
  have w706041 : D.sc'.T ^ c₁ = D.sc.T ^ (20 * c₁) := by rw [hT', ← pow_mul]
  have hd : 0 < Fintype.card w.D := w.v598649
  have hdr : Fintype.card w.D = Module.finrank ℤ (𝓞 L) := by
    rw [w.v462080, NumberField.RingOfIntegers.rank]
  have hm0 : 0 < w.m0 := w.w949725.w768198
  have w916902 : (100 : ℝ) ≤ w.w809109 := w.w949725.hundred
  have w681601 : 0 < D.N₀ := Finset.prod_pos fun Q _ => Q.2.pos
  have hN₀ : (1 : ℝ) ≤ D.N₀ := by exact_mod_cast w681601
  have hu : ∀ α, D.sc.T ^ c ≤ (D.u α : ℝ) := by
    intro α
    have hq : (1 : ℝ) ≤ (D.q₀ : ℝ) ^ ((((D.w785716 α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast D.q₀.2.one_lt.le) (by positivity)
    exact le_trans (le_mul_of_one_le_right (pow_nonneg w404670 _) hq) (D.w990192 α)
  have w462571 : D.sc.T ^ (20 * c₁) * D.sc.T ≤ D.sc.T ^ c := by
    rw [← pow_succ]; exact pow_le_pow_right₀ w857782 hc
  have w420389 : D.sc.T ^ (20 * c₁) ≤ D.sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
  have w976298 : ∀ α, (D.Ω α : ℝ) = w.m0 * (D.N₀ * D.u α) := by
    intro α; simp only [w656129.Ω, w656129.M]; push_cast; ring
  have w882262 : Ideal.span {((w.m0 : ℕ) : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hm0.ne'
  have w968821 := fun p : v921748 L => w.w949725.short p.1.v113605 (w340497 p)
  choose πs w113218 𝔪 w253300 w450633 hφ using w968821
  refine ⟨fun p => if p ∈ D.Ps then πs p else ((p.1.P : ℕ) : 𝓞 L), ?_⟩
  intro p hp
  by_cases hPs : p ∈ D.Ps
  · have hn : D.w663594 p = p.1.v113605 * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      rw [w656129.w663594, if_pos hPs]; rfl
    obtain ⟨-, w860387, w790002, -, -⟩ := D.w890233 p hPs
    obtain ⟨w003307, -, hf⟩ := w993584.w219854 p
    simp only [if_pos hPs]
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have w704251 : ((p.1.P : ℕ) : ℝ) ≤ D.sc.T := le_trans (le_self_pow₀ hP1 hd.ne') w790002
    have w251034 : w.w809109 ≤ D.sc.T ^ 20 := le_trans (by linarith) w787238
    have w984532 : (Ideal.absNorm p.1.v113605 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := by
      rw [w003307]; push_cast
      exact pow_le_pow_right₀ hP1 (by rw [w.v462080]; exact hf)
    have w652634 : (1 : ℝ) ≤ (Ideal.absNorm p.1.v113605 : ℝ) := by
      rw [w003307]; push_cast; exact one_le_pow₀ hP1
    have w432456 : (Ideal.absNorm p.1.v113605 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ ((p.1.P : ℕ) : ℝ) :=
      w987307 hd (by positivity) (by linarith) w984532
    have w940577 : (1 : ℝ) ≤ (Ideal.absNorm p.1.v113605 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) :=
      Real.one_le_rpow w652634 (by positivity)
    have w110773 : w.w809109 * ((p.1.P : ℕ) : ℝ) ≤ D.sc.T ^ 20 := by
      calc w.w809109 * ((p.1.P : ℕ) : ℝ) ≤ D.sc.T * D.sc.T := mul_le_mul (by linarith) w704251 (by linarith) w404670
        _ = D.sc.T ^ 2 := by ring
        _ ≤ D.sc.T ^ 20 := pow_le_pow_right₀ w857782 (by norm_num)
    refine ⟨RingHom.mem_ker.1 (w113218 p), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have h2 : p.1.v113605 * 𝔪 p = ⊥ := by
        rw [← w253300 p, h0]; exact Ideal.span_singleton_eq_bot.2 rfl
      rcases Ideal.mul_eq_bot.1 h2 with h | h
      · exact w340497 p h
      · have h3 := w450633 p
        rw [h] at h3
        exact w882262 (le_bot_iff.1 h3)
    · rw [hT']
      refine w280718 fun φ => ?_
      calc ‖φ (πs p : L)‖
          ≤ w.w809109 * (Ideal.absNorm p.1.v113605 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) := (hφ p φ).1
        _ ≤ w.w809109 * ((p.1.P : ℕ) : ℝ) := mul_le_mul_of_nonneg_left w432456 (by linarith)
        _ ≤ D.sc.T ^ 20 := w110773
    · rw [hT']
      refine w280718 fun φ => ?_
      have h1 : 1 ≤ w.w809109 * ‖φ (πs p : L)‖ := le_trans w940577 (hφ p φ).2
      have hpos : 0 < ‖φ (πs p : L)‖ := by
        rcases (norm_nonneg (φ (πs p : L))).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at h1; linarith
      rw [map_inv₀, norm_inv, ← one_div, div_le_iff₀ hpos]
      calc (1 : ℝ) ≤ w.w809109 * ‖φ (πs p : L)‖ := h1
        _ ≤ D.sc.T ^ 20 * ‖φ (πs p : L)‖ := mul_le_mul_of_nonneg_right w251034 (norm_nonneg _)
    · rw [hn, Ne, Ideal.mul_eq_bot, not_or]; exact ⟨w340497 p, w882262⟩
    · rw [hn, w253300 p]; exact Ideal.mul_mono_right (w450633 p)
    · intro α
      have hN : (Ideal.absNorm (D.w663594 p) : ℝ) ≤ (((p.1.P : ℕ) : ℝ) * w.m0) ^ Fintype.card w.D := by
        rw [hn, map_mul, Ideal.absNorm_span_natCast, ← hdr]; push_cast
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right w984532 (by positivity)
      have hr := w987307 hd (by positivity) (by positivity) hN
      rw [w706041, w976298 α]
      calc D.sc.T ^ (20 * c₁) * (Ideal.absNorm (D.w663594 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
          ≤ D.sc.T ^ (20 * c₁) * (((p.1.P : ℕ) : ℝ) * w.m0) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = (D.sc.T ^ (20 * c₁) * ((p.1.P : ℕ) : ℝ)) * w.m0 := by ring
        _ ≤ (D.sc.T ^ (20 * c₁) * D.sc.T) * w.m0 := by gcongr
        _ ≤ D.u α * w.m0 := by gcongr; exact le_trans w462571 (hu α)
        _ ≤ (D.N₀ * D.u α) * w.m0 := by gcongr; exact le_mul_of_one_le_left (by positivity) hN₀
        _ = w.m0 * (D.N₀ * D.u α) := by ring
  · have hP2 : p ∈ D.P₂ := (Finset.mem_union.1 hp).resolve_left hPs
    have hQ : p.1.P ∈ D.Qs := (w178594 D.Qs p).1 hP2
    obtain ⟨-, -, w869645, -⟩ := D.w552826 _ hQ
    have hn : D.w663594 p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
      rw [w656129.w663594, if_neg hPs]
    simp only [if_neg hPs]
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have hcast : ((((p.1.P : ℕ) : 𝓞 L)) : L) = ((p.1.P : ℕ) : L) := by simp
    have hmN : w.m0 * D.N₀ ≠ 0 := Nat.mul_ne_zero hm0.ne' w681601.ne'
    refine ⟨RingHom.mem_ker.1 (w575112 p.1.ι), Nat.cast_ne_zero.2 p.1.P.2.ne_zero, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hT']
      refine w280718 fun φ => ?_
      rw [hcast, map_natCast, Complex.norm_natCast]
      exact le_trans w869645 w787238
    · rw [hT']
      refine w280718 fun φ => ?_
      rw [hcast, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
      exact le_trans (inv_le_one_of_one_le₀ hP1) (le_trans w857782 w787238)
    · rw [hn, Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hmN
    · rw [hn, Ideal.span_singleton_le_span_singleton]
      exact Nat.cast_dvd_cast (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun Q : Nat.Primes => (Q : ℕ)) hQ) _)
    · intro α
      have hN : (Ideal.absNorm (D.w663594 p) : ℝ) ≤ ((w.m0 * D.N₀ : ℕ) : ℝ) ^ Fintype.card w.D := by
        rw [hn, Ideal.absNorm_span_natCast, ← hdr, Nat.cast_pow]
      have hr := w987307 hd (by positivity) (by positivity) hN
      rw [w706041, w976298 α]
      calc D.sc.T ^ (20 * c₁) * (Ideal.absNorm (D.w663594 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
          ≤ D.sc.T ^ (20 * c₁) * ((w.m0 * D.N₀ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = D.sc.T ^ (20 * c₁) * ((w.m0 : ℝ) * D.N₀) := by push_cast; ring
        _ ≤ D.u α * ((w.m0 : ℝ) * D.N₀) := by gcongr; exact le_trans w420389 (hu α)
        _ = w.m0 * (D.N₀ * D.u α) := by ring

end w656129
end w883580.Field.v690086
