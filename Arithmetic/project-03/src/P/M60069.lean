module

public import P.M66888
public import P.M72769

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : w441728 → w049791 → ℕ → Prop} {D w886607 X : Type} [Fintype D] [Fintype w886607] [Fintype X]

lemma w553454 : card (w084172 D w886607) = 2 * (card D * card D) + card w886607 := by simp

lemma w971786 : card (w557457 D w886607) + card (w161820 D w886607) = 640 * card (D × w084172 D w886607 × w084172 D w886607) ∧
    card (w161820 D w886607) ≤ card (w557457 D w886607) := by
  have kinds : card (w050441 D w886607) + (card (w161820 D w886607) + card (w161820 D w886607)) = card (D × w084172 D w886607 × w084172 D w886607) := by
    rw [← Fintype.card_of_bijective (w776957 (D := D) (w886607 := w886607)), Fintype.card_sum, Fintype.card_sum]
  have sum : card (w557457 D w886607) = card (w050441 D w886607) * 640 + card (w161820 D w886607) * 1279 := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_const, card_univ, smul_eq_mul]
  omega

private lemma w759759 {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  have low := Nat.lt_pow_succ_log_self one_lt_two (4 * (d * d))
  have high := Nat.pow_log_le_self 2 (x := 4 * (d * d)) (by positivity)
  refine ⟨Nat.log 2 (4 * (d * d)) + 1, 2 ^ (Nat.log 2 (4 * (d * d)) + 1) - 2 * (d * d), ?_, ?_, ?_⟩ <;> omega

section Count
variable (w376869 : card (w084172 D w886607) ≤ 8 * (card D * card D)) (h2 : card (w084172 D w886607) ≤ 2 * card w886607)

include w376869 in
lemma w477441 : 40960 * card (w557457 D w886607) ≤ (40960 * card D) ^ 5 := by
  have h := (Nat.le_add_right _ _).trans_eq (w971786 (D := D) (w886607 := w886607)).1
  rw [Fintype.card_prod, Fintype.card_prod] at h
  calc 40960 * card (w557457 D w886607)
      ≤ 40960 * (640 * (card D * (8 * (card D * card D) * (8 * (card D * card D))))) := by
        refine Nat.mul_le_mul_left _ (h.trans ?_)
        gcongr
    _ = 40960 ^ 2 * card D ^ 5 := by ring
    _ ≤ 40960 ^ 5 * card D ^ 5 := by gcongr; norm_num
    _ = (40960 * card D) ^ 5 := (mul_pow ..).symm

include w376869 h2 in
lemma w551298 : (card (w557457 D w886607) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × w084172 D w886607 × w084172 D w886607) := by
  have part : card (D × w084172 D w886607 × w084172 D w886607) ≤ 16 * card (w161820 D w886607) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    calc card D * (card (w084172 D w886607) * card (w084172 D w886607)) ≤ card D * (8 * (card D * card D) * (2 * card w886607)) := by gcongr
      _ = 16 * card (w161820 D w886607) := by simp only [Fintype.card_prod]; ring
  have w936830 := (Nat.cast_le (α := ℝ)).2 part
  have sum := congrArg (Nat.cast (R := ℝ)) (w971786 (D := D) (w886607 := w886607)).1
  push_cast at w936830 sum
  linarith

end Count

private lemma w604157 {w370372 s : ℕ} {π : D → Equiv.Perm X} (h : v735472 w370372 s π) :
    v735472 w370372 s fun k : w557457 D w886607 => w356495 π k.1 true * (w356495 π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, w604643, comm⟩ := h
  have w803683 : ∀ l : w084172 D w886607, v075571 π l ∈ w145145 e := by
    rintro (l | l)
    exacts [comm _, one_mem _]
  have w885312 : ∀ (q : w050441 D w886607 ⊕ w161820 D w886607) b, w356495 π q b ∈ w145145 e := by
    rintro (k | g) (_ | _)
    exacts [w803683 _, mul_mem (w803683 _) (comm _), comm _, comm _]
  exact ⟨Y, _, e, w604643, fun k => mul_mem (w885312 _ _) (inv_mem (w885312 _ _))⟩

private lemma w489778 {x x' d L c : ℕ} {δ Ψ w306442 Φ w974855 : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ w974855) (hΦ : x * d * Ψ ≤ Φ)
    (h : x' * L ^ 2 * w306442 ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * w306442 ≤ (1 + δ) * Φ + (d * c : ℕ) * w974855 ^ 2 :=
  calc x' * (d * (L * L) : ℕ) * w306442 = d * (x' * L ^ 2 * w306442) := by push_cast; ring
    _ ≤ d * ((1 + δ) * x * Ψ + c * x' ^ 2) := by gcongr
    _ = (1 + δ) * (x * d * Ψ) + (d * c : ℕ) * x' ^ 2 := by push_cast;       ring
    _ ≤ (1 + δ) * Φ + (d * c : ℕ) * w974855 ^ 2 := by gcongr

private lemma w872894 {u B : ℕ} {δ Φ w974855 : ℝ} (w522544 : 0 ≤ δ) (hδ : δ ≤ 1) (w966046 : 0 ≤ w974855) (hX : w974855 ≤ B)
    (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * w974855 ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 :=
  calc (1 + δ) * Φ + u * w974855 ^ 2 ≤ (1 + δ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ ≤ (1 + 1 : ℝ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ = (u + 2 : ℝ) * B ^ 2 := by ring
    _ ≤ (u + 2 : ℝ) ^ 2 * B ^ 2 := by
        gcongr
        exact le_self_pow₀ (by linarith [u.cast_nonneg (α := ℝ)]) two_ne_zero
    _ = ((u + 2) * B : ℕ) ^ 2 := by push_cast; ring

private lemma w939130 {x A m u c t : ℕ} {δ y Ψ Φ w974855 : ℝ} (w522544 : 0 ≤ δ) (hδ : 4 * δ ≤ 1) (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ)
    (hx : x ≤ w974855) (hy0 : 0 ≤ y) (hy : y ≤ w974855) (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * w974855 ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * w974855 ^ 2 := by
  have hX : 0 ≤ w974855 := hy0.trans hy
  have ht' : (u + 2 * (m * c) : ℝ) ≤ t := by exact_mod_cast ht
  have pos : 0 ≤ 1 - 4 * δ := by linarith
  have once : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have w922021 : (1 - 4 * δ) * (1 + δ) * (1 + δ) ≤ 1 - δ := by nlinarith [mul_nonneg w522544 (mul_nonneg w522544 w522544)]
  have main : x * m * ((1 + δ) * (Ψ / 640)) ≤ (1 - δ) * Φ + u * w974855 ^ 2 :=
    calc x * m * ((1 + δ) * (Ψ / 640)) ≤ x * ((1 - 4 * δ) * 640 * A) * ((1 + δ) * (Ψ / 640)) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (x * A * Ψ) := by ring
      _ ≤ (1 - 4 * δ) * (1 + δ) * ((1 + δ) * Φ + u * w974855 ^ 2) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (1 + δ) * Φ + (1 - 4 * δ) * (1 + δ) * (u * w974855 ^ 2) := by ring
      _ ≤ (1 - δ) * Φ + 1 * (u * w974855 ^ 2) := by gcongr
      _ = (1 - δ) * Φ + u * w974855 ^ 2 := by ring
  calc x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y)
      = x * m * ((1 + δ) * (Ψ / 640)) + m * c * (x * x + x * y) := by ring
    _ ≤ (1 - δ) * Φ + u * w974855 ^ 2 + m * c * (w974855 * w974855 + w974855 * w974855) := by gcongr
    _ = (1 - δ) * Φ + (u + 2 * (m * c)) * w974855 ^ 2 := by ring
    _ ≤ (1 - δ) * Φ + t * w974855 ^ 2 := by gcongr

private lemma w127689 {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma w575554 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → w679305 𝓕 p j) {a : ℕ} (hL : card (w084172 D w886607) = 2 ^ a)
    (hL2 : 2 ≤ card (w084172 D w886607))
    (w464261 : (card (w557457 D w886607) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × w084172 D w886607 × w084172 D w886607)) (c : ℕ) :
    ∃ t f, w359270 hyp D (w557457 D w886607) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have w998579 : card (v188849 a) = 2 ^ a := by simp
  obtain ⟨c₁, merge⟩ := v941934 D (v188849 a) (w084172 D w886607) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq (w998579.trans hL.symm)) c hδ
  obtain ⟨c₂, cross⟩ := star D w886607 c₁ hδ
  obtain ⟨t, h₁, w075934, hd, w849384, w725415⟩ : ∃ t, c₁ ≤ t ∧ c₁ * c₂ + c₂ ≤ t ∧ card D + 1 ≤ t ∧
      card D * c₁ + 2 * (card (w557457 D w886607) * c₂) ≤ t ∧ 6 + c₂ * (card D * c₁ + 3) ≤ t :=
    ⟨c₁ + (c₁ * c₂ + c₂) + (card D + 1) + (card D * c₁ + 2 * (card (w557457 D w886607) * c₂)) + (6 + c₂ * (card D * c₁ + 3)),
      by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → v188849 a),
    fun 𝒜 nR N K w370372 s B w974855 Φ ok hy w815056 sd hΦ H => ?_⟩
  have hX := H.w900288
  obtain ⟨X, _, _, π, Ψ, w273347, sym, state, w250974⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.w232403 (by omega))
  obtain ⟨w306442, w106039, w143042⟩ := merge 𝒜 X X' π π' ε v nR N K B Ψ lift state (sd.w476815 h₁) (w250974.trans hΦ)
  have w755921 : (card X' : ℝ) * 2 ≤ w974855 :=
    le_trans (by exact_mod_cast w127689 (hL2.trans_eq (hL.trans w998579.symm)) ε) w273347
  have w252467 : (card X' : ℝ) ≤ w974855 := by linarith
  have hXB : card X' ≤ B := by exact_mod_cast w252467.trans sd.nodes
  have w995586 := w489778 hδ.le w252467 w250974 w143042
  rw [← Fintype.card_prod, ← Fintype.card_prod] at w995586
  have load : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) := le_trans (by nlinarith) (Nat.mul_le_mul_right _ w075934)
  have state₂ := cross 𝒜 X' π' nR _ _ ((card D * c₁ + 2) * B) w306442 ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) w106039 (load.trans_lt sd.load)
    (w995586.trans (w872894 hδ.le (by norm_num) hX sd.nodes hΦ)) sd.w299399
    (sd.w952150 (Nat.mul_le_mul (by omega) hXB) (by omega))
  have count : N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + t * B :=
    calc N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + 6 * B + c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
      _ = N + (6 + c₂ * (card D * c₁ + 3)) * B := by ring
      _ ≤ N + t * B := by gcongr
  obtain ⟨Y, _, e, w604643, comm⟩ := w604157 (w886607 := w886607) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith, ⟨Y, _, e, w604643.trans (Nat.le_mul_of_pos_left _ (by omega)), comm⟩,
    (state₂.w855738 (.refl _)).mono (by omega) (by gcongr; omega) count load le_rfl, ?_⟩
  have w120671 : 0 ≤ Φ := le_trans (mul_nonneg (by positivity) state.v479103) w250974
  exact w939130 hδ.le (by norm_num) w106039.v479103 w120671 w252467 (by positivity) (sd.w633090 (by omega)) w464261 w849384 w995586

lemma w359609 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → w679305 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ σ, 0 < card (w557457 D (Fin σ)) ∧ 40960 * card (w557457 D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, w359270 hyp D (w557457 D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, ha, w376869, h2⟩ := w759759 hD
  have hL : card (w084172 D (Fin σ)) = 2 ^ a := by rw [w553454, Fintype.card_fin, ha]
  have w223204 := Nat.mul_pos hD hD
  have hσ : 0 < σ := by omega
  refine ⟨σ, lt_of_lt_of_le ?_ w971786.2, w477441 (hL ▸ w376869), w575554 hh hL (by omega)
    (w551298 (hL ▸ w376869) (by rwa [hL, Fintype.card_fin]))⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  positivity

end
end w357961.v810778.v900361
