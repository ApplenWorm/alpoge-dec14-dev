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

lemma w553454 : card (w084172 D w886607) = 2 * (card D * card D) + card w886607 := by
  simp [w084172]

lemma w971786 : card (w557457 D w886607) + card (w161820 D w886607) = 640 * card (D × w084172 D w886607 × w084172 D w886607) ∧
    card (w161820 D w886607) ≤ card (w557457 D w886607) := by
  have h := Fintype.card_of_bijective (w776957 (D := D) (w886607 := w886607))
  rw [Fintype.card_sum, Fintype.card_sum] at h
  have e : card (w557457 D w886607) = card (w050441 D w886607) * 640 + card (w161820 D w886607) * 1279 := by
    rw [Fintype.card_congr ((Equiv.sumSigmaDistrib fun q : w050441 D w886607 ⊕ w161820 D w886607 =>
      Fin (q.elim (fun _ => 640) fun _ => 1279)).trans
      ((Equiv.sigmaEquivProd (w050441 D w886607) (Fin 640)).sumCongr
        (Equiv.sigmaEquivProd (w161820 D w886607) (Fin 1279)))),
      Fintype.card_sum, Fintype.card_prod (w050441 D w886607), Fintype.card_prod (w161820 D w886607), Fintype.card_fin,
      Fintype.card_fin]
  omega

private lemma w759759 {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  obtain ⟨q, hq⟩ : ∃ q, q = d * d := ⟨_, rfl⟩
  have w190203 : 0 < q := hq ▸ Nat.mul_pos hd hd
  have h1 : 4 * q < 2 ^ (Nat.log 2 (4 * q) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 := Nat.pow_log_le_self 2 (by omega : 4 * q ≠ 0)
  rw [pow_succ] at h1
  rw [← hq]
  refine ⟨Nat.log 2 (4 * q) + 1, 2 ^ Nat.log 2 (4 * q) * 2 - 2 * q, ?_⟩
  rw [pow_succ]
  omega

section Count
variable (w376869 : card (w084172 D w886607) ≤ 8 * (card D * card D)) (h2 : card (w084172 D w886607) ≤ 2 * card w886607)

include w376869 in
lemma w477441 : 40960 * card (w557457 D w886607) ≤ (40960 * card D) ^ 5 := by
  have h := (w971786 (D := D) (w886607 := w886607)).1
  have : card (w557457 D w886607) ≤ 640 * card (D × w084172 D w886607 × w084172 D w886607) := by omega
  simp only [Fintype.card_prod] at this
  nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul w376869 w376869), Nat.zero_le (card D ^ 5)]

include w376869 h2 in
lemma w551298 :
    (card (w557457 D w886607) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × w084172 D w886607 × w084172 D w886607) := by
  have h := (w971786 (D := D) (w886607 := w886607)).1
  have hk : card (D × w084172 D w886607 × w084172 D w886607) ≤ 16 * card (w161820 D w886607) := by
    simp only [Fintype.card_prod]
    nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul w376869 h2)]
  rify at h hk
  rw [show (1 - 4 * (40960 : ℝ)⁻¹) * 640 = 640 - 1 / 16 by norm_num]
  linarith

end Count

private lemma w604157 {w370372 s : ℕ} {π : D → Equiv.Perm X} (h : v735472 w370372 s π) :
    v735472 w370372 s fun k : w557457 D w886607 => w356495 π k.1 true * (w356495 π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, hY, hπ⟩ := h
  have w111155 : ∀ l : w084172 D w886607, v075571 π l ∈ w145145 e := by
    rintro (l | l)
    exacts [hπ _, one_mem _]
  have hvs : ∀ (q : w050441 D w886607 ⊕ w161820 D w886607) b, w356495 π q b ∈ w145145 e := by
    rintro (k | g) (_ | _)
    exacts [w111155 _, mul_mem (w111155 _) (hπ _), hπ _, hπ _]
  exact ⟨Y, _, e, hY, fun k => mul_mem (hvs _ _) (inv_mem (hvs _ _))⟩

private lemma w489778 {x x' d L c : ℕ} {δ Ψ w306442 Φ w974855 : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ w974855)
    (hΦ : x * d * Ψ ≤ Φ) (h : x' * L ^ 2 * w306442 ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * w306442 ≤ (1 + δ) * Φ + (d * c : ℕ) * w974855 ^ 2 := by
  push_cast
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 := mul_le_mul_of_nonneg_left h hd
  have h2 : (1 + δ) * (x * d * Ψ) ≤ (1 + δ) * Φ := mul_le_mul_of_nonneg_left hΦ (by linarith)
  have h3 : (x' : ℝ) ^ 2 ≤ w974855 ^ 2 := pow_le_pow_left₀ x'.cast_nonneg hx 2
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hd c.cast_nonneg)
  linarith

private lemma w872894 {u B : ℕ} {δ Φ w974855 : ℝ} (w522544 : 0 ≤ δ) (hδ : δ ≤ 1) (w966046 : 0 ≤ w974855)
    (hX : w974855 ≤ B) (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * w974855 ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 := by
  push_cast
  have hB : (0 : ℝ) ≤ B := w966046.trans hX
  have hu : (0 : ℝ) ≤ u := u.cast_nonneg
  have h1 : (1 + δ) * Φ ≤ 2 * B ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 1 + δ),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) (sq_nonneg (B : ℝ))]
  have h2 : (u : ℝ) * w974855 ^ 2 ≤ u * B ^ 2 := by gcongr
  nlinarith [mul_nonneg (mul_nonneg hu (by linarith : (0 : ℝ) ≤ u + 3)) (sq_nonneg (B : ℝ)),
    sq_nonneg (B : ℝ)]

private lemma w939130 {x A m u c t : ℕ} {δ y Ψ Φ w974855 : ℝ} (w522544 : 0 ≤ δ) (hδ : 4 * δ ≤ 1)
    (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ) (hx : x ≤ w974855) (hy0 : 0 ≤ y) (hy : y ≤ w974855)
    (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * w974855 ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * w974855 ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have w171211 : (0 : ℝ) ≤ m * c := mul_nonneg m.cast_nonneg c.cast_nonneg
  have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
  have ht' : ((u + 2 * (m * c) : ℕ) : ℝ) ≤ t := by exact_mod_cast ht
  push_cast at ht'
  have e1 : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have e2 : (1 - 4 * δ) * (1 + δ) ^ 2 ≤ 1 - δ := by nlinarith [mul_nonneg w522544 (mul_nonneg w522544 w522544)]
  have s1 := mul_le_mul_of_nonneg_left hm (mul_nonneg hx0 hΨ)
  have s2 := mul_le_mul_of_nonneg_left h (by nlinarith : 0 ≤ (1 + δ) * (1 - 4 * δ))
  have w624511 := mul_le_mul_of_nonneg_right e2 hΦ
  have w886459 := mul_le_mul_of_nonneg_right e1 (mul_nonneg hu0 (sq_nonneg w974855))
  have w407511 := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hx0 hx) w171211
  have w215507 := mul_le_mul_of_nonneg_left (mul_le_mul hx hy hy0 (hx0.trans hx)) w171211
  have w550863 := mul_le_mul_of_nonneg_right ht' (sq_nonneg w974855)
  have w228407 := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 1 + δ)
  linarith

private lemma w127689 {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma w575554 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → w679305 𝓕 p j) {a : ℕ} (hL : card (w084172 D w886607) = 2 ^ a)
    (hL2 : 2 ≤ card (w084172 D w886607))
    (w464261 : (card (w557457 D w886607) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × w084172 D w886607 × w084172 D w886607)) (c : ℕ) :
    ∃ t f, w359270 hyp D (w557457 D w886607) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have w086498 : card (v188849 a) = card (w084172 D w886607) := by rw [hL]; simp
  obtain ⟨c₁, h₁⟩ := v941934 D (v188849 a) (w084172 D w886607) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq w086498) c hδ
  obtain ⟨c₂, h₂⟩ := star D w886607 c₁ hδ
  obtain ⟨t, ht⟩ : ∃ t, t = c₁ + (c₁ * c₂ + c₂) + (card D + 1) +
    (card D * c₁ + 2 * (card (w557457 D w886607) * c₂)) + (6 + c₂ * (card D * c₁ + 3)) := ⟨_, rfl⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → v188849 a), ?_⟩
  rintro 𝒜 nR N K w370372 s B w974855 Φ ok hy hk sd hΦ ⟨X, _, _, π, Ψ, w273347, sym, w131407, w250974⟩
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    w933934.unfold (F := Fin (2 * card D + 1) → v188849 a) sym (sd.w232403 (c := card D) (by omega))
  have w755921 := w127689 (by rwa [w086498]) ε
  have w966046 : (0 : ℝ) ≤ card X := (card X).cast_nonneg
  have hX' : (card X' : ℝ) * 2 ≤ card X := by exact_mod_cast w755921
  have w876650 : (card X' : ℝ) ≤ w974855 := by linarith [(card X').cast_nonneg (α := ℝ)]
  have w430182 : card X' ≤ B := by exact_mod_cast w876650.trans sd.nodes
  have w216465 : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) :=
    calc c₂ * (c₁ * (K + 1) + 1) ≤ (c₁ * c₂ + c₂) * (K + 1) := by nlinarith [Nat.zero_le (c₂ * K)]
      _ ≤ t * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨w306442, ns', w304610⟩ :=
    h₁ 𝒜 X X' π π' ε v nR N K B Ψ lift w131407 (sd.w476815 (by omega)) (w250974.trans hΦ)
  have hA : card (D × w084172 D w886607 × w084172 D w886607) = card D * (card (w084172 D w886607) * card (w084172 D w886607)) := by
    simp only [Fintype.card_prod]
  have w504903 := w489778 (d := card D) hδ.le w876650 w250974 w304610
  have tb := w872894 (u := card D * c₁) hδ.le (by norm_num) (by linarith) sd.nodes hΦ
  have s₁ := h₂ 𝒜 X' π' nR (N + 6 * B) (c₁ * (K + 1)) ((card D * c₁ + 2) * B) w306442 ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) ns' (lt_of_le_of_lt w216465 sd.load)
    (by rw [hA]; exact w504903.trans tb)
    sd.w299399 (sd.w952150 (Nat.mul_le_mul (by omega) w430182) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := w604157 (w886607 := w886607) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith,
    ⟨Y, _, e, hY.trans (Nat.le_mul_of_pos_left _ (by omega)), hc⟩,
    (s₁.w855738 (Equiv.refl _)).mono (by omega) ?_ ?_ w216465 le_rfl, ?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) w430182)) _
  · have h1 : c₂ * ((card D * c₁ + 2) * B + card X') ≤ c₂ * (card D * c₁ + 3) * B :=
      calc _ ≤ c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
        _ = _ := by ring
    have h2 : (6 + c₂ * (card D * c₁ + 3)) * B ≤ t * B := Nat.mul_le_mul_right _ (by omega)
    have h3 : (6 + c₂ * (card D * c₁ + 3)) * B = 6 * B + c₂ * (card D * c₁ + 3) * B := by ring
    omega
  · exact w939130 (u := card D * c₁) hδ.le (by norm_num) ns'.v479103
      (le_trans (mul_nonneg (by positivity) w131407.v479103) w250974) w876650 (by positivity)
      (sd.w633090 (by omega)) w464261 (by omega) (by rw [hA]; exact w504903)

lemma w359609 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → w679305 𝓕 p j) (D : Type) [Fintype D]
    (hD : 0 < card D) :
    ∃ σ, 0 < card (w557457 D (Fin σ)) ∧ 40960 * card (w557457 D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, w359270 hyp D (w557457 D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, h1, h2, h3⟩ := w759759 hD
  have hL : card (w084172 D (Fin σ)) = 2 ^ a := by rw [w553454, Fintype.card_fin, h1]
  have w376869 : card (w084172 D (Fin σ)) ≤ 8 * (card D * card D) := hL ▸ h2
  have h2' : card (w084172 D (Fin σ)) ≤ 2 * card (Fin σ) := by rw [hL, Fintype.card_fin]; exact h3
  have hL2 : 2 ≤ card (w084172 D (Fin σ)) := by
    have := Nat.mul_pos hD hD
    rw [w553454]; omega
  have hP : 0 < card (D × w084172 D (Fin σ) × w084172 D (Fin σ)) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_pos hD (Nat.mul_pos (by omega) (by omega))
  obtain ⟨h4, h5⟩ := w971786 (D := D) (w886607 := Fin σ)
  exact ⟨σ, by omega, w477441 w376869, fun c => w575554 hh hL hL2 (w551298 w376869 h2') c⟩

end
end w357961.v810778.v900361
