module
public import P.M41321
public import P.M83041
public import P.M27458
public import P.M42796
public import P.M17937

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w480313

variable {w : w178017 L} {c : ℕ} {sc : w816080} {g : w566519} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA w563421 : κ → ℕ} {S : κ → v088177 g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, w131897 → w778835 w.D (q α)} {V : ∀ α, w131897 → Θ α} {Ps : Finset (v921748 L)}
  {s : κ → v921748 L → ℝ}

theorem w992543 (h : w572497 w c sc g σ iA w563421 S q X V Ps s) :
    1 ≤ g.β ∧ (Fintype.card w.D : ℝ) ≤ w.w809109 ∧ 100 ≤ w.w809109 ∧ w.w809109 ^ 10 ≤ sc.T := by
  obtain ⟨⟨⟨_, _⟩, hW⟩, w144036⟩ := h.w654594
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  exact ⟨(one_le_pow₀ w857782).trans hW.2.2.1, w.w284840, w.w949725.hundred, w144036.2.2⟩

theorem w037822 (h : w572497 w c sc g σ iA w563421 S q X V Ps s) :
    (Fintype.card w.D : ℝ) ≤ sc.T ∧ (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ sc.T := by
  obtain ⟨_, w718289, w196554, w590891⟩ := w992543 h
  have w831488 : (1 : ℝ) ≤ w.w809109 := by linarith
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  refine ⟨w718289.trans ((le_self_pow₀ w831488 (by norm_num)).trans w590891), ?_⟩
  have w376869 : (100 : ℝ) ≤ w.w809109 ^ 8 := w196554.trans (le_self_pow₀ w831488 (by norm_num))
  have h2 : (Fintype.card w.D : ℝ) ^ 2 ≤ w.w809109 ^ 2 := pow_le_pow_left₀ w579870 w718289 2
  calc (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ w.w809109 ^ 2 * w.w809109 ^ 8 :=
        mul_le_mul h2 w376869 (by norm_num) (by positivity)
    _ = w.w809109 ^ 10 := by ring
    _ ≤ sc.T := w590891

theorem w721220 (h : w572497 w c sc g σ iA w563421 S q X V Ps s) :
    (Fintype.card (w820567 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  obtain ⟨_, w718289, w196554, w590891⟩ := w992543 h
  have hT : (10 : ℝ) ^ 20 ≤ sc.T := by
    have : (100 : ℝ) ^ 10 ≤ w.w809109 ^ 10 := pow_le_pow_left₀ (by norm_num) w196554 10
    nlinarith
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    rw [← w.v462080]
    have w262360 : (0 : ℝ) ≤ w.w809109 := by linarith
    have hc : w.w809109 = (w.w809109 ^ 10) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w262360]; norm_num
    calc (Fintype.card w.D : ℝ) ≤ w.w809109 := w718289
      _ = (w.w809109 ^ 10) ^ ((1 : ℝ) / 10) := hc
      _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) w590891 (by norm_num)
  exact h.w230057 hT hd (w723885.w162195 sc).2.2

end w480313

theorem w825940 :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, ∀ p (hp : p ∈ Ps), ∀ α : κ,
      (Fintype.card w.D : ℝ) * (w697616 (w147085 p) (w685664 g sc.T) sc.n : ℕ) ≤
          U.sc₂.τ * (w115894 (Ps := Ps) g sc.T sc.n q (w663863 ⟨p, hp⟩ sc.n α) : ℕ) / 4 ∧
        (Fintype.card w.D : ℝ) * ((U.ctx p hp).Γ : ℕ) ≤ U.sc₂.τ * (q α : ℕ) / 4 := by
  intro c₂ cF _
  refine ⟨20, fun c hc w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s h U p hp α => ?_⟩
  obtain ⟨w195375, -, -, -⟩ := w480313.w992543 h
  obtain ⟨w958299, -⟩ := w480313.w037822 h
  obtain ⟨-, -, ⟨-, hτ, -⟩, -⟩ := U.inner
  set n := sc.n with hn
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have w579870 : 0 ≤ d := Nat.cast_nonneg _
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w814361 : 0 < g.β := g.w751549
  set B : ℝ := g.β * sc.T with hB
  have w703352 : sc.T ≤ B := le_mul_of_one_le_left (by linarith) w195375
  have w850534 : g.β ≤ B := le_mul_of_one_le_right w814361.le (by linarith)
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have w600512 : d ≤ B := w958299.trans w703352
  have hP : ((w147085 p : ℕ) : ℝ) ≤ sc.T := h.w775467 p hp
  have hP2 : 2 ≤ w147085 p := (p.1.P).2.two_le
  have hx : 1 < w685664 g sc.T := by
    show 1 < (g.β * sc.T) ^ 3
    exact one_lt_pow₀ (by linarith) (by norm_num)
  obtain ⟨w860779, w713233, -⟩ := w933451 hP2 hx
  set G := w263051 (w147085 p) (w685664 g sc.T) with hG
  have w417284 : (1 : ℝ) ≤ G := hx.le.trans w860779
  have w736210 : (0 : ℝ) < G := by linarith
  have w297803 : (G : ℝ) ≤ B ^ 4 := by
    have h3 : ((w147085 p : ℕ) : ℝ) * w685664 g sc.T ≤ B * B ^ 3 :=
      mul_le_mul (hP.trans w703352) le_rfl (by unfold w685664; positivity) hB0.le
    have : (B : ℝ) * B ^ 3 = B ^ 4 := by ring
    linarith
  have hY : (1 : ℝ) ≤ sc.Y ^ n := one_le_pow₀ (by linarith [(w723885.w162195 sc).1])
  have hq : ∀ k : ℕ, k ≤ c * (n + 1) → B ^ k ≤ (q α : ℝ) := by
    intro k hk
    calc B ^ k ≤ B ^ (c * (n + 1)) := pow_le_pow_right₀ hB1 hk
      _ ≤ sc.Y ^ n * B ^ (c * (n + 1)) := le_mul_of_one_le_left (by positivity) hY
      _ ≤ (q α : ℝ) := h.side α
  have w621878 : 8 * n + 19 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul_right (n + 1) hc
    omega
  have w787461 : 4 * d * g.β ≤ 4 * B ^ 2 := by
    have := mul_le_mul w600512 w850534 w814361.le hB0.le
    nlinarith
  have w551961 : 0 ≤ U.sc₂.τ := (inv_nonneg.mpr w814361.le).trans hτ
  refine ⟨?_, ?_⟩
  · have w291740 : w115894 (Ps := Ps) g sc.T sc.n q (w663863 ⟨p, hp⟩ sc.n α) =
        w459440 (w147085 p) (w685664 g sc.T) sc.n (q α) sc.n := by
      have w143865 : sc.n ≠ 0 := by have := sc.w098468; omega
      have hm : (sc.n - 1) % (2 * sc.n + 1) + 1 = sc.n := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [w663863, w143865, w115894, hm]
    rw [w291740]
    have hb := (w041712 (w147085 p) (w685664 g sc.T) sc.n (q α) sc.n).2
    simp only [w202426, Nat.cast_pow] at hb
    rw [← hG, ← hn] at hb
    set w396723 : ℝ := (w459440 (w147085 p) (w685664 g sc.T) sc.n (q α) sc.n : ℝ) with w922513
    have h1 : (G : ℝ) ^ (2 * n + 4) ≤ B ^ (8 * n + 16) := by
      calc (G : ℝ) ^ (2 * n + 4) ≤ (B ^ 4) ^ (2 * n + 4) := pow_le_pow_left₀ w736210.le w297803 _
        _ = B ^ (8 * n + 16) := by rw [← pow_mul]; ring_nf
    have h2 : (G : ℝ) ^ (2 * n + 3) ≤ B ^ (8 * n + 18) := by
      calc (G : ℝ) ^ (2 * n + 3) ≤ (G : ℝ) ^ (2 * n + 4) := pow_le_pow_right₀ w417284 (by omega)
        _ ≤ B ^ (8 * n + 16) := h1
        _ ≤ B ^ (8 * n + 18) := pow_le_pow_right₀ hB1 (by omega)
    have w036682 : 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) + (G : ℝ) ^ (2 * n + 3) ≤ (q α : ℝ) := by
      have e1 : 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) ≤ 4 * B ^ 2 * B ^ (8 * n + 16) :=
        mul_le_mul w787461 h1 (by positivity) (by positivity)
      have e2 : (4 : ℝ) * B ^ 2 * B ^ (8 * n + 16) + B ^ (8 * n + 18) ≤ B ^ (8 * n + 19) := by
        have : B ^ (8 * n + 19) = B * B ^ (8 * n + 18) := by ring
        have : (4 : ℝ) * B ^ 2 * B ^ (8 * n + 16) = 4 * B ^ (8 * n + 18) := by ring
        have : (0 : ℝ) ≤ B ^ (8 * n + 18) := by positivity
        nlinarith
      linarith [hq (8 * n + 19) w621878]
    have hsplit : (G : ℝ) ^ (n + 3) * (G : ℝ) ^ n = (G : ℝ) ^ (2 * n + 3) := by ring
    have w031236 : 4 * d * g.β * (G : ℝ) ^ (n + 4) ≤ w396723 := by
      have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n ≤ w396723 * (G : ℝ) ^ n := by
        have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n = 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) := by ring
        linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hom : ((w697616 (w147085 p) (w685664 g sc.T) sc.n : ℕ) : ℝ) = (G : ℝ) ^ (n + 4) := by
      simp only [w697616, w202426, Nat.cast_mul, Nat.cast_pow]; rw [← hG, ← hn]; ring
    rw [hom]
    calc d * (G : ℝ) ^ (n + 4) = g.β⁻¹ * (d * g.β * (G : ℝ) ^ (n + 4)) := by field_simp
      _ ≤ U.sc₂.τ * (w396723 / 4) := mul_le_mul hτ (by linarith) (by positivity) w551961
      _ = U.sc₂.τ * w396723 / 4 := by ring
  · rw [U.w565914 p hp, ← hG]
    have w036682 : 4 * d * g.β * (G : ℝ) ≤ (q α : ℝ) := by
      have e1 : 4 * d * g.β * (G : ℝ) ≤ 4 * B ^ 2 * B ^ 4 := mul_le_mul w787461 w297803 w736210.le (by positivity)
      have e2 : (4 : ℝ) * B ^ 2 * B ^ 4 ≤ B ^ 7 := by
        have : B ^ 7 = B * B ^ 6 := by ring
        have : (4 : ℝ) * B ^ 2 * B ^ 4 = 4 * B ^ 6 := by ring
        have : (0 : ℝ) ≤ B ^ 6 := by positivity
        nlinarith
      linarith [hq 7 (by omega)]
    calc d * (G : ℝ) = g.β⁻¹ * (d * g.β * (G : ℝ)) := by field_simp
      _ ≤ U.sc₂.τ * ((q α : ℝ) / 4) := mul_le_mul hτ (by linarith) (by positivity) w551961
      _ = U.sc₂.τ * (q α : ℝ) / 4 := by ring

theorem w576887 :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps,
      (Fintype.card (w820567 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 := by
  intro c₂ cF _
  refine ⟨0, fun c _ w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s h U => ?_⟩
  have h4 : (0 : ℝ) ≤ sc.T ^ 4 := by have := sc.w487912; positivity
  linarith [w480313.w721220 h]

open Classical in
theorem w016114 :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, letI := U.lv.w536504;
      w225675 (U.lv.Λ.v749107 U.lv.w117843) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF _
  refine ⟨0, fun c _ w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s h U => ?_⟩
  letI := U.lv.w536504
  obtain ⟨-, w633613⟩ := w480313.w037822 h
  obtain ⟨⟨-, hn₂, -, w049951, -⟩, -⟩ := U.inner
  have hX : w369767 (fun t γ => U.lv.w117843 γ t) :=
    w063112.w812984 (E := fun t γ => U.lv.w117843 γ t) (E' := fun t α => V α t) U.lv.w802675
  have hγ : ∀ γ, w369767 (U.lv.w117843 γ) := (w834876.mp hX).1
  rw [(w057328.w889322.w558970 U.lv.Λ U.lv.w117843 hX).2.2.2]
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  obtain ⟨-, w108215, -⟩ := w723885.w162195 sc
  have w993088 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := by positivity
  have hM : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ sc.T ^ 2 := by
    have e1 : (Fintype.card w.D : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) ≤ (sc.T / 100) * sc.T :=
      mul_le_mul (by linarith) sc.w746105 w993088 (by linarith)
    nlinarith
  calc ∑ γ, w225675 (U.lv.Λ.part γ (U.lv.w117843 γ)) ^ 2 ≤ ∑ w472892 : w820567 κ Ps sc.n, sc.T ^ 2 := by
        refine Finset.sum_le_sum fun γ _ => ?_
        have := U.lv.Λ.w803044 γ (U.lv.w117843 γ) (hγ γ)
        rw [hn₂, w049951] at this
        linarith
    _ = (Fintype.card (w820567 κ Ps sc.n) : ℝ) * sc.T ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 4 / 2 * sc.T ^ 2 := by
        have := w480313.w721220 h
        have : (0 : ℝ) ≤ sc.T ^ 2 := by positivity
        nlinarith
    _ ≤ sc.T ^ 6 := by
        have : (0 : ℝ) ≤ sc.T ^ 6 := by positivity
        nlinarith

end w883580.Field.v690086.w993584
