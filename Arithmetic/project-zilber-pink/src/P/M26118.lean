module
public import P.M74610
public import P.M09036
public import P.M88789
public import P.M06866
public import P.M41656
public import P.M97998
public import P.M68529
public import P.M97003
public import P.M68230
public import P.M23547
public import P.M14305
public import P.M45416
public import P.M08896
public import P.M51302

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

open Classical in
theorem w496310 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (hH : w416668 L) :
    ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : w178017 L) (sc : w816080) (g : w566519), w.w451918 c' sc g → w.w231743 sc.ω →
      w.w809109 ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
      (N : ℕ) [NeZero N] (w340002 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (w340002 γ)] (w696289 : w646399 w sc g c' σ₀ σ₁ w743383 w700772 N w340002),
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, |v| ≤ (k : ℤ) + 2 →
    ∃ z : w.W.M.F, w.w152852 z ∧ w327685 z (⌈2 * w696289.w056814 * sc.T ^ 4⌉₊ + 4) ∧ w.v319926 z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.w953472 (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
          w.w356504 P sc.n (sc.τ / 4) E w696289.V →
          dist (w.v040221 P z) (w.v886128.v896483 P sc.n w696289.b
            (w026286 E (none, w696289.τ) (some (.inr w696289.j), w696289.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤
            g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, w702812⟩ := hH 200
  refine ⟨3 * cH + 1001, by omega, ?_⟩
  intro w sc g w535490 hIn w798550 σ₀ σ₁ _ _ _ _ w743383 w700772 _ _ _ _ N _ w340002 _ w696289 k hk v w573381
  have w269322 : w.w819806 cH sc g sc.T := (w178017.w451918.mono w (by omega) w535490).2
  obtain ⟨⟨he, -⟩, -, -, w874779, hlo, hΛ, -, -, -⟩ := w535490.1
  have hT := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have w369552 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ w857782 (by omega)) w874779
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) w369552
  have w813904 : 100 ≤ g.β * sc.T := by nlinarith
  have w320978 : 1 ≤ g.β * sc.T := by linarith
  have w285211 := w696289.w163821
  have w670115 := w696289.w288613
  have w847779 : 0 ≤ w696289.w056814 := by linarith
  have w811108 : ((w696289.w056814.toNNReal : ℝ)) = w696289.w056814 := Real.coe_toNNReal _ w847779
  have w417284 : 1 ≤ (g.β * sc.T) ^ (3 * cH + 1001) := one_le_pow₀ w320978
  have w524411 : 1000 ≤ 3 * cH + 1000 := by omega
  have hD1 : 1 ≤ Fintype.card w.D := w.v304463
  have w423569 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hD1
  have w900837 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.v462080, ← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L
  have w815254 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, w900837]; push_cast; linarith [w696289.card]
  have w398799 : 1 ≤ Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) := Fintype.card_pos
  have w524537 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) := by exact_mod_cast w398799
  have w432260 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) w696289.card
  have w628739 : 0 ≤ w.w809109 := le_trans (by positivity) w.w284840
  have hinv : (sc.T ^ 1000)⁻¹ ≤ (sc.T ^ (4 * 200 + 4))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num))
  have w121754 : sc.τ ≤ (sc.T ^ 1000)⁻¹ := w890039 hT (by omega : 1000 ≤ 3 * cH + 1001) sc.w126749 he sc.w840497
  have w134757 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := (sc.w694196 P hP).1
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ (3 * cH + 1001) := by
      calc g.β * sc.T = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ w320978 (by omega)
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith
    exact_mod_cast this
  have w336062 : ∀ α, w369767 (w998853.w719592 w696289 v α) := fun α => by
    cases α with
    | none => exact w998853.w287994 w696289 v
    | some γ => exact w696289.w154405 γ
  have w701380 : ∀ x : ℕ, 0 < x → (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T → (x : ℝ) ≤ Real.exp sc.T := by
    intro x hx h
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have w308160 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
    have : Real.log x ≤ sc.T := le_trans (le_mul_of_one_le_left w308160 w423569) h
    exact (Real.log_le_iff_le_exp hx').1 this
  have w684205 : ∀ x : ℝ, sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1001) ≤ x → 0 ≤ x →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ x := by
    intro x hx hx0
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w320978 (by omega : cH ≤ 3 * cH + 1001)) h.le
      linarith
  have w875727 : (w340002 (.inr w696289.j) : ℝ) ≤ N := by
    have : (w340002 (.inr w696289.j) : ℝ) ≤ w340002 (.inr w696289.j) * sc.T ^ (3 * cH + 1001) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ w857782)
    linarith [w696289.w868008.1]
  have w821693 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (w998853.w827376 N w340002 α : ℝ) := fun α => by
    cases α with
    | none => exact w684205 _ (((w696289.w725041 _).1).trans w875727) (by positivity)
    | some γ => exact w684205 _ (w696289.w725041 γ).1 (by positivity)
  have w790069 : ∀ α, (w998853.w827376 N w340002 α : ℝ) ≤ Real.exp sc.T := fun α => by
    cases α with
    | none => exact w701380 N (NeZero.pos N) w696289.w868008.2
    | some γ => exact w701380 _ (NeZero.pos _) (w696289.w725041 γ).2
  have J : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), w.w223076 sc.ω i.2 (w998853.w827376 N w340002 i.1) sc.n (w696289.a i)
      (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ 200)⁻¹ (sc.T ^ (4 * 200 + 4))⁻¹ (sc.T ^ 200)⁻¹ := fun i =>
    Classical.choice (w702812 w i.2 sc g w269322 (w696289.a i) (w998853.w827376 N w340002 i.1) (w696289.w321324 i) (w696289.w877958 i)
      (w696289.le_one i) (w821693 i.1) (w790069 i.1))
  have w814361 := g.w751549
  have w827815 : (g.β * sc.T) ^ (3 * cH + 1000) ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ w320978 (by omega)) hΛ
  obtain ⟨-, ⟨y, hyR, -, w722440⟩, -⟩ := w.w501088 (δ := (sc.T ^ 200)⁻¹) J w696289.w321324
    (w998853.w719592 w696289 v) w336062 (fun _ => 1) (fun _ => le_rfl)
    (N := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) le_rfl w398799 (one_le_pow₀ w857782) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ w857782)) (by positivity) (by positivity) hIn
    (w998853.w673232 hT w195375 w524537 w815254 (Nat.cast_nonneg _) w432260 w628739 w798550 w827815)
  simp only [one_mul] at w722440
  have w177318 := w178017.w062698.smul w w696289.w321324 w722440 w696289.w056814.toNNReal
  have hy1 := IsRat.w687812 hyR w696289.w056814.toNNReal
  have hb : ∀ i, w849085 sc.n (w696289.b i) := fun i => w849085.smul (w696289.w321324 i) w696289.w056814.toNNReal
  have w069565 : (Fintype.card w.D : ℝ) * ((((k + 2) * w340002 (.inr w696289.j) : ℕ)) : ℝ) / N ≤ 3 * (sc.T ^ 939)⁻¹ := by
    have w307765 : (0 : ℝ) < w340002 (.inr w696289.j) := by exact_mod_cast NeZero.pos _
    have hD0 : (0 : ℝ) < Fintype.card w.D := by linarith
    have w595136 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have w314142 : (w340002 (.inr w696289.j) : ℝ) * sc.T ^ (3 * cH + 1000) ≤ N / Fintype.card w.D := by
      rw [le_div_iff₀ hD0]
      have h1 := w696289.w868008.1
      have e1 : sc.T ^ (3 * cH + 1001) = sc.T ^ (3 * cH + 1000) * sc.T := pow_succ _ _
      rw [e1] at h1
      have hp : 0 ≤ (w340002 (.inr w696289.j) : ℝ) * sc.T ^ (3 * cH + 1000) := by positivity
      calc (w340002 (.inr w696289.j) : ℝ) * sc.T ^ (3 * cH + 1000) * Fintype.card w.D
          ≤ (w340002 (.inr w696289.j) : ℝ) * sc.T ^ (3 * cH + 1000) * sc.T := mul_le_mul_of_nonneg_left w432260 hp
        _ = (w340002 (.inr w696289.j) : ℝ) * (sc.T ^ (3 * cH + 1000) * sc.T) := by ring
        _ ≤ N := h1
    have h2 := w108859 hT w524411 hk w307765 w314142
    have e : (Fintype.card w.D : ℝ) * ((((k + 2) * w340002 (.inr w696289.j) : ℕ)) : ℝ) / N
        = ((k : ℝ) + 2) * w340002 (.inr w696289.j) / (N / Fintype.card w.D) := by
      push_cast
      field_simp
    rw [e]
    exact h2
  have hsum : 2 * (sc.τ / 4) + Fintype.card w.D * ((((k + 2) * w340002 (.inr w696289.j) : ℕ)) : ℝ) / N ≤
      (sc.T ^ (4 * 200 + 4))⁻¹ := by
    have := w017640 hT sc.w282656.le w121754 w069565
    linarith
  have hmono : ∀ (P : Nat.Primes) {ε ε' : ℝ}
      (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n)) (V : Option (σ₀ ⊕ σ₁) → w131897 → 𝓞 L),
      w.w356504 P sc.n ε E V → ε ≤ ε' → w.w356504 P sc.n ε' E V :=
    fun P _ _ E V h hle => ⟨h.1, fun α τ' => (h.2 α τ').trans hle⟩
  have w873329 := w998853.w852783 w696289 v w573381
  have w076789 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w.w356504 P sc.n (sc.T ^ (4 * 200 + 4))⁻¹ E (fun α => w.w623945 1 (w998853.w719592 w696289 v α)) := by
    intro P hP
    obtain ⟨E, hE⟩ := w178017.w056529 (by omega) w535490 hIn w696289 P hP
    exact ⟨_, hmono P _ _ (w998853.w999119 w696289 P sc.n v E hE w873329) hsum⟩
  have w254702 : ∀ P ∈ sc.ω.S, ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w369767 (fun o i => E i o) → w225675 (w.v886128.v896483 P sc.n w696289.b E) ≤ w696289.w056814 * sc.T := by
    intro P hP E hE
    refine (w.v886128.w555798 P (w134757 P hP) hb (ϱ := w696289.w056814.toNNReal) (fun i μ _ => ?_) hE).trans ?_
    · show w696289.w056814.toNNReal * w696289.a i 0 μ ≤ w696289.w056814.toNNReal
      exact mul_le_of_le_one_right (by positivity) (w696289.le_one i 0 μ)
    · rw [w811108]
      apply mul_le_mul_of_nonneg_left _ w847779
      have hP1 : (1 : ℝ) ≤ (P : ℕ) := by
        have := w134757 P hP
        exact_mod_cast (by omega : 1 ≤ (P : ℕ))
      have w768970 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
      have w011886 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) w768970
      have w308160 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hnl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T :=
        le_trans (mul_le_mul_of_nonneg_left w011886 (Nat.cast_nonneg _)) sc.w746105
      have key := mul_le_mul w815254 hnl (mul_nonneg (Nat.cast_nonneg _) w308160) w404670.le
      calc Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * sc.n * Real.log ((P : ℕ) : ℝ))
          ≤ Real.sqrt (sc.T * sc.T) := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact key)
        _ = sc.T := Real.sqrt_mul_self w404670.le
  obtain ⟨w800729, w430599⟩ := w883553 hT w815254
  obtain ⟨he1, hfin⟩ := w107393 hT (Nat.cast_nonneg _) w815254 w369552 w670115
  obtain ⟨z, w802131, w656131, w201816, -, hzy⟩ := w.w619696 (ζ := sc.T) hb hy1 w177318 hIn
    (lt_of_le_of_lt w800729 w430599) w076789 (fun P hP E hE => w254702 P hP E (by convert hE)) (le_trans w195375 w285211) hT w404670.le le_rfl (by positivity)
    (by rw [w811108]; exact mul_le_of_le_one_right w847779 he1)
  refine ⟨z, w802131, w656131, ?_, ?_⟩
  · refine w201816.trans (hy1.ht.trans ?_)
    rw [w811108]
    refine le_trans (w998853.w588378 hT w195375 w524537 w815254 w628739 w798550 w847779 w670115) ?_
    exact pow_le_pow_right₀ w320978 (by omega)
  ·
    refine v052466.w953472.mono _ w177318 w800729 (fun P hP hQ E hE => ?_)
    have w745764 := hmono P _ _ (w998853.w999119 w696289 P sc.n v E hE w873329) hsum
    have hd := hQ _ w745764
    change dist _ (w.v886128.v896483 P sc.n w696289.b _) ≤ _ at hd
    rw [w998853.w696634 w696289 P (w134757 P hP) E (by convert hE.1), w811108] at hd
    have hz' := hzy
    rw [w811108] at hz'
    calc dist (w.v040221 P z) (w.v886128.v896483 P sc.n w696289.b
          (w026286 E (none, w696289.τ) (some (.inr w696289.j), w696289.τ) (v : ZMod ((P : ℕ) ^ sc.n))))
        ≤ dist (w.v040221 P z) (w.v040221 P (w696289.w056814.toNNReal • y)) + dist (w.v040221 P (w696289.w056814.toNNReal • y))
          (w.v886128.v896483 P sc.n w696289.b
            (w026286 E (none, w696289.τ) (some (.inr w696289.j), w696289.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) :=
          dist_triangle _ _ _
      _ ≤ dist z (w696289.w056814.toNNReal • y) +
          w696289.w056814 * (41 * (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * (sc.T ^ 200)⁻¹ +
            (sc.T ^ 200)⁻¹) := add_le_add (w.w608838 P z _) hd
      _ ≤ g.β * (sc.T ^ 190)⁻¹ := by linarith

end w883580.Field.v690086
