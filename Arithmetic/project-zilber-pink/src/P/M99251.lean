module

public import P.M53389
public import P.M21077
public import P.M50305
public import P.M03085
public import P.M45416
public import P.M08896
public import P.M51302
public import P.M63565
public import P.M16394
public import P.M63367
public import P.M84161
public import P.M01722
public import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

theorem w343397 (hH : w416668) : ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : w178017) (sc : w816080) (g : w566519), w111917 c' sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, w849085 sc.n (a α)) → (∀ α, g.w616240 (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (w056814 : ℝ), g.β ≤ w056814 → w056814 ≤ g.β * sc.T ^ 2 →
    ∀ (N : ℕ) [NeZero N] (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
      (X : w131897 → ZMod N) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772), w369767 (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (w340002 : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (w340002 β)] (U : ∀ β, w131897 → ZMod (w340002 β)),
      (∀ β, w369767 (U β)) → (∀ a, w704569 (U (.inl a)) T₀) → (∀ b, w704569 (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ w340002 β ∧ (w340002 β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun ω β => E β ω) ∧
        ∀ β, v780494 (fun ω => E β ω ≠ w398963 _ (w136914 (U β)) ω) ≤ sc.τ / 4) →
      (w340002 (.inr j) : ℝ) * sc.T ^ c' ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, 0 ≤ v → v ≤ k + 2 →
    ∃ z : w.A.M.F, w.A.w152852 z ∧ w327685 z (⌈2 * w056814 * sc.T ^ 4⌉₊ + 4) ∧ w.d.D z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.w953472 (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ sc.n),
          w098394 (sc.τ / 4) E (fun α => α.elim (w136914 X) fun β => w136914 (U β)) →
          dist (w.A.w420401 P z) (w.v896483 P sc.n (fun α m μ => w056814.toNNReal * a α m μ)
            (w026286 E none (some (.inr j)) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, w702812⟩ := hH 200
  refine ⟨3 * cH + 1000, by omega, ?_⟩
  intro w sc g w106278 σ₀ σ₁ _ _ _ _ j hcard a hst w730263 hle w056814 w285211 w670115 N _ w743383 w700772 _ _ _ _ X T₀ T₁ w029736
    w340002 _ U hU w416294 w721042 hQb w169809 w314142 w425738 k hk v w961853 w182117
  have w269322 : w386538 cH sc g sc.T := (w111917.mono (by omega) w106278).2
  obtain ⟨⟨he, -⟩, -, -, w874779, hlo, hΛ, -, -, -⟩ := w106278
  have hT := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have w369552 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ w857782 (by omega)) w874779
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) w369552
  have w813904 : 100 ≤ g.β * sc.T := by nlinarith
  have w320978 : 1 ≤ g.β * sc.T := by linarith
  have w847779 : 0 ≤ w056814 := by linarith
  have w811108 : ((w056814.toNNReal : ℝ)) = w056814 := Real.coe_toNNReal _ w847779
  have w417284 : 1 ≤ (g.β * sc.T) ^ (3 * cH + 1000) := one_le_pow₀ w320978
  have w524411 : 1000 ≤ 3 * cH + 1000 := by omega
  have hN1 : 1 ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
  have w624816 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast hN1
  have hinv : (sc.T ^ 1000)⁻¹ ≤ (sc.T ^ (4 * 200 + 4))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num))
  have w121754 : sc.τ ≤ (sc.T ^ 1000)⁻¹ := w890039 hT w524411 sc.w126749 he sc.w840497
  have w682388 : sc.τ / 4 ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
    have := sc.w282656
    linarith
  have w768970 : ∀ P ∈ sc.ω.S, (P : ℝ) ≤ sc.Y := fun P hP => (sc.w694196 P hP).2
  have w134757 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := (sc.w694196 P hP).1
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ (3 * cH + 1000) := by
      calc g.β * sc.T = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ w320978 (by omega)
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith
    exact_mod_cast this
  have w684205 : ∀ x : ℝ, sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1000) ≤ x → 0 ≤ x →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ x := by
    intro x hx hx0
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w320978 (by omega : cH ≤ 3 * cH + 1000)) h.le
      linarith
  let V : w131897 → ℤ := fun ω => v * w136914 (U (.inr j)) ω
  let X' : w131897 → ZMod N := v156606 X V
  let q : Option (σ₀ ⊕ σ₁) → ℕ := fun α => α.elim N w340002
  have hq : ∀ α, NeZero (q α) := fun α => by
    cases α with
    | none => exact (inferInstance : NeZero N)
    | some β => exact (inferInstance : NeZero (w340002 β))
  let Z : ∀ α, w131897 → ZMod (q α) := fun α =>
    Option.rec (motive := fun α => w131897 → ZMod (q α)) X' (fun β => U β) α
  obtain ⟨w815779, w414016, w386619⟩ := (w250976 (E := X) (E' := v908891 T₀ T₁)).mp w029736
  have w205671 : w704569 V (v908891 T₀ T₁) := fun ω ω' h => by
    have := w721042 j ω ω' (congrArg Prod.snd h)
    simp only [V, w136914, this]
  have w090455 : Indep X V := Indep.mono w386619 (fun _ _ h => h) w205671
  have hX' : w369767 X' ∧ Indep X' (v908891 T₀ T₁) := by
    have w253622 : w704569 (v908891 (v908891 T₀ T₁) (U (.inr j))) (v908891 T₀ T₁) :=
      fun ω ω' h => Prod.ext h (w721042 j ω ω' (congrArg Prod.snd h))
    have h1 : Indep X (v908891 (v908891 T₀ T₁) (U (.inr j))) := Indep.mono w386619 (fun _ _ h => h) w253622
    have h2 := Indep.w381272 w815779 h1 (fun z => Equiv.addRight (((v * ((z.2).val : ℤ) : ℤ)) : ZMod N))
    exact ⟨h2.1, Indep.mono h2.2 (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)⟩
  have w336062 : ∀ α, w369767 (Z α) := fun α => by
    cases α with
    | none => exact hX'.1
    | some β => exact hU β
  have w875727 : (w340002 (.inr j) : ℝ) ≤ N := by
    have : (w340002 (.inr j) : ℝ) ≤ w340002 (.inr j) * sc.T ^ (3 * cH + 1000) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ w857782)
    linarith
  have w821693 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (q α : ℝ) := fun α => by
    cases α with
    | none => exact w684205 _ (((hQb _).1).trans w875727) (by positivity)
    | some β => exact w684205 _ (hQb β).1 (by positivity)
  have w790069 : ∀ α, (q α : ℝ) ≤ Real.exp sc.T := fun α => by
    cases α with
    | none => exact w425738
    | some β => exact (hQb β).2
  have J : ∀ α, w.w223076 sc.ω (q α) sc.n (a α) (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ 200)⁻¹
      (sc.T ^ (4 * 200 + 4))⁻¹ (sc.T ^ 200)⁻¹ := fun α =>
    Classical.choice (w702812 w sc g w269322 (a α) (q α) (hst α) (w730263 α) (hle α) (w821693 α) (w790069 α))
  have w814361 := g.w751549
  obtain ⟨-, ⟨y, hyR, -, w722440⟩, -⟩ := w.w501088 (δ := (sc.T ^ 200)⁻¹) J hst Z w336062 (fun _ => 1)
    (fun _ => le_rfl) (N := Fintype.card (Option (σ₀ ⊕ σ₁))) le_rfl hN1 (one_le_pow₀ w857782) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ w857782)) (by positivity) (by positivity)
    (w575579 hT w195375 w624816 hcard (one_le_pow₀ w857782) (w179706 hT w195375 hΛ))
  simp only [one_mul] at w722440
  have w177318 := w178017.w062698.smul w hst w722440 w056814.toNNReal
  have hy1 := IsRat.smul w.w727006 hyR w056814.toNNReal
  have hb : ∀ α, w849085 sc.n (fun m μ => w056814.toNNReal * a α m μ) := fun α => w849085.smul (hst α) w056814.toNNReal
  have w934321 : ∀ β, w704569 (w136914 (U β)) (v908891 T₀ T₁) := fun β ω ω' h => by
    cases β with
    | inl b =>
      have := w416294 b ω ω' (congrArg Prod.fst h)
      simp only [w136914, this]
    | inr b =>
      have := w721042 b ω ω' (congrArg Prod.snd h)
      simp only [w136914, this]
  have w076789 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun o α => E α o) ∧
      ∀ α, v780494 (fun o => E α o ≠ w398963 _ (w136914 (Z α)) o) ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
    intro P hP
    obtain ⟨E, w904687, w748464⟩ := w169809 P hP
    have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    have w773064 : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 (w768970 P hP) _
    have w597482 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) w773064
    have hm : (P : ℕ) ^ sc.n ≤ N := by
      have h1 : sc.Y ^ sc.n ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1000) := le_mul_of_one_le_right w597482 w417284
      have : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ N := by linarith [(hQb (.inr j)).1]
      exact_mod_cast this
    obtain ⟨E', w783851, w402145, w956926⟩ := w191990 (Z := v908891 T₀ T₁) w414016.1 hm hX'.1 hX'.2
      (V := fun β => w136914 (U β)) w934321 w904687
    refine ⟨E', w783851, fun α => ?_⟩
    cases α with
    | none =>
      exact w956926.trans ((w592524 hT w524411 (by positivity) w773064 w417284 (hQb (.inr j)).1 w314142).trans hinv)
    | some β => exact (w402145 β).trans ((w748464 β).trans w682388)
  have w254702 : ∀ P ∈ sc.ω.S, ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun o α => E α o) →
      w225675 (w.v896483 P sc.n (fun α m μ => w056814.toNNReal * a α m μ) E) ≤ w056814 * sc.T := by
    intro P hP E hE
    refine (w.w555798 P (w134757 P hP) hb (ϱ := w056814.toNNReal) (fun α μ _ => ?_) hE).trans ?_
    · exact mul_le_of_le_one_right (by positivity) (hle α 0 μ)
    · rw [w811108]
      apply mul_le_mul_of_nonneg_left _ w847779
      have hP1 : (1 : ℝ) ≤ (P : ℕ) := by
        have := w134757 P hP
        exact_mod_cast (by omega : 1 ≤ (P : ℕ))
      have w011886 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (w768970 P hP)
      have w308160 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hnl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T :=
        le_trans (mul_le_mul_of_nonneg_left w011886 (Nat.cast_nonneg _)) sc.w746105
      have key := mul_le_mul hcard hnl (mul_nonneg (Nat.cast_nonneg _) w308160) w404670.le
      calc Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁)) * sc.n * Real.log ((P : ℕ) : ℝ))
          ≤ Real.sqrt (sc.T * sc.T) := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact key)
        _ = sc.T := Real.sqrt_mul_self w404670.le
  obtain ⟨w800729, w430599⟩ := w883553 hT hcard
  obtain ⟨he1, hfin⟩ := w107393 hT (Nat.cast_nonneg _) hcard w369552 w670115
  obtain ⟨z, w802131, w656131, w201816, -, hzy⟩ := w.w619696 (ζ := sc.T) hb hy1 w177318 (lt_of_le_of_lt w800729 w430599) w076789
    w254702 (le_trans w195375 w285211) hT w404670.le le_rfl (by positivity) (by rw [w811108]; exact mul_le_of_le_one_right w847779 he1)
  refine ⟨z, w802131, w656131, ?_, ?_⟩
  · refine w201816.trans (hy1.ht.trans ?_)
    rw [w811108]
    refine le_trans (mul_le_mul_of_nonneg_left (w784230 hT w195375 w624816 hcard (one_le_pow₀ w857782)) w847779) ?_
    exact w119958 hT w195375 w847779 w670115
  ·
    have w245832 : ∀ o, |((V o : ℤ) : ℝ)| ≤ ((k : ℝ) + 2) * w340002 (.inr j) := fun o => by
      have h1 : ((U (.inr j) o).val : ℝ) ≤ w340002 (.inr j) := by exact_mod_cast (ZMod.val_lt _).le
      have hv' : (v : ℝ) ≤ k + 2 := by exact_mod_cast w182117
      have w934044 : (0 : ℝ) ≤ v := by exact_mod_cast w961853
      have h0 : (0 : ℝ) ≤ v * ((U (.inr j) o).val : ℝ) := mul_nonneg w934044 (Nat.cast_nonneg _)
      simp only [V, w136914]
      push_cast
      rw [abs_of_nonneg h0]
      exact mul_le_mul hv' h1 (Nat.cast_nonneg _) (by positivity)
    have hw := w401992 w815779 w090455 w245832
    have hw' := w108859 hT w524411 hk (by exact_mod_cast (NeZero.pos (w340002 (.inr j)))) w314142
    have hsum := w017640 hT sc.w282656.le w121754 (le_trans hw hw')
    refine v052466.w953472.mono _ w177318 w800729 (fun P _ hQ E hE => ?_)
    let E'' := w026286 E none (some (.inr j)) (v : ZMod ((P : ℕ) ^ sc.n))
    have w281963 : w369767 (fun o α => E'' α o) := by
      have h := w357961.w075803.w550942.w440379 hE.1 (α := none) (γ := some (.inr j)) (by simp) isUnit_one
        (v : ZMod ((P : ℕ) ^ sc.n))
      have e : E'' = Function.update E none
          (fun o => 1 * E none o + (v : ZMod ((P : ℕ) ^ sc.n)) * E (some (.inr j)) o) := by
        simp only [E'', w026286, one_mul]
      rw [e]
      exact h
    have w507777 : ∀ α, v780494 (fun o => E'' α o ≠ w398963 _ (w136914 (Z α)) o) ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
      intro α
      cases α with
      | none =>
        have s2 := w357961.w080701.v724198.w268309
          (A := fun o => E (some (.inr j)) o ≠ w398963 _ (w136914 (U (.inr j))) o ∨ w136914 X' o ≠ w136914 X o + V o)
          (B := fun o => E (some (.inr j)) o ≠ w398963 _ (w136914 (U (.inr j))) o)
          (C := fun o => w136914 X' o ≠ w136914 X o + V o) (fun o h1 h2 h3 => h3.elim h1 h2)
        have s1 := w357961.w080701.v724198.w268309
          (A := fun o => E'' none o ≠ w398963 _ (w136914 X') o)
          (B := fun o => E none o ≠ w398963 _ (w136914 X) o)
          (C := fun o => E (some (.inr j)) o ≠ w398963 _ (w136914 (U (.inr j))) o ∨ w136914 X' o ≠ w136914 X o + V o)
          (fun o hB hC hA => by
            push Not at hB hC
            apply hA
            simp only [E'', w026286, Function.update_self, w398963] at hB hC ⊢
            rw [hB, hC.1, hC.2]
            simp only [V]
            push_cast
            ring)
        have w747348 : v780494 (fun o => E none o ≠ w398963 _ (w136914 X) o) ≤ sc.τ / 4 := hE.2 none
        have w583709 : v780494 (fun o => E (some (.inr j)) o ≠ w398963 _ (w136914 (U (.inr j))) o) ≤ sc.τ / 4 := hE.2 (some (.inr j))
        show v780494 (fun o => E'' none o ≠ w398963 _ (w136914 X') o) ≤ _
        exact le_trans s1 (le_trans (add_le_add w747348 (le_trans s2 (add_le_add w583709 le_rfl))) hsum)
      | some β =>
        have e : E'' (some β) = E (some β) := by
          simp only [E'', w026286]
          exact Function.update_of_ne (Option.some_ne_none β) _ _
        show v780494 (fun o => E'' (some β) o ≠ w398963 _ (w136914 (U β)) o) ≤ _
        rw [e]
        exact (hE.2 (some β)).trans w682388
    have hd := hQ E'' w281963 w507777
    have hz' := hzy
    rw [w811108] at hd hz'
    calc dist (w.A.w420401 P z) (w.v896483 P sc.n (fun α m μ => w056814.toNNReal * a α m μ) E'')
        ≤ dist (w.A.w420401 P z) (w.A.w420401 P (w056814.toNNReal • y)) +
          dist (w.A.w420401 P (w056814.toNNReal • y)) (w.v896483 P sc.n (fun α m μ => w056814.toNNReal * a α m μ) E'') :=
          dist_triangle _ _ _
      _ ≤ dist z (w056814.toNNReal • y) + w056814 * (41 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (sc.T ^ 200)⁻¹ +
          (sc.T ^ 200)⁻¹) := add_le_add (w586893 P z _) hd
      _ ≤ g.β * (sc.T ^ 190)⁻¹ := by linarith

end w883580
