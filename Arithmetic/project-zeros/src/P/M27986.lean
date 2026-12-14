module

public import P.M41934
public import P.M45706
public import P.M48199
public import P.M03621
public import P.M06101
public import P.M62551
public import P.M89781

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w903466 w357961.w080701

theorem w558934 (hS : w555471) : ∃ cS : ℕ, ∀ (w : w178017) (sc : w816080) (g : w566519) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → v088177 g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.w514595 sc (q α) (S α).w321324) (P : Nat.Primes) (s : σ → ℝ)
    (ST : w621322 w sc g S hi q J P s cS),
    (∀ α, (S α).w098372 (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → (P : ℝ) ≤ sc.T → (Fintype.card σ : ℝ) ≤ sc.T →
    (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (U : ∀ α, w131897 → ZMod (ST.w166199 α)) (w249891 : ∀ α, w131897 → ZMod (ST.D α * ST.h ^ 2)),
      w369767 (fun ω α => (U α ω, w249891 α ω)) →
      dist ((w.A.pl P).v885041 (w.w664843 ST.w173335 (fun α => (s α).toNNReal) U ⊞₂
          w.w664843 ST.w121925 (fun α => (s α).toNNReal) w249891))
        ((w.A.pl P).v885041 (w.w664843 ST.w173335 (fun α => (s α).toNNReal)
            (fun α ω => U α ω - ((P * (w249891 α ω).val : ℕ) : ZMod (ST.w166199 α))) ⊞₂
          w.w664843 ST.w121925 (fun α => (s α).toNNReal) w249891)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  obtain ⟨c, hc⟩ := w964974 hS
  refine ⟨c, ?_⟩
  intro w sc g σ _ _ S hi q _ J P s ST w473158 hf w790002 hcard hs U w249891 hU
  obtain ⟨w399353, hn', w888618, hY', hT'⟩ := ST.w800205
  have w080981 : w111917 c ST.sc' g := ST.w812146
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w414016 : sc.T ≤ sc.T ^ 3 := by
    have h3 : 0 ≤ sc.T * (sc.T - 1) * (sc.T + 1) :=
      mul_nonneg (mul_nonneg w404670.le (by linarith)) (by linarith)
    nlinarith [h3]
  have w783926 : (1 : ℝ) ≤ ST.sc'.T := by rw [hT']; linarith
  have hβ : 0 < g.β := by
    obtain ⟨-, -, w874779, -⟩ := w080981.2
    exact lt_of_lt_of_le (pow_pos (by linarith) _) w874779
  have w671926 : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have w169846 : (P : ℝ) ≤ ST.sc'.T := by rw [hT']; exact w790002.trans w414016
  have w657840 : (2 * Fintype.card σ + 1 : ℝ) ≤ ST.sc'.T := by
    rw [hT']
    have w561615 : (10000 : ℝ) ≤ sc.T * sc.T := by nlinarith
    have : sc.T * 10000 ≤ sc.T ^ 3 := by
      rw [show sc.T ^ 3 = sc.T * (sc.T * sc.T) by ring]
      exact mul_le_mul_of_nonneg_left w561615 w404670.le
    linarith
  have hf' : ∀ α i, (S α).f i ≤ ST.sc'.n := by rw [hn']; exact hf
  have hs' : ∀ α, s α = 0 ∨ g.β / ST.sc'.T ≤ s α ∧ s α ≤ g.β * ST.sc'.T := by
    intro α
    rcases hs α with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [hT']
      exact ⟨le_trans (div_le_div_of_nonneg_left hβ.le w404670 w414016) h1,
        h2.trans (mul_le_mul_of_nonneg_left w414016 hβ.le)⟩
  obtain ⟨w294459, w767853⟩ : ∃ w294459 : Finset σ → ∀ α, w131897 → ZMod (ST.w166199 α), w294459 = fun A α =>
      if α ∈ A then (fun ω => U α ω - ((P * (w249891 α ω).val : ℕ) : ZMod (ST.w166199 α))) else U α := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset σ → σ ⊕ σ → w131897 → ℤ,
      V = fun A k => k.elim (fun α => w136914 (w294459 A α)) (fun α => w136914 (w249891 α)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset σ → w.A.M.F, x = fun A => w381257 Finset.univ fun k : σ ⊕ σ => k.elim
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.w173335 α).Y (w294459 A α))
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.w121925 α).Y (w249891 α)) := ⟨_, rfl⟩
  have w326121 : ∀ A : Finset σ, w369767 (fun ω α => (w294459 A α ω, w249891 α ω)) := by
    intro A
    let e : (∀ α, ZMod (ST.w166199 α) × ZMod (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ZMod (ST.w166199 α) × ZMod (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t α => (if α ∈ A then (t α).1 - ((P * (t α).2.val : ℕ) : ZMod (ST.w166199 α)) else (t α).1,
          (t α).2)
        invFun := fun t α => (if α ∈ A then (t α).1 + ((P * (t α).2.val : ℕ) : ZMod (ST.w166199 α)) else (t α).1,
          (t α).2)
        left_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h]
        right_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h] }
    have h := w063112.w523873 hU e
    convert h using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [w767853, e, hα]
  have w286148 : ∀ A α, w369767 (w294459 A α) ∧ w369767 (w249891 α) ∧ Indep (w294459 A α) (w249891 α) := fun A α =>
    w250976.1 ((w834876.1 (w326121 A)).1 α)
  have w592256 : ∀ A, w.w937997 ST.sc' (fun k : σ ⊕ σ => k.elim
      (fun α => w775606 g (S α) (hi α) (s α) P (g.β * ST.sc'.T) 0)
      (fun α => w775606 g (S α) (hi α) (s α) P (g.β * ST.sc'.T) 1)) (V A) (x A) := by
    intro A
    rw [hV, hx]
    exact ST.w973593 (w294459 A) w249891 (fun α => (w286148 A α).1) (fun α => (w286148 A α).2.1)
  have w441161 : ∀ A : Finset σ, ∀ P' ∈ ST.sc'.ω.S, ∃ E : σ ⊕ σ → w131897 → ZMod ((P' : ℕ) ^ ST.sc'.n),
      w369767 (fun ω k => E k ω) ∧ ∀ k, v780494 (fun ω => E k ω ≠ w398963 _ (V A k) ω) ≤ ST.sc'.τ / 4 := by
    intro A P' hP'
    let w770129 : σ ⊕ σ → ℕ := fun k => k.elim ST.w166199 (fun α => ST.D α * ST.h ^ 2)
    haveI w912812 : ∀ k, NeZero (w770129 k) := fun k => by
      cases k with
      | inl α => exact ST.w492918 α
      | inr α => exact ST.w804506 α
    let X : (k : σ ⊕ σ) → w131897 → ZMod (w770129 k) := fun k => match k with
      | .inl α => w294459 A α
      | .inr α => w249891 α
    let e : (∀ α, ZMod (ST.w166199 α) × ZMod (ST.D α * ST.h ^ 2)) ≃ (∀ k, ZMod (w770129 k)) :=
      { toFun := fun t k => match k with
          | .inl α => (t α).1
          | .inr α => (t α).2
        invFun := fun u α => (u (.inl α), u (.inr α))
        left_inv := fun t => rfl
        right_inv := fun u => by
          funext k
          cases k <;> rfl }
    have hX : w369767 fun ω k => X k ω := by
      have h := w063112.w523873 (w326121 A) e
      convert h using 2 with ω
      funext k
      cases k <;> rfl
    have w768970 : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.w694196 P' hP').2
    have hP0 : (0 : ℝ) ≤ (P' : ℝ) := Nat.cast_nonneg _
    have w904298 : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 w768970 _
    have hτ1 : ST.sc'.τ ≤ 1 := by
      refine ST.τ''.2.2.2.trans ?_
      exact inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
    have w551961 : 0 < ST.sc'.τ := ST.sc'.w282656
    have w619423 : ∀ k, 4 * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (w770129 k : ℝ) ∧ ST.sc'.Y ^ ST.sc'.n ≤ (w770129 k : ℝ) := by
      intro k
      have w597482 : 0 ≤ ST.sc'.Y ^ ST.sc'.n := pow_nonneg (hP0.trans w768970) _
      cases k with
      | inl α =>
        have h1 := ST.w839895 α
        have h2 := ST.w291628 α
        have h3 : ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (ST.w166199 α : ℝ) :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w783926)) h2
        have h4 : ST.sc'.τ * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ST.sc'.τ * (ST.w166199 α : ℝ) :=
          mul_le_mul_of_nonneg_left h3 w551961.le
        have h5 : ST.sc'.τ * (ST.w166199 α : ℝ) ≤ (ST.w166199 α : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ST.w166199 α)]
        exact ⟨h1.trans h4, by simp only [w770129, Sum.elim_inl]; linarith⟩
      | inr α =>
        have h1 := ST.w839895 α
        have h5 : ST.sc'.τ * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ST.D α * ST.h ^ 2)]
        exact ⟨h1, by simp only [w770129, Sum.elim_inr]; linarith⟩
    have hm : ∀ k, (P' : ℕ) ^ ST.sc'.n ≤ w770129 k := fun k => by
      have := w904298.trans (w619423 k).2
      exact_mod_cast this
    haveI : NeZero ((P' : ℕ) ^ ST.sc'.n) := ⟨pow_ne_zero _ P'.2.ne_zero⟩
    obtain ⟨E, hE, w032394⟩ := w177933 hX hm
    refine ⟨E, hE, fun k => ?_⟩
    have w190203 : (0 : ℝ) < (w770129 k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (w912812 k).out
    have hb : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) / (w770129 k : ℝ) ≤ ST.sc'.τ / 4 := by
      rw [div_le_iff₀ w190203]
      linarith [(w619423 k).1]
    refine le_trans (le_of_eq ?_) ((w032394 k).trans hb)
    rw [hV]
    cases k <;> rfl
  have key := hc w ST.sc' g w080981 P w169846 σ w657840 S hi w473158 hf' s hs' ST.w166199 (fun α => ST.D α * ST.h ^ 2)
    ST.w766968 ST.w291628 ST.w161847 ST.w496594 U w249891 hU V
    (fun A α => by
      rw [hV, w767853]
      simp only [Sum.elim_inl]
      split_ifs <;> rfl)
    (fun A α => by rw [hV]; rfl) w441161 x w592256
  have hsplit : ∀ A, (g.β * ST.sc'.T).toNNReal • x A =
      w.w664843 ST.w173335 (fun α => (s α).toNNReal) (w294459 A) ⊞₂ w.w664843 ST.w121925 (fun α => (s α).toNNReal) w249891 := by
    intro A
    have hI := w935828 (Z := w294459 A) (Z' := w249891) (w834876.1 (w326121 A)).2 fun α => (w286148 A α).2.2
    obtain ⟨K, hK, hmem, -⟩ := w525773 (W := w.A.tow058570) hI
      (x := fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.w173335 α).Y (w294459 A α))
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.w121925 α).Y (w249891 α))) fun k => by
      cases k with
      | inl α =>
        have hu := (w286148 A α).1
        refine ⟨w518011 ?_, (w140289 (X := w.A.M.F) (w294459 A α)).1.smul _ _ ((ST.w173335 α).fix _ hu)⟩
        simp only [Sum.elim_inl]
        rw [w560912.w064075, (ST.w173335 α).mean _ hu, mul_zero]
      | inr α =>
        have hu := (w286148 A α).2.1
        refine ⟨w518011 ?_, (w140289 (X := w.A.M.F) (w249891 α)).1.smul _ _ ((ST.w121925 α).fix _ hu)⟩
        simp only [Sum.elim_inr]
        rw [w560912.w064075, (ST.w121925 α).mean _ hu, mul_zero]
    have w639332 : ∀ α, (g.β * ST.sc'.T).toNNReal * (s α / (g.β * ST.sc'.T)).toNNReal = (s α).toNNReal := by
      intro α
      rw [← Real.toNNReal_mul w671926.le, mul_div_cancel₀ _ w671926.ne']
    rw [hx]
    simp only []
    rw [w534608 hK hmem, w658576, w024786, w024786]
    simp only [w178017.w664843, Sum.elim_inl, Sum.elim_inr, smul_smul, w639332]
  have e0 : w294459 ∅ = U := by
    funext α
    simp [w767853]
  have e1 : w294459 Finset.univ = fun α ω => U α ω - ((P * (w249891 α ω).val : ℕ) : ZMod (ST.w166199 α)) := by
    funext α
    simp [w767853]
  rw [hsplit, hsplit, e0, e1] at key
  refine key.trans (le_of_eq ?_)
  rw [hT']
  ring

end w883580
