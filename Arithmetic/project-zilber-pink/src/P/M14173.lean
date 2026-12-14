module
public import P.M32276
public import P.M34669
public import P.M42752
public import P.M42796
public import P.M03621
public import P.M06101
public import P.M62551

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

theorem w558934 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : w555471 L) :
    ∃ cS : ℕ, ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w501155 : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → v088177 g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.w514595 sc w501155 (q α) (S α).w321324) (p : v921748 L) (s : σ → ℝ)
    (ST : w621322 w sc g w501155 S hi q J p s cS),
    (∀ α, (S α).w098372 (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    (Fintype.card σ : ℝ) ≤ sc.T → (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (U : ∀ α, w131897 → w778835 w.D (ST.w166199 α)) (w249891 : ∀ α, w131897 → w778835 w.D (ST.D α * ST.h ^ 2)),
      w369767 (fun ω α => (U α ω, w249891 α ω)) →
      dist ((w.v485645 p).v885041 (w.w664843 ST.w173335 (fun α => (s α).toNNReal) U ⊞₂
          w.w664843 ST.w121925 (fun α => (s α).toNNReal) w249891))
        ((w.v485645 p).v885041 (w.w664843 ST.w173335 (fun α => (s α).toNNReal)
            (fun α => w.w425505 w501155 (U α) fun o => -(π * w.w623945 w501155 (w249891 α) o)) ⊞₂
          w.w664843 ST.w121925 (fun α => (s α).toNNReal) w249891)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  obtain ⟨c, hc⟩ := w964974 L hS
  refine ⟨c, ?_⟩
  intro w sc g w501155 σ _ _ S hi q _ J p s ST w473158 hf w790002 hcard hs π w452736 w410050 w301980 hπi U w249891 hU
  obtain ⟨w399353, hn', w888618, hY', hT'⟩ := ST.w800205
  have w080981 : w.w451918 c ST.sc' g := ST.w812146
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w414016 : sc.T ≤ sc.T ^ 3 := by
    have h3 : 0 ≤ sc.T * (sc.T - 1) * (sc.T + 1) :=
      mul_nonneg (mul_nonneg w404670.le (by linarith)) (by linarith)
    nlinarith [h3]
  have w783926 : (1 : ℝ) ≤ ST.sc'.T := by rw [hT']; linarith
  have hβ : 0 < g.β := by
    obtain ⟨-, -, w874779, -⟩ := w080981.1.2
    exact lt_of_lt_of_le (pow_pos (by linarith) _) w874779
  have w671926 : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have w169846 : ((p.1.P : ℕ) : ℝ) ≤ ST.sc'.T := by rw [hT']; exact w790002.trans w414016
  have w766482 : NumberField.house (π : L) ≤ ST.sc'.T := by rw [hT']; exact w301980.trans w414016
  have w025494 : NumberField.house ((π : L)⁻¹) ≤ ST.sc'.T := by rw [hT']; exact hπi.trans w414016
  have hIn : w.w231743 ST.sc'.ω := w080981.2.2.1.2.1
  have w916902 : w.w809109 ^ 10 ≤ sc.T ^ 3 := by rw [← hT']; exact w080981.2.2.2
  have hd : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have w336675 : (1 : ℝ) ≤ w.w809109 := w110546.trans hd
  have w798550 : w.w809109 ≤ sc.T := by
    by_contra h
    push_neg at h
    have h1 : sc.T ^ 10 < w.w809109 ^ 10 := pow_lt_pow_left₀ h w404670.le (by norm_num)
    have h2 : sc.T ^ 3 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
    linarith
  have w611012 : w.w809109 ^ 4 ≤ sc.T ^ 2 := by
    by_contra h
    push_neg at h
    have h1 : (sc.T ^ 2) ^ 5 < (w.w809109 ^ 4) ^ 5 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    have h2 : (w.w809109 ^ 10) ^ 2 ≤ (sc.T ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) w916902 2
    have h3 : sc.T ^ 6 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
    rw [← pow_mul, ← pow_mul] at h1 h2
    norm_num at h1 h2
    linarith
  have w439582 : (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ ST.sc'.T := by
    rw [hT']
    have h1 : (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T * (3 * sc.T) :=
      mul_le_mul (hd.trans w798550) (by linarith) (by positivity) w404670.le
    nlinarith
  have w218238 : ∀ α, 4 * (Fintype.card w.D : ℝ) * w.w809109 ^ 3 * NumberField.house (π : L) *
      ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ST.sc'.τ * ST.w166199 α := by
    intro α
    have w767044 : 0 ≤ NumberField.house (π : L) := NumberField.house_nonneg _
    have a1 : (Fintype.card w.D : ℝ) * w.w809109 ^ 3 ≤ w.w809109 ^ 4 := by
      calc (Fintype.card w.D : ℝ) * w.w809109 ^ 3 ≤ w.w809109 * w.w809109 ^ 3 :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ = w.w809109 ^ 4 := by ring
    have hk : (Fintype.card w.D : ℝ) * w.w809109 ^ 3 * NumberField.house (π : L) ≤ sc.T ^ 3 := by
      calc (Fintype.card w.D : ℝ) * w.w809109 ^ 3 * NumberField.house (π : L) ≤ sc.T ^ 2 * sc.T :=
            mul_le_mul (a1.trans w611012) w301980 w767044 (by positivity)
        _ = sc.T ^ 3 := by ring
    have w190203 : (0 : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc 4 * (Fintype.card w.D : ℝ) * w.w809109 ^ 3 * NumberField.house (π : L) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ)
        = 4 * ((Fintype.card w.D : ℝ) * w.w809109 ^ 3 * NumberField.house (π : L)) *
          ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by ring
      _ ≤ 4 * sc.T ^ 3 * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by gcongr
      _ ≤ ST.sc'.τ * ST.w166199 α := ST.w161847 α
  have hf' : ∀ α i, (S α).f i ≤ ST.sc'.n := by rw [hn']; exact hf
  have hs' : ∀ α, s α = 0 ∨ g.β / ST.sc'.T ≤ s α ∧ s α ≤ g.β * ST.sc'.T := by
    intro α
    rcases hs α with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [hT']
      exact ⟨le_trans (div_le_div_of_nonneg_left hβ.le w404670 w414016) h1,
        h2.trans (mul_le_mul_of_nonneg_left w414016 hβ.le)⟩
  obtain ⟨w294459, w767853⟩ : ∃ w294459 : Finset σ → ∀ α, w131897 → w778835 w.D (ST.w166199 α), w294459 = fun A α =>
      if α ∈ A then w.w425505 w501155 (U α) (fun o => -(π * w.w623945 w501155 (w249891 α) o)) else U α := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset σ → σ ⊕ σ → w131897 → 𝓞 L,
      V = fun A k => k.elim (fun α => w.w623945 1 (w294459 A α)) (fun α => w.w623945 1 (w249891 α)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset σ → w.W.M.F, x = fun A => w381257 Finset.univ fun k : σ ⊕ σ => k.elim
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.w173335 α).Y (w294459 A α))
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.w121925 α).Y (w249891 α)) := ⟨_, rfl⟩
  have w326121 : ∀ A : Finset σ, w369767 (fun ω α => (w294459 A α ω, w249891 α ω)) := by
    intro A
    let e : (∀ α, w778835 w.D (ST.w166199 α) × w778835 w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, w778835 w.D (ST.w166199 α) × w778835 w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t α => (if α ∈ A then w251105 (w.v072991 w501155) (t α).1 (-(π * w136914 (w.v072991 w501155) (t α).2))
            else (t α).1, (t α).2)
        invFun := fun t α => (if α ∈ A then (t α).1 - w909024 (w.v072991 w501155) (ST.w166199 α) (-(π * w136914 (w.v072991 w501155) (t α).2))
            else (t α).1, (t α).2)
        left_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h, w251105]
        right_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h, w251105] }
    have h := w063112.w523873 hU e
    convert h using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [w767853, e, hα, w178017.w425505, w178017.w623945]
  have w286148 : ∀ A α, w369767 (w294459 A α) ∧ w369767 (w249891 α) ∧ Indep (w294459 A α) (w249891 α) := fun A α =>
    w250976.1 ((w834876.1 (w326121 A)).1 α)
  have w592256 : ∀ A, w.w937997 ST.sc' (w408918 w501155 fun k : σ ⊕ σ => k.elim
      (fun α => w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * ST.sc'.T) 0)
      (fun α => w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * ST.sc'.T) 1)) (V A) (x A) := by
    intro A
    rw [hV, hx]
    exact ST.w973593 (w294459 A) w249891 (fun α => (w286148 A α).1) (fun α => (w286148 A α).2.1)
  have w441161 : ∀ A : Finset σ, ∀ P' ∈ ST.sc'.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P' : ℕ) ^ ST.sc'.n),
      w.w356504 P' ST.sc'.n (ST.sc'.τ / 4) E (V A) := by
    intro A P' hP'
    let w770129 : σ ⊕ σ → ℕ := fun k => k.elim ST.w166199 (fun α => ST.D α * ST.h ^ 2)
    haveI w912812 : ∀ k, NeZero (w770129 k) := fun k => by
      cases k with
      | inl α => exact ST.w492918 α
      | inr α => exact ST.w804506 α
    let X : (k : σ ⊕ σ) → w131897 → w778835 w.D (w770129 k) := fun k => match k with
      | .inl α => w294459 A α
      | .inr α => w249891 α
    let e : (∀ α, w778835 w.D (ST.w166199 α) × w778835 w.D (ST.D α * ST.h ^ 2)) ≃ (∀ k, w778835 w.D (w770129 k)) :=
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
    have w572634 : P' ∈ w.w467740 := hIn (Finset.mem_coe.2 hP')
    have w768970 : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.w694196 P' hP').2
    have hP2 : (2 : ℝ) ≤ (P' : ℝ) := by exact_mod_cast P'.2.two_le
    have w597482 : 0 < ST.sc'.Y := by linarith
    have w904298 : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ (by linarith) w768970 _
    have hτ1 : ST.sc'.τ ≤ 1 := by
      refine ST.τ''.2.2.2.trans ?_
      exact inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
    have w551961 : 0 < ST.sc'.τ := ST.sc'.w282656
    have w619423 : ∀ k, 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (w770129 k : ℝ) := by
      intro k
      cases k with
      | inl α =>
        have h1 := ST.w839895 α
        have h2 := ST.w291628 α
        have h3 : ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (ST.w166199 α : ℝ) :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w783926)) h2
        exact h1.trans (mul_le_mul_of_nonneg_left h3 w551961.le)
      | inr α => exact ST.w839895 α
    set B : ℝ := 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n / ST.sc'.τ with w332491
    have hB0 : 0 < B := by positivity
    have w881476 : ST.sc'.Y ^ ST.sc'.n ≤ B := by
      rw [w332491, le_div_iff₀ w551961]
      have w515559 : 0 ≤ ST.sc'.Y ^ ST.sc'.n := by positivity
      nlinarith
    have hPQ : (P' : ℕ) ^ ST.sc'.n ≤ ⌈B⌉₊ := by
      have : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ (⌈B⌉₊ : ℝ) := (w904298.trans w881476).trans (Nat.le_ceil _)
      exact_mod_cast this
    have hQ : ∀ k, ⌈B⌉₊ ≤ w770129 k := fun k =>
      Nat.ceil_le.2 ((div_le_iff₀ w551961).2 (by linarith [w619423 k]))
    obtain ⟨E, hE⟩ := w.w715382 w572634 ST.sc'.n ⌈B⌉₊ hPQ hQ X hX
    have w546741 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil _
    have w307765 : (0 : ℝ) < (⌈B⌉₊ : ℝ) := hB0.trans_le w546741
    have w032394 : (Fintype.card w.D : ℝ) * ((P' : ℕ) ^ ST.sc'.n : ℕ) / (⌈B⌉₊ : ℝ) ≤ ST.sc'.τ / 4 := by
      rw [div_le_iff₀ w307765]
      have hBe : ST.sc'.τ / 4 * B = (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n := by
        rw [w332491]; field_simp
      calc (Fintype.card w.D : ℝ) * ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n := mul_le_mul_of_nonneg_left w904298 (by positivity)
        _ = ST.sc'.τ / 4 * B := hBe.symm
        _ ≤ ST.sc'.τ / 4 * (⌈B⌉₊ : ℝ) := mul_le_mul_of_nonneg_left w546741 (by positivity)
    unfold w178017.w356504 at hE ⊢
    refine ⟨E, hE.1, fun k τ' => ?_⟩
    have w774620 : V A k = w.w623945 1 (X k) := by rw [hV]; cases k <;> rfl
    rw [w774620]
    exact (hE.2 k τ').trans w032394
  have key := hc w ST.sc' g w080981 w501155 p w169846 π w452736 w410050 w766482 w025494 σ w439582 S hi w473158 hf' s hs' ST.w166199
    (fun α => ST.D α * ST.h ^ 2) ST.w766968 ST.w291628 w218238 ST.w496594 U w249891 hU V
    (fun A α => by
      rw [hV, w767853]
      simp only [Sum.elim_inl]
      split_ifs <;> rfl)
    (fun A α => by rw [hV]; rfl) w441161 x w592256
  haveI : w.W.IsDense := w.tov166225.toExt.w175832
  have w239835 : ∀ (t : ℝ≥0) (y : w.W.M.F), w521195 y → w521195 (t • y) := fun t y hy =>
    (w.tov166225.toExt.w038301).2.2 t y hy
  have hsplit : ∀ A, (g.β * ST.sc'.T).toNNReal • x A =
      w.w664843 ST.w173335 (fun α => (s α).toNNReal) (w294459 A) ⊞₂ w.w664843 ST.w121925 (fun α => (s α).toNNReal) w249891 := by
    intro A
    have hI := w935828 (Z := w294459 A) (Z' := w249891) (w834876.1 (w326121 A)).2 fun α => (w286148 A α).2.2
    obtain ⟨K, hK, hmem, -⟩ := w525773 (W := w.W) hI
      (x := fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.w173335 α).Y (w294459 A α))
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.w121925 α).Y (w249891 α))) fun k => by
      cases k with
      | inl α =>
        have hu := (w286148 A α).1
        simp only [Sum.elim_inl]
        exact ⟨w239835 _ _ ((ST.w173335 α).w252960 _ hu), (w140289 (X := w.W.M.F) (w294459 A α)).1.smul _ _ ((ST.w173335 α).fix _ hu)⟩
      | inr α =>
        have hu := (w286148 A α).2.1
        simp only [Sum.elim_inr]
        exact ⟨w239835 _ _ ((ST.w121925 α).w252960 _ hu), (w140289 (X := w.W.M.F) (w249891 α)).1.smul _ _ ((ST.w121925 α).fix _ hu)⟩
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
  have e1 : w294459 Finset.univ = fun α => w.w425505 w501155 (U α) fun o => -(π * w.w623945 w501155 (w249891 α) o) := by
    funext α
    simp [w767853]
  rw [hsplit, hsplit, e0, e1] at key
  refine key.trans (le_of_eq ?_)
  rw [hT']
  ring

end w883580.Field.v690086
