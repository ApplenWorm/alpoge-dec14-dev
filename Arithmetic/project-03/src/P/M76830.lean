module

public import P.M75134
public import P.M67856

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open v900361

@[reducible] def Val.w743424 (lo k : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Fin k, fun j => lo + j, fun _ => φ⟩
@[reducible] def Val.v078602 (V V' : Val) : Val := ⟨V.a + V'.a, V.w229600 ⊕ V'.w229600, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'' : Val} {D D' lo lo' hi hi' k j a : ℕ} {φ : (Fin a → F) → SignType × ℤ}
lemma Val.w117944 (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.w743424 lo k φ).v753664 j φ :=
  ⟨⟨j - lo, by omega⟩, .refl _, Nat.add_sub_cancel' h1, fun _ => rfl⟩
lemma Val.w258163 (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.w743424 lo k φ).v364617 D lo' hi :=
  fun t => ⟨h1.trans (Nat.le_add_right ..), (Nat.add_lt_add_left t.2 lo).trans_le h2, h⟩
lemma Val.w026539 : V.Le (V.v078602 V') := fun t => ⟨.inl t, Fin.castAddEmb _, rfl, fun _ => rfl⟩
lemma Val.w394778 : V'.Le (V.v078602 V') := fun t => ⟨.inr t, Fin.natAddEmb _, rfl, fun _ => rfl⟩
lemma Val.v753664.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.v753664 j ψ) (h' : V.Le V') : V'.v753664 j ψ := by
  obtain ⟨t, e, ht, hφ⟩ := h
  obtain ⟨t', e', ht', hφ'⟩ := h' t
  exact ⟨t', e.trans e', ht'.trans ht, fun v => (hφ' v).trans (hφ _)⟩
lemma Val.v364617.v078602 (h : V.v364617 D lo hi) (h' : V'.v364617 D lo hi) : (V.v078602 V').v364617 D lo hi := by
  rintro (t | t)
  · exact ⟨(h t).1, (h t).2.1, fun v => (h t).2.2 _⟩
  · exact ⟨(h' t).1, (h' t).2.1, fun v => (h' t).2.2 _⟩
lemma Val.v364617.mono (h : V.v364617 D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.v364617 D' lo' hi' :=
  fun t => ⟨h1.trans (h t).1, (h t).2.1.trans_le h2, fun v => ((h t).2.2 v).trans (Int.ofNat_le.2 h0)⟩
lemma w806200 : card (@w107230 V) = 6561 + card V.w229600 * (4 * 4 ^ V.a) := by
  have w968328 : card SignType = 3 := rfl
  simp [w968328]
end

def w866349 (K C C' l : ℕ) : w049791 := ⟨C * 2 ^ l / K, K * C * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * w553964 (2 ^ l)⟩

def v752461 (a e K n₀ : ℕ) : Prop := ∀ (w493594 : Val) (D₁ i₀ l I C C' n M γ w091031 : ℕ), w493594.v364617 D₁ 0 i₀ → 1 ≤ I →
  w493594.a + 3 ≤ 2 ^ I → 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
  K * (C + C') * n ≤ D₁ → 1 ≤ γ → γ ≤ 2 ^ I → a * I + 1 ≤ M → card (@w107230 w493594) + a * I < 2 ^ w091031 →
  ∃ (V : Val) (E : (w014574 (a * I + 1) M γ w091031 l (w493594.a + a + 1) ⊕ w250880 (a * I + 1) M × v188849 l → F) → w654877),
    V.v364617 D₁ 0 (i₀ + e * I) ∧ V.a = w493594.a + K * n ∧ card V.w229600 ≤ card w493594.w229600 + 2 * (e * I) ∧ E 0 = 1 ∧
    (∀ x, w225675 D₁ (E x) ≤ 2 ^ ((a * I + 2) * 2 ^ M * γ * ((w493594.a + a + 1) * 2 ^ l + 2 * (K * 2 ^ l * w553964 (2 ^ l)))) ∧
      w988864 0 (i₀ + e * I) (E x)) ∧
    (∀ q, 2 ^ (a * I + 1) * γ ≤ 2 ^ l → card (@w107230 w493594) + a * I + w091031 ≤ q → w493594.a + a + 1000 ≤ q → l ≤ q →
      @w516496 V _ ((a * I + 2) * 2 ^ M * γ * (K * 2 ^ l * w553964 (2 ^ l) * q ^ 50)) E) ∧
    ∀ (T' T y n₁ σ₁ : ℕ) (ε : v188849 T' × v188849 l ≃+ v188849 T) (Pl : Type) [Fintype Pl] (P : w110169) (w730013 : Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (w493594.a + 3) ^ 2 * y * 2 ^ T' → (w493594.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
      2 ^ (a * I) * σ₁ ≤ n₁ → D₁ ≤ P.w196953.D → P.i₀ = i₀ → P.w196953.Flat i₀ (i₀ + e * I) P.h →
      P.c + P.Q * (2 ^ (a * I) * n₁) * (4 * (K * 2 ^ l * w553964 (2 ^ l)) + 3) + P.w196953.s ≤ P.h →
      (w866349 K C C' l).w077896 P.h (P.Q * (2 ^ (a * I) * n₁)) P.σ →
      2 * (a * (I + 2) * n₁ + γ * (card Pl * 2 ^ T')) ≤ w730013 false * (2 ^ M * γ) →
      16 * a * 2 ^ (a * I) * n₁ ≤ w730013 true * 2 ^ M →
      ∀ f : (v188849 T → Pl → F) → w654877, @w851932 w493594 _ _ y f →
        v149832 P (e * I) σ₁ (2 ^ (a * I) * n₁) (a * n₁) (2 ^ I)
          (10 ^ 5 + 4 * 2 ^ (a * I + 1) * γ + w091031 + (w493594.a + a + 1) * (l + (a * I + 1))) (2 ^ M) w730013 E
          fun x : Pl × v188849 T' → w689164 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma w362215 (w : ℕ) : 1 ≤ w553964 w := Nat.one_le_pow _ _ (Nat.succ_pos _)

private def w771790 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.v753664 j φ₁ → V.v753664 j φ₂ →
        @w548497 V D j (w866349 K C C' l) l (K * 2 ^ l * w553964 (2 ^ l)) ∧
          @w634755 V D j (w866349 K C C' l) l (K * 2 ^ l * w553964 (2 ^ l)) _ _ _ _ _ fl β ld

private lemma w845228 {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  refine (Nat.mul_le_mul_right n ?_).trans hD
  calc C + C' + b ≤ (1 + b) * (C + C') := by nlinarith [Nat.zero_le (b * C')]
    _ ≤ K * (C + C') := Nat.mul_le_mul_right _ hK

private lemma w086190 {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C :=
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ K * C := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hK

private lemma w106525 {w432737 β K C C' n l D j : ℕ} {φ} (h : w448583 4 w432737 C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (w432737 + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.v753664 j φ) :
    @w548497 V D j (w866349 K C C' l) l (K * 2 ^ l * w553964 (2 ^ l)) := by
  have w098123 := h.2 V D j (2 ^ l) 4 hV (w845228 hC (by omega) hD) hl
    ((Nat.mul_le_mul_right n (by omega)).trans hn) le_rfl
  have short : 2 ^ l ≤ 2 ^ l * w553964 (2 ^ l) := Nat.le_mul_of_pos_right _ (w362215 _)
  refine (w008368 w098123).mono ?_ (Nat.div_le_div_left (by omega) (by omega)) ?_
    (Nat.div_le_div_left (by omega) (by omega)) ?_
  · calc 1000 * (w432737 * 2 ^ l * w553964 (2 ^ l) + 2 ^ l) ≤ 1000 * (w432737 * 2 ^ l * w553964 (2 ^ l) + 2 ^ l * w553964 (2 ^ l)) := by omega
      _ = 1000 * (w432737 + 1) * 2 ^ l * w553964 (2 ^ l) := by ring
      _ ≤ K * 2 ^ l * w553964 (2 ^ l) := by gcongr
  · exact Nat.mul_le_mul_right _ ((mul_comm ..).trans_le (w086190 hC (by omega)))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma w801941 {k d β ld w943703 b K C C' n l D j : ℕ} {g : Fin d → v188849 k} {φ}
    (h : w429216 g β ld w943703 C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < w943703) (h1 : w943703 ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.v753664 j φ) :
    @w634755 V D j (w866349 K C C' l) l (K * 2 ^ l * w553964 (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have size : w943703 * 2 ^ l * w553964 (2 ^ l) ≤ K * 2 ^ l * w553964 (2 ^ l) := by gcongr
  refine (h.2 V D j l hV (w845228 hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)).mono size
    (Nat.div_le_div_left h1 h0) (Nat.mul_le_mul_right _ ?_) (Nat.div_le_div_left h1 h0) size
  simpa using w086190 (c := 1) hC (by omega : 1 * (1 + b) ≤ K)

private lemma w300280 (h₁ : w499401) {k d β ld w962180 b w943703 : ℕ} {g : Fin d → v188849 k} (h0 : 0 < w943703)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → w943703 * (C + b) ≤ C' → w962180 * (C + C') ^ 3 ≤ n → ∃ φ, w429216 g β ld w943703 C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ w771790 (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨w770535, w153426, w432737, -, hq⟩ := w270791 h₁ 4
  have hb : 1 + b ≤ w943703 * (1 + b) := Nat.le_mul_of_pos_left _ h0
  obtain ⟨K, w456038, w475049, w303567, w824431⟩ : ∃ K, 160 * (1 + w153426) ≤ K ∧ 1000 * (w432737 + 1) ≤ K ∧ w943703 * (1 + b) ≤ K ∧ 16 + w943703 ≤ K :=
    ⟨160 * (1 + w153426) + 1000 * (w432737 + 1) + w943703 * (1 + b) + (16 + w943703), by omega, by omega, by omega, by omega⟩
  refine ⟨K, w770535 + w962180, by omega, fun D l C C' n hC hC' hn hl hK hD => ?_⟩
  rw [add_mul] at hn
  obtain ⟨φ₁, q⟩ := hq C C' n hC ((w086190 hC w456038).trans hC') (by omega)
  obtain ⟨φ₂, r⟩ := hr C C' n hC ((w086190 hC w303567).trans hC') (by omega)
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  refine ⟨_, _, φ₁, φ₂, ?_, fun v => (q.1 v).trans (Int.ofNat_le.2 (w845228 hC (by omega) hD)),
    fun v => (r.1 v).trans (Int.ofNat_le.2 (w845228 hC (by omega) hD)), fun V j v₁ v₂ =>
    ⟨w106525 q hC w456038 w475049 hl hK hD V v₁, w801941 r hC h0 (by omega) (by omega) hl hK hD V v₂⟩⟩
  calc 8 * n + 8 + w943703 * n ≤ (16 + w943703) * n := by rw [add_mul]; omega
    _ ≤ K * n := Nat.mul_le_mul_right _ w824431

private lemma w282345 {w493594 : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : w493594.v364617 D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.v364617 D 0 (i₀ + m) ∧ V.a = w493594.a + A ∧ card V.w229600 ≤ card w493594.w229600 + 2 * m ∧ w493594.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.v753664 j φ₁ ∧ V.v753664 j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let new : Val := ((Val.w743424 i₀ m φ₁).v078602 (Val.w743424 i₀ m φ₂)).v078602 pad
  refine ⟨w493594.v078602 new, ?_, ?_, ?_, Val.w026539, fun j l r => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (Nat.le_add_right ..)).v078602
      (((Val.w258163 h₁ zero_le le_rfl).v078602 (Val.w258163 h₂ zero_le le_rfl)).v078602 fun t => t.elim)
  · show w493594.a + (a₁ + a₂ + (A - (a₁ + a₂))) = w493594.a + A
    omega
  · show card (w493594.w229600 ⊕ (Fin m ⊕ Fin m) ⊕ Empty) ≤ _
    simp [two_mul]
  · exact (((Val.w117944 l r).mono Val.w026539).mono Val.w026539).mono Val.w394778
  · exact (((Val.w117944 l r).mono Val.w394778).mono Val.w026539).mono Val.w394778

private lemma w262025 {A : Type} [Fintype A] {w091031 : ℕ} (h : card A < 2 ^ w091031) :
    ∃ cd : A → Fin w091031 → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨c, hc⟩ := w353509 (A := A) (K := Fin w091031) (by simpa using h)
  exact ⟨fun k => c (some k), c.injective.comp (Option.some_injective _),
    fun k e => Option.some_ne_none k (c.injective (e.trans hc.symm))⟩

private lemma w573739 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : w771790 fl β ld K n₀) (hc : Core a e fl β ld) : v752461 a e K n₀ := by
  intro w493594 D i₀ l I C C' n M γ w091031 hV hI hα hC hC' hn hl w379275 hD hγ hγ' hM w777486
  obtain ⟨a₁, a₂, φ₁, φ₂, hA, b₁, b₂, w417980⟩ := hT D l C C' n hC hC' hn hl w379275 hD
  obtain ⟨V, ok, arity, w250658, le, w994966⟩ := w282345 (e * I) hV hA b₁ b₂
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  have w109557 : 0 < D := (Nat.mul_pos (Nat.mul_pos hK (by omega)) n1).trans_le hD
  have hs : 2 ^ l ≤ K * 2 ^ l * w553964 (2 ^ l) :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (w362215 _))
  obtain ⟨𝓜, kinds, args, w290404, w497879⟩ := hc w493594 V D i₀ l _ I (w866349 K C C' l) w109557 le hV hs hI hα
    fun j l r => w417980 V j (w994966 j l r).1 (w994966 j l r).2
  obtain ⟨cd, inj, nz⟩ := w262025 (kinds.trans_lt w777486)
  have em : ∀ k, 𝓜.w574571 k ↪ Fin (w493594.a + a + 1) := fun k =>
    (Function.Embedding.nonempty_of_card_le (by simpa using (args k).trans (Nat.le_succ _))).some
  refine ⟨V, w647542 em cd (a * I + 1) M γ, ok, arity, w250658, w307977 em cd nz, w003746 em cd inj (fun k x => ?_) hM,
    fun q h1 h2 h3 h4 => w637380 em cd w290404 hM hγ h1 (by omega) h3 h4 ?_ hs, ?_⟩
  · exact ⟨w516496.w847700 (w290404 k) ok fun p => x p.1 p.2, w516496.f670928 (w290404 k) ok fun p => x p.1 p.2⟩
  · exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_right _ hγ).trans h1)
  intro T' T y n₁ σ₁ ε Pl _ P w730013 w223984 hPl hn₁ hT' hσ w758293 hi flat w654594 w117456 w796495 w288928 f hf
  refine w757148 em inj nz (w497879 T' T y n₁ σ₁ ε Pl P w223984 hPl hn₁ hT' hσ w758293 hi flat (le_trans ?_ w654594) w117456 f hf)
    rfl hγ hγ' hM w730013 (by simpa using w796495) w288928
  have : 2 ^ l + 2 * (K * 2 ^ l * w553964 (2 ^ l)) + (w866349 K C C' l).m + 3 ≤ 4 * (K * 2 ^ l * w553964 (2 ^ l)) + 3 := by
    simp only [w866349]; omega
  gcongr

theorem v538031 (h₁ : w499401) (h₂ : w159696) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ v752461 a e K n₀ := by
  obtain ⟨K₀, w606078⟩ := w748540 h₂
  obtain ⟨ν, k₀, w619038⟩ := v537254 (w492865 w903956) K₀
  obtain ⟨k, hk, d, g, β, ld, d0, hd, w564077, w760782, w962180, b, w943703, w638797, hr⟩ := w606078 ν k₀
  obtain ⟨a, e, a1, e1, hc⟩ := w619038 k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa using d0)
    (by simpa using hd) w564077 (by simpa using w760782)
  obtain ⟨K, n₀, K1, hT⟩ := w300280 h₁ w638797 hr
  exact ⟨a, e, K, n₀, a1, e1, K1, w573739 K1 hT hc⟩

end
end w357961.v810778
