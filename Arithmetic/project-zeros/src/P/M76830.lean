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
lemma Val.w117944 (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.w743424 lo k φ).v753664 j φ := by
  exact ⟨⟨j - lo, by omega⟩, Function.Embedding.refl _, show lo + (j - lo) = j by omega, fun v => rfl⟩
lemma Val.w258163 (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.w743424 lo k φ).v364617 D lo' hi := by
  intro (t : Fin k)
  exact ⟨show lo' ≤ lo + (t : ℕ) by omega, show lo + (t : ℕ) < hi by omega, h⟩
lemma Val.w026539 : V.Le (V.v078602 V') := by
  intro t
  exact ⟨.inl t, Fin.castAddEmb _, rfl, fun v => rfl⟩
lemma Val.w394778 : V'.Le (V.v078602 V') := by
  intro t
  exact ⟨.inr t, Fin.natAddEmb _, rfl, fun v => rfl⟩
lemma Val.v753664.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.v753664 j ψ) (h' : V.Le V') : V'.v753664 j ψ := by
  obtain ⟨t, e, h1, h2⟩ := h
  obtain ⟨t', e', w860464, h2'⟩ := h' t
  exact ⟨t', e.trans e', w860464 ▸ h1, fun v => by rw [h2', h2]; rfl⟩
lemma Val.v364617.v078602 (h : V.v364617 D lo hi) (h' : V'.v364617 D lo hi) : (V.v078602 V').v364617 D lo hi := by
  rintro (t | t)
  · obtain ⟨a, b, c⟩ := h t
    exact ⟨a, b, fun v => c _⟩
  · obtain ⟨a, b, c⟩ := h' t
    exact ⟨a, b, fun v => c _⟩
lemma Val.v364617.mono (h : V.v364617 D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.v364617 D' lo' hi' := by
  intro t
  obtain ⟨a, b, c⟩ := h t
  exact ⟨by omega, by omega, fun v => (c v).trans (by exact_mod_cast h0)⟩
lemma w806200 : card (@w107230 V) = 6561 + card V.w229600 * (4 * 4 ^ V.a) := by
  simp [Fintype.card_sum, Fintype.card_prod]
  rfl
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

private lemma w362215 (w : ℕ) : 1 ≤ w553964 w := by
  unfold w553964; exact Nat.one_le_pow _ _ (Nat.succ_pos _)

private def w771790 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.v753664 j φ₁ → V.v753664 j φ₂ →
        @w548497 V D j (w866349 K C C' l) l (K * 2 ^ l * w553964 (2 ^ l)) ∧
          @w634755 V D j (w866349 K C C' l) l (K * 2 ^ l * w553964 (2 ^ l)) _ _ _ _ _ fl β ld

private lemma w845228 {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  have : C + C' + b ≤ K * (C + C') := by nlinarith
  exact (Nat.mul_le_mul_right n this).trans hD

private lemma w086190 {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C := by
  have h1 : C + b ≤ (1 + b) * C := by nlinarith
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ h1
    _ = c * (1 + b) * C := by ring
    _ ≤ K * C := Nat.mul_le_mul_right _ hK

private lemma w106525 {w432737 β K C C' n l D j : ℕ} {φ} (h : w448583 4 w432737 C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (w432737 + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.v753664 j φ) :
    @w548497 V D j (w866349 K C C' l) l (K * 2 ^ l * w553964 (2 ^ l)) := by
  have w146636 : 48 ≤ K := by omega
  have hq := h.2 V D j (2 ^ l) 4 hV (w845228 hC (by omega) hD) hl (by nlinarith) le_rfl
  have hlg := w362215 (2 ^ l)
  refine w548497.mono (w008368 hq) ?_ ?_ ?_ ?_ ?_
  · have : 1000 * (w432737 * 2 ^ l * w553964 (2 ^ l) + 2 ^ l) ≤ 1000 * (w432737 + 1) * 2 ^ l * w553964 (2 ^ l) := by
      have : 2 ^ l ≤ 2 ^ l * w553964 (2 ^ l) := Nat.le_mul_of_pos_right _ hlg
      nlinarith
    exact this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show (C + β) * 4 * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by have := w086190 (c := 4) (K := K) (b := β) hC (by omega); linarith)
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show w432737 * 2 ^ l * w553964 (2 ^ l) ≤ K * 2 ^ l * w553964 (2 ^ l)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma w801941 {k d β ld w943703 b K C C' n l D j : ℕ} {g : Fin d → v188849 k} {φ}
    (h : w429216 g β ld w943703 C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < w943703) (h1 : w943703 ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.v753664 j φ) :
    @w634755 V D j (w866349 K C C' l) l (K * 2 ^ l * w553964 (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have hr := h.2 V D j l hV (w845228 hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)
  refine w634755.mono hr ?_ ?_ ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  · exact Nat.div_le_div_left h1 h0
  · show (C + b) * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by simpa using w086190 (c := 1) hC (by simpa using h2))
  · exact Nat.div_le_div_left h1 h0
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)

private lemma w300280 (h₁ : w499401) {k d β ld w962180 b w943703 : ℕ} {g : Fin d → v188849 k} (h0 : 0 < w943703)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → w943703 * (C + b) ≤ C' → w962180 * (C + C') ^ 3 ≤ n → ∃ φ, w429216 g β ld w943703 C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ w771790 (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨w770535, w153426, w432737, w841292, hq⟩ := w270791 h₁ 4
  obtain ⟨K, hK1, hK2, w053404, w156710⟩ : ∃ K, 160 * (1 + w153426) ≤ K ∧ 1000 * (w432737 + 1) ≤ K ∧ w943703 * (1 + b) ≤ K ∧ 16 + w943703 ≤ K :=
    ⟨160 * (1 + w153426) + 1000 * (w432737 + 1) + w943703 * (1 + b) + (16 + w943703), by omega, by omega, by omega, by omega⟩
  have hb : 1 + b ≤ K := le_trans (Nat.le_mul_of_pos_left _ h0) w053404
  refine ⟨K, w770535 + w962180, by omega, ?_⟩
  intro D l C C' n hC w491196 hn hl w379275 hD
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  obtain ⟨φ₁, hφ₁⟩ := hq C C' n hC
    (by have := w086190 (c := 160) (K := K) (b := w153426) hC hK1; omega)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  obtain ⟨φ₂, hφ₂⟩ := hr C C' n hC (w086190 hC w053404 |>.trans w491196)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  refine ⟨8 * n + 8, w943703 * n, φ₁, φ₂, ?_, fun v => (hφ₁.1 v).trans (Nat.cast_le.mpr (w845228 hC (by omega) hD)),
    fun v => (hφ₂.1 v).trans (Nat.cast_le.mpr (w845228 hC hb hD)), fun V j h1 h2 =>
      ⟨w106525 hφ₁ hC hK1 hK2 hl w379275 hD V h1, w801941 hφ₂ hC h0 (by omega) hb hl w379275 hD V h2⟩⟩
  have := Nat.mul_le_mul_right n w156710
  nlinarith

private lemma w282345 {w493594 : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : w493594.v364617 D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.v364617 D 0 (i₀ + m) ∧ V.a = w493594.a + A ∧ card V.w229600 ≤ card w493594.w229600 + 2 * m ∧ w493594.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.v753664 j φ₁ ∧ V.v753664 j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let T := (Val.w743424 i₀ m φ₁).v078602 (Val.w743424 i₀ m φ₂)
  refine ⟨w493594.v078602 (T.v078602 pad), ?_, ?_, ?_, Val.w026539, fun j h1 h2 => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (by omega)).v078602
      (((Val.w258163 h₁ (Nat.zero_le _) le_rfl).v078602 (Val.w258163 h₂ (Nat.zero_le _) le_rfl)).v078602 fun t => t.elim)
  · show w493594.a + (a₁ + a₂ + (A - (a₁ + a₂))) = w493594.a + A
    omega
  · show card (w493594.w229600 ⊕ ((Fin m ⊕ Fin m) ⊕ Empty)) ≤ _
    simp
    omega
  · exact (((Val.w117944 (k := m) h1 h2).mono (V' := T) Val.w026539).mono (V' := T.v078602 pad)
      Val.w026539).mono Val.w394778
  · exact (((Val.w117944 (k := m) h1 h2).mono (V' := T) Val.w394778).mono (V' := T.v078602 pad)
      Val.w026539).mono Val.w394778

private lemma w262025 {A : Type} [Fintype A] {w091031 : ℕ} (h : card A < 2 ^ w091031) :
    ∃ cd : A → Fin w091031 → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨e, he⟩ := w353509 (K := Fin w091031) (by simpa using h)
  refine ⟨fun a => e (some a), fun a b hab => Option.some_injective _ (e.injective hab), fun k hk => ?_⟩
  exact Option.some_ne_none k (e.injective (hk.trans he.symm))

private lemma w573739 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : w771790 fl β ld K n₀) (hc : Core a e fl β ld) : v752461 a e K n₀ := by
  intro w493594 D₁ i₀ l I C C' n M γ w091031 w021286 hI hα hC w491196 hn hl w379275 hD hγ w890232 hM w777486
  obtain ⟨a₁, a₂, φ₁, φ₂, ha, hb₁, hb₂, hXR⟩ := hT D₁ l C C' n hC w491196 hn hl w379275 hD
  obtain ⟨V, w330454, w814983, w599953, w649543, w070144⟩ := w282345 (e * I) w021286 ha hb₁ hb₂
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  have hlg := w362215 (2 ^ l)
  have hs : 2 ^ l ≤ K * 2 ^ l * w553964 (2 ^ l) := by
    calc 2 ^ l = 1 * 2 ^ l * 1 := by ring
      _ ≤ K * 2 ^ l * w553964 (2 ^ l) := by gcongr
  have hD0 : 0 < D₁ := lt_of_lt_of_le (by positivity) hD
  obtain ⟨𝓜, w243701, w447083, hbase, w677007⟩ := hc w493594 V D₁ i₀ l (K * 2 ^ l * w553964 (2 ^ l)) I (w866349 K C C' l) hD0 w649543 w021286 hs hI hα
    fun j h1 h2 => hXR V j (w070144 j h1 h2).1 (w070144 j h1 h2).2
  obtain ⟨cd, w985009, hc0⟩ := w262025 (A := 𝓜.w227138) (lt_of_le_of_lt w243701 w777486)
  let emb : ∀ k, 𝓜.w574571 k ↪ Fin (w493594.a + a + 1) := fun k =>
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by have := w447083 k; omega))
  have hM' : a * I + 1 ≤ M := by omega
  refine ⟨V, w647542 emb cd (a * I + 1) M γ, w330454, w814983, w599953, w307977 emb cd hc0, fun x => ?_, fun q h1 h2 h3 h4 => ?_,
    fun T' T y n₁ σ₁ ε Pl _ P w730013 hy hPl hn₁ hT' hσ w758293 hi₀ w948087 hc' w222996 w640588 w755667 f hf => ?_⟩
  · exact w003746 emb cd w985009 (fun k x => ⟨(hbase k).w847700 w330454 (fun r => x r.1 r.2),
      (hbase k).f670928 w330454 (fun r => x r.1 r.2)⟩) hM' x
  · have h5 : a * I + 1 ≤ l := by
      have : 2 ^ (a * I + 1) ≤ 2 ^ l := le_trans (Nat.le_mul_of_pos_right _ hγ) h1
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
    exact w637380 emb cd hbase hM' hγ h1 (by omega) (by omega) h4 h5 hs
  · have hP := w677007 T' T y n₁ σ₁ ε Pl P hy hPl hn₁ hT' hσ w758293 hi₀ w948087 (le_trans (by
      show _ + _ * (2 ^ l + 2 * (K * 2 ^ l * w553964 (2 ^ l)) + K * 2 ^ l * w553964 (2 ^ l) + 3) + _ ≤ _
      gcongr
      omega) hc') w222996 f hf
    exact w757148 emb w985009 hc0 hP rfl hγ w890232 hM' w730013 (by simpa [Fintype.card_prod] using w640588) w755667

theorem v538031 (h₁ : w499401) (h₂ : w159696) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ v752461 a e K n₀ := by
  obtain ⟨K₀, hK₀⟩ := w748540 h₂
  obtain ⟨ν, k₀, w359813⟩ := v537254 (w492865 w903956) K₀
  obtain ⟨k, hk, d, g, β, ld, hd, w687296, hβ, w760782, w962180, b, w943703, hKr, hr⟩ := hK₀ ν k₀
  obtain ⟨a, e, ha, he, hC⟩ := w359813 k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa) (by simpa) hβ
    (by simpa using w760782)
  obtain ⟨K, n₀, hK, hT⟩ := w300280 h₁ hKr hr
  exact ⟨a, e, K, n₀, ha, he, hK, w573739 hK hT hC⟩

end
end w357961.v810778
