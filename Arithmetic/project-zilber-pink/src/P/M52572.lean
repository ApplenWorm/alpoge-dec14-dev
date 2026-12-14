module
public import P.M67883
public import P.M12591
public import P.M25209
public import P.M65838
public import P.M42796
public import P.M44901

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w057328.w453998
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w368965 (w : w178017 L) {ι : Type} (s : Finset ι) (x : ι → w.W.M.F)
    (hx : ∀ i ∈ s, (x i).v463997 = 0) : (w381257 s x).v463997 = 0 := by
  unfold w381257
  have h0 : (0 : w.W.M.F).v463997 = 0 := (Ext.IsRat.v665726 : w.IsRat 0 0 0).mean
  have key : ∀ l : List ι, (∀ i ∈ l, (x i).v463997 = 0) → ((l.map x).foldr (· ⊞₂ ·) 0).v463997 = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      rw [w560912.w115079, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hx i (Finset.mem_toList.1 hi)

theorem w851108 (w : w178017 L) {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.v090508 (0 : w.W.M.F) R B e :=
  ⟨0, (Ext.IsRat.v665726 : w.IsRat 0 0 0).mono hR hB, by simpa using he⟩

theorem w125588 (w : w178017 L) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (ω : v052466) (hω : w.w231743 ω) {X β R₀ B₀ e₀ : ℝ} (hX : 100 ≤ X) (hβ : 1 ≤ β)
    (hR₀ : 1 ≤ R₀) (w558584 : R₀ ≤ X) (hNX : (N : ℝ) ≤ X) (w311473 : (Fintype.card w.D : ℝ) ≤ X)
    (w562137 : w.w809109 ≤ X) (he₀ : 0 < e₀) (w254653 : e₀ ≤ 1) (w352999 : e₀⁻¹ ≤ X) (hB₀ : 0 ≤ B₀)
    (w840933 : B₀ ≤ β * X ^ 8) (hΛ : β * X ^ 20 ≤ ω.Λ) (hx0 : ∀ i ∈ s, (x i).v463997 = 0)
    (hx : ∀ i ∈ s, w.v090508 (x i) R₀ B₀ e₀) :
    w.v090508 (w381257 s x) (X ^ 3) (β * X ^ 10) (20 * N * e₀) := by
  have w966046 : 0 ≤ X := by linarith
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hc1 : 1 ≤ w.w809109 := w110546.trans w.w284840
  have hc0 : 0 ≤ w.w809109 := by linarith
  set S : ℝ := N * (R₀ + 2) with w677583
  have hS0 : 0 ≤ S := by positivity
  have hS : S ≤ 2 * X ^ 2 := by
    have : S ≤ X * (X + 2) := mul_le_mul hNX (by linarith) (by linarith) w966046
    nlinarith [mul_nonneg w966046 (show 0 ≤ X - 2 by linarith)]
  have w190203 : 0 ≤ 2 * S / e₀ := by positivity
  have hq : 2 * S / e₀ ≤ X ^ 4 := by
    rw [div_eq_mul_inv]
    have : 2 * S * e₀⁻¹ ≤ (4 * X ^ 2) * X := mul_le_mul (by linarith) w352999 (by positivity) (by positivity)
    have h3 : 0 ≤ X ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) h3]
  have w859586 : Real.log (2 * S / e₀) ≤ X ^ 4 := (Real.log_le_self w190203).trans hq
  have w728137 : w.w809109 * N * S ≤ X * X * (2 * X ^ 2) :=
    mul_le_mul (mul_le_mul w562137 hNX w595136 w966046) hS hS0 (by positivity)
  have w220495 : w.w809109 * N * S * Real.log (2 * S / e₀) ≤ X * X * (2 * X ^ 2) * X ^ 4 :=
    (mul_le_mul_of_nonneg_left w859586 (by positivity)).trans
      (mul_le_mul_of_nonneg_right w728137 (by positivity))
  have hNB : (N : ℝ) * B₀ ≤ X * (β * X ^ 8) := mul_le_mul hNX w840933 hB₀ w966046
  have w274140 : X ^ 8 ≤ X ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w817308 : X ^ 9 ≤ β * X ^ 9 := le_mul_of_one_le_left (by positivity) hβ
  have w417414 : N * B₀ + w.w809109 * N * S * Real.log (2 * S / e₀) ≤ β * X ^ 10 := by
    have e1 : X * (β * X ^ 8) = β * X ^ 9 := by ring
    have e2 : X * X * (2 * X ^ 2) * X ^ 4 = 2 * X ^ 8 := by ring
    have w694113 : β * X ^ 10 = X * (β * X ^ 9) := by ring
    rw [w694113]
    rw [e1] at hNB
    rw [e2] at w220495
    have hp : 0 ≤ β * X ^ 9 := by positivity
    have w456038 := mul_le_mul_of_nonneg_right (show (99 : ℝ) ≤ X - 1 by linarith) hp
    have w475049 : 2 * X ^ 8 ≤ 99 * (β * X ^ 9) := by linarith
    nlinarith
  have hS2 : 2 * S ≤ X ^ 3 := by
    have h2 : 0 ≤ X ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) h2]
  have w360284 : (N : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ w595136 hNX 3
  have w306891 : (16 : ℝ) ≤ X ^ 4 := by
    have := le_self_pow₀ (show (1 : ℝ) ≤ X by linarith) (show 4 ≠ 0 by norm_num)
    linarith
  have w827815 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.w809109 * N * S * Real.log (2 * S / e₀))) /
      1 ^ 3 ≤ ω.Λ := by
    rw [one_pow, div_one]
    have a1 : 8 * S * N ^ 3 * (N * B₀ + w.w809109 * N * S * Real.log (2 * S / e₀)) ≤
        8 * S * N ^ 3 * (β * X ^ 10) := mul_le_mul_of_nonneg_left w417414 (by positivity)
    have a2 : 8 * S * N ^ 3 * (β * X ^ 10) ≤ 8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10) := by
      have : 8 * S * (N : ℝ) ^ 3 ≤ 8 * (2 * X ^ 2) * X ^ 3 :=
        mul_le_mul (by linarith) w360284 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have a3 : (Fintype.card w.D : ℝ) * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) ≤
        X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) := mul_le_mul_of_nonneg_right w311473 (by positivity)
    have w560602 : X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) ≤ β * X ^ 20 := by
      have w033666 : X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) = β * (16 * X ^ 16) := by ring
      have w574061 : β * X ^ 20 = β * (X ^ 4 * X ^ 16) := by ring
      rw [w033666, w574061]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w306891 (by positivity)) (by linarith)
    calc _ ≤ (Fintype.card w.D : ℝ) * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) :=
          mul_le_mul_of_nonneg_left (a1.trans a2) (by positivity)
      _ ≤ _ := a3.trans w560602
      _ ≤ _ := hΛ
  obtain ⟨h, -⟩ := w.w250156 s hs hN x (fun _ => 1) ω hω hx0 hx (fun _ _ => le_rfl) hR₀ hB₀ he₀ w254653
    one_pos w677583 w827815
  simp only [one_smul] at h
  exact w178017.v090508.mono w h hS2 w417414 le_rfl

end w883580.Field.v690086.w993584.w057328.w453998

namespace w883580.Field.v690086.w993584.w057328
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w840462 (cH c₂ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w178017 L) (sc sc₂ : w816080) (g : w566519) (cF : ℕ)
    {ι : Type} [Fintype ι] (x : ι → (L ≃ₐ[ℚ] L) → w.W.M.F), w.w451918 c sc g → w960510 w sc sc₂ g c₂ cF →
    (Fintype.card ι : ℝ) ≤ sc.T ^ 4 →
    (∀ i τ', x i τ' = 0 ∨ (w521195 (x i τ') ∧
      w.v090508 (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹)) →
    w.v090508 (w381257 Finset.univ fun i => w381257 Finset.univ fun τ' => x i τ') (sc.T ^ c) (g.β * sc.T ^ c)
      (sc.T ^ 20)⁻¹ := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 30 * cH + 30 * c₂ + 301 := ⟨_, rfl⟩
  refine ⟨60 * M, fun c hc w sc sc₂ g cF ι _ x hR hI hcard hx => ?_⟩
  set T : ℝ := sc.T with w954161
  have hT : 100 ≤ T := sc.w487912
  have w857782 : 1 ≤ T := by linarith
  have w404670 : 0 < T := by linarith
  have hc1 : 1 ≤ c := by omega
  have w944431 : sc₂.T = T ^ 30 := hI.1.2.2.2.2
  have w971392 : T ^ c ≤ g.β := hR.2.1.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ w857782).trans w971392
  have w437587 : (g.β * T) ^ c ≤ sc.ω.Λ := hR.2.1.2.2.2.2.1
  have hω : w.w231743 sc.ω := w178017.w183439.w131364 w hR.2.2.1
  have w881279 : w.w809109 ^ 10 ≤ T := hR.2.2.2
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have w375063 : 1 ≤ w.w809109 := w110546.trans w.w284840
  have w251034 : w.w809109 ≤ T := (le_self_pow₀ w375063 (by norm_num)).trans w881279
  have w958299 : (Fintype.card w.D : ℝ) ≤ T := w.w284840.trans w251034
  have w619423 : ∀ k ≤ c, g.β * T ^ k ≤ sc.ω.Λ := by
    intro k hk
    have p1 : T ^ k ≤ T ^ c := pow_le_pow_right₀ w857782 hk
    have p2 : g.β ≤ g.β ^ c := le_self_pow₀ hβ (by omega)
    calc g.β * T ^ k ≤ g.β ^ c * T ^ c := mul_le_mul p2 p1 (by positivity) (by positivity)
      _ = (g.β * T) ^ c := (mul_pow _ _ _).symm
      _ ≤ _ := w437587
  obtain ⟨X₁, w172908⟩ : ∃ X : ℝ, X = T ^ M := ⟨_, rfl⟩
  have w519416 : T ≤ X₁ := by rw [w172908]; exact le_self_pow₀ w857782 (by omega)
  have hX₁ : 100 ≤ X₁ := hT.trans w519416
  have w711279 : ∀ k ≤ M, T ^ k ≤ X₁ := fun k hk => w172908 ▸ pow_le_pow_right₀ w857782 hk
  have w900837 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [w.v462080, ← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_eq_fintype_card]
  obtain ⟨N₁, hN₁⟩ : ∃ N : ℕ, N = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  have w382269 : (N₁ : ℝ) ≤ T := by rw [hN₁, w900837]; exact w958299
  have w667448 : 1 ≤ N₁ := by rw [hN₁]; exact Fintype.card_pos
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 30 * (c₂ + 10) := ⟨_, rfl⟩
  have w248201 : (sc₂.T ^ (c₂ + 10))⁻¹ = (T ^ K)⁻¹ := by rw [w944431, ← pow_mul, hK]
  have hTK : (1 : ℝ) ≤ T ^ K := one_le_pow₀ w857782
  have he₀ : 0 < (sc₂.T ^ (c₂ + 10))⁻¹ := by rw [w248201]; positivity
  have w254653 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 := by rw [w248201]; exact inv_le_one_of_one_le₀ hTK
  have w352999 : ((sc₂.T ^ (c₂ + 10))⁻¹)⁻¹ ≤ X₁ := by rw [w248201, inv_inv]; exact w711279 K (by omega)
  have w888292 : sc₂.T ^ cH = T ^ (30 * cH) := by rw [w944431, ← pow_mul]
  have hR₀ : 1 ≤ sc₂.T ^ cH := by rw [w888292]; exact one_le_pow₀ w857782
  have w558584 : sc₂.T ^ cH ≤ X₁ := by rw [w888292]; exact w711279 _ (by omega)
  have w840933 : g.β * sc₂.T ^ cH ≤ g.β * X₁ ^ 8 :=
    mul_le_mul_of_nonneg_left (w558584.trans (le_self_pow₀ (by linarith) (by norm_num))) (by linarith)
  have w424689 : g.β * X₁ ^ 20 ≤ sc.ω.Λ := by rw [w172908, ← pow_mul]; exact w619423 _ (by omega)
  have w513282 : 0 ≤ g.β * sc₂.T ^ cH := mul_nonneg (by linarith) (by linarith)
  have w660186 : ∀ i, w.v090508 (w381257 Finset.univ fun τ' => x i τ') (X₁ ^ 3) (g.β * X₁ ^ 10)
      (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹) ∧ (w381257 Finset.univ fun τ' => x i τ').v463997 = 0 := by
    intro i
    have hm : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x i τ').v463997 = 0 := by
      intro τ' _
      rcases hx i τ' with h0 | ⟨hN, -⟩
      · rw [h0]; exact (Ext.IsRat.v665726 : w.IsRat 0 0 0).mean
      · exact w842465 hN
    have ha : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        w.v090508 (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹ := by
      intro τ' _
      rcases hx i τ' with h0 | ⟨-, h⟩
      · rw [h0]; exact w453998.w851108 w (by linarith) w513282 he₀.le
      · exact h
    exact ⟨w453998.w125588 w Finset.univ (N := N₁) (Finset.card_univ.trans hN₁.symm).le w667448 (fun τ' => x i τ') sc.ω hω
      hX₁ hβ hR₀ w558584 (w382269.trans w519416) (w958299.trans w519416) (w251034.trans w519416) he₀ w254653 w352999 w513282 w840933 w424689 hm ha,
      w453998.w368965 w _ _ hm⟩
  obtain ⟨X₂, w017075⟩ : ∃ X : ℝ, X = X₁ ^ 3 := ⟨_, rfl⟩
  have w213584 : 1 ≤ X₁ := by linarith
  have w980901 : X₁ ≤ X₂ := by rw [w017075]; exact le_self_pow₀ w213584 (by norm_num)
  have hX₂ : 100 ≤ X₂ := hX₁.trans w980901
  have w216197 : X₂ = T ^ (M * 3) := by rw [w017075, w172908, ← pow_mul]
  obtain ⟨N₂, w677558⟩ : ∃ N : ℕ, N = Fintype.card ι + 1 := ⟨_, rfl⟩
  have w240856 : (N₂ : ℝ) ≤ 2 * T ^ 4 := by
    rw [w677558]; push_cast
    have : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ w857782
    linarith
  have w537508 : (N₂ : ℝ) ≤ X₂ := by
    have p1 : 2 * T ^ 4 ≤ T * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have p2 : T * T ^ 4 = T ^ 5 := by ring
    have w042049 : T ^ 5 ≤ T ^ (M * 3) := pow_le_pow_right₀ w857782 (by omega)
    rw [w216197]; linarith
  have w546219 : 1 ≤ X₁ ^ 3 := one_le_pow₀ w213584
  have w739633 : (1 : ℝ) ≤ 20 * N₁ := by
    have : (1 : ℝ) ≤ N₁ := by exact_mod_cast w667448
    linarith
  have w856139 : 0 < 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ := by positivity
  have w368807 : 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 := by
    rw [w248201]
    have p1 : (20 : ℝ) * N₁ ≤ T ^ 2 := by nlinarith
    have p2 : T ^ 2 ≤ T ^ K := pow_le_pow_right₀ w857782 (by omega)
    have w042049 : (0 : ℝ) < T ^ K := by positivity
    rw [← div_eq_mul_inv, div_le_one w042049]
    linarith
  have w498618 : (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹)⁻¹ ≤ X₂ := by
    have p1 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ := le_mul_of_one_le_left he₀.le w739633
    exact ((inv_anti₀ he₀ p1).trans w352999).trans w980901
  have w166793 : 0 ≤ g.β * X₁ ^ 10 := mul_nonneg (by linarith) (by positivity)
  have w183909 : g.β * X₁ ^ 10 ≤ g.β * X₂ ^ 8 := by
    rw [w017075, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w213584 (by norm_num)) (by linarith)
  have w760597 : g.β * X₂ ^ 20 ≤ sc.ω.Λ := by rw [w216197, ← pow_mul]; exact w619423 _ (by omega)
  have hout := w453998.w125588 w Finset.univ (N := N₂) (by rw [Finset.card_univ]; omega) (by omega)
    (fun i => w381257 Finset.univ fun τ' => x i τ') sc.ω hω hX₂ hβ w546219 w017075.ge w537508
    (w958299.trans (w519416.trans w980901)) (w251034.trans (w519416.trans w980901)) w856139 w368807 w498618 w166793 w183909 w760597
    (fun i _ => (w660186 i).2) (fun i _ => (w660186 i).1)
  have w753572 : X₂ ^ 3 ≤ T ^ c := by rw [w216197, ← pow_mul]; exact pow_le_pow_right₀ w857782 (by omega)
  have w788521 : g.β * X₂ ^ 10 ≤ g.β * T ^ c := by
    rw [w216197, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by omega)) (by linarith)
  have hA : 400 * (N₂ : ℝ) * N₁ * T ^ 20 ≤ T ^ K := by
    have p1 : (N₂ : ℝ) * N₁ ≤ 2 * T ^ 4 * T := mul_le_mul w240856 w382269 (by positivity) (by positivity)
    have p2 : (800 : ℝ) ≤ T ^ 2 := by nlinarith
    have w042049 : T ^ 27 ≤ T ^ K := pow_le_pow_right₀ w857782 (by omega)
    calc 400 * (N₂ : ℝ) * N₁ * T ^ 20 = 400 * ((N₂ : ℝ) * N₁) * T ^ 20 := by ring
      _ ≤ 400 * (2 * T ^ 4 * T) * T ^ 20 := by gcongr
      _ = 800 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := by gcongr
      _ = T ^ 27 := by ring
      _ ≤ T ^ K := w042049
  have w686054 : 20 * (N₂ : ℝ) * (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹) ≤ (T ^ 20)⁻¹ := by
    rw [w248201, show 20 * (N₂ : ℝ) * (20 * N₁ * (T ^ K)⁻¹) = 400 * N₂ * N₁ / T ^ K by ring, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact w178017.v090508.mono w hout w753572 w788521 w686054

end w883580.Field.v690086.w993584.w057328
