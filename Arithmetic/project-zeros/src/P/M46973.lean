module

public import P.M44890
public import P.M23067
public import P.M16091
public import P.M53457
public import P.M45220
public import P.M48000
public import P.M72006
public import P.M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.v811615

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

private theorem w229055 {σ : Type} {P : σ → w189047} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0)
    (hP : ∀ α, (P α).v364617 m k₀ k₁) (α : σ) : (w391350 θ P α).v364617 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => ?_, fun i k => ?_, fun i k hi => ?_, fun i k w713276 => ?_⟩
  · show min (P α b k) θ ≤ min (P α a k) θ
    exact min_le_min_right θ (h1 k hab)
  · show min (P α i k) θ ≤ 1
    exact (min_le_left _ _).trans (h2 i k)
  · show min (P α i k) θ = 0
    rw [h3 i k hi]
    exact min_eq_left bot_le
  · refine h4 i k fun h0 => w713276 ?_
    show min (P α i k) θ = 0
    rw [h0]
    exact min_eq_left bot_le

private theorem w113441 {σ : Type} (P : σ → w189047) :
    w773381 2 (Sum.elim (w391350 (1 / 2) P) (w161837 (1 / 2) P)) = w394737 P := by
  funext x
  cases x <;> rfl

private theorem w256420 (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
  push_cast
  rw [Real.log_pow]

private theorem w466533 {k l : ℕ} (w794563 : k ≤ l) :
    Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log ((2 ^ l : ℕ) : ℝ) := by
  rw [w256420, w256420]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast w794563) (Real.log_nonneg (by norm_num))

private theorem w214255 {T : ℝ} {a b j : ℕ} (hT : 1 ≤ T) (w022437 : T ^ 10 ≤ (2 : ℝ) ^ j)
    (hab : a + j ≤ b) : ((2 ^ a : ℕ) : ℝ) * T ^ 4 ≤ ((2 ^ b : ℕ) : ℝ) := by
  push_cast
  have h4 : T ^ 4 ≤ T ^ 10 := pow_le_pow_right₀ hT (by norm_num)
  calc (2 : ℝ) ^ a * T ^ 4 ≤ 2 ^ a * 2 ^ j := mul_le_mul_of_nonneg_left (h4.trans w022437) (by positivity)
    _ = 2 ^ (a + j) := (pow_add 2 a j).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem w806846 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {D R o ε S S₁ w480636 : ℝ} (e j : ℕ),
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → zc ≤ Real.log ((2 ^ (e - 2 * j) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → v477383.w142918 S S₁ w480636 →
    2 * (Fintype.card σ : ℝ) * z ≤ S₁ → 10 ^ 5 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → R ≤ S₁ / 8 → D ≤ S / 10 ^ 11 →
    e * Real.log 2 + 60 * Real.log sc.T ≤ U →
    lo + (c + 30) * Real.log sc.T ≤ U - 30 * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 →
    2 * j ≤ e →
    ∀ s : v568754 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : v568754 w sc h η (w394737 P) (fun _ => 2 ^ (e - 2 * j)) (2 * D + 50 * S₁ ^ 6 * Real.log S)
          (2 * R + 5000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + w480636) (2 * o + 70 * w480636)
          (2 * ε + 4 * o₁ sc),
        s'.y = v243971 1 (fun _ => 2 ^ (e - 2 * j))
          ((w648824.w406929 (1 / 2) (fun _ : σ => 2 ^ (e - j)) s.y).smul 2) ∧
        ∀ δ : ℝ, w648824.w974681 sc (w858600 h η P) s.y lo U δ →
          w648824.w974681 sc (w858600 h η (w394737 P)) s'.y lo (U - 30 * Real.log sc.T) (2 * δ + 4 * o₁ sc) := by
  obtain ⟨c₁, hsplit⟩ := w920300.w502244.w320875
  obtain ⟨c₂, w269974⟩ := w906891
  obtain ⟨c₃, hres⟩ := w920300.w502244.w581474
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P D R o ε S S₁ w480636 e j hT hce hSup hP w100591 w134867 w922698 hcard w181890
    w560680 w977415 hS hR hD hU hlo w275866 w617200 hUT w022437 w415066 w765171 s
  rw [← w113441 P]
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w944431 : (2 : ℝ) ≤ sc.T := le_trans ((by norm_num : (2 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w494006 : ∀ c, c ≤ max c₁ (max c₂ c₃) → sc.e ≤ (sc.T ^ c)⁻¹ := fun c hc =>
    hce.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hc))
  have w088852 := w181890.w414919
  have w264695 := w181890.w890057
  have hδ1 := w181890.w458423
  have hδ2 := w181890.w922889
  have w522544 : 0 ≤ w480636 := le_trans (by positivity) hδ1
  have w702144 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w706862 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hy0 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) w702144
  have hx0 : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) w706862
  have hcz : 0 ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w132578 : (Fintype.card (σ ⊕ σ) : ℝ) = 2 * Fintype.card σ := by
    rw [Fintype.card_sum]
    push_cast
    ring
  have hσ2 : 1 ≤ Fintype.card (σ ⊕ σ) := by
    rw [Fintype.card_sum]; omega
  have hloc : ∀ c' : ℕ, c' ≤ max c₁ (max c₂ c₃) →
      lo + (c' + 30) * Real.log sc.T ≤ U - 30 * Real.log sc.T := fun c' hc' => by
    have hm := mul_le_mul_of_nonneg_right
      (show (c' : ℝ) ≤ ((max c₁ (max c₂ c₃) : ℕ) : ℝ) by exact_mod_cast hc') hL
    linarith
  have w886000 : Real.sqrt (Fintype.card (σ ⊕ σ) * z) = Real.sqrt 2 * Real.sqrt (Fintype.card σ * z) := by
    rw [w132578, mul_assoc, Real.sqrt_mul (by norm_num)]
  have w344415 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hx2 : Real.sqrt 2 * (Real.sqrt (Fintype.card σ * z) * Real.log S₁) ≤
      3 / 2 * (Real.sqrt (Fintype.card σ * z) * Real.log S₁) := mul_le_mul_of_nonneg_right w344415 hx0
  have w428800 : ∀ {k : ℕ}, k ≤ e → Real.log ((2 ^ k : ℕ) : ℝ) ≤ e * Real.log 2 := fun hk =>
    (w466533 hk).trans (le_of_eq (w256420 e))
  have w337044 : zc ≤ Real.log ((2 ^ (e - j) : ℕ) : ℝ) := w100591.trans (w466533 (by omega))
  have w985160 : zc ≤ Real.log ((2 ^ e : ℕ) : ℝ) := w100591.trans (w466533 (by omega))
  have w883588 : ∀ α : σ ⊕ σ,
      zc ≤ Real.log ((Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j)) α : ℕ) : ℝ) := by
    rintro (a | a)
    exacts [w985160, w337044]
  have w604852 : ∀ α : σ ⊕ σ,
      Real.log ((Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j)) α : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rintro (a | a)
    exacts [w428800 le_rfl, w428800 (by omega)]
  have hP' : ∀ α, (Sum.elim (w391350 (1 / 2) P) (w161837 (1 / 2) P) α).v364617 m k₀ k₁ := by
    rintro (a | a)
    exacts [w229055 _ hP a, w531379 _ hP a]
  have hκ : ∀ α i k, (2 : ℝ≥0) * Sum.elim (w391350 (1 / 2) P) (w161837 (1 / 2) P) α i k ≤ 1 := by
    rintro (a | a) i k
    · show 2 * min (P a i k) (1 / 2) ≤ 1
      calc (2 : ℝ≥0) * min (P a i k) (1 / 2) ≤ 2 * (1 / 2) := by gcongr; exact min_le_right _ _
        _ = 1 := by norm_num
    · show 2 * (P a i k - 1 / 2) ≤ 1
      have h1 : P a i k - 1 / 2 ≤ 1 / 2 := by
        rw [tsub_le_iff_right, add_halves]
        exact (hP a).2.1 i k
      calc (2 : ℝ≥0) * (P a i k - 1 / 2) ≤ 2 * (1 / 2) := by gcongr
        _ = 1 := by norm_num
  have hθ : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  obtain ⟨s₁, hy₁, hab₁⟩ := hsplit (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U) (zc := zc) (z := z) (P := P) (q := fun _ => 2 ^ e) (1 / 2)
    (fun _ => 2 ^ (e - j)) hT (w494006 c₁ (le_max_left _ _)) hSup hP (fun _ => w985160)
    (fun _ => (w428800 le_rfl).trans w134867) w922698 (by linarith) w181890 (by linarith) (by linarith)
    (by linarith) (fun _ => by linarith [w428800 (le_refl e)]) (by linarith [hloc c₁ (le_max_left _ _)]) w275866 hUT hθ
    (by norm_num) (fun _ => w214255 w857782 w022437 (by omega)) (fun _ => w337044) w617200 (by linarith) s
  obtain ⟨s₂, hy₂, hab₂⟩ := w269974 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T) (zc := zc) (z := z) (σ := σ ⊕ σ)
    (P := Sum.elim (w391350 (1 / 2) P) (w161837 (1 / 2) P))
    (q := Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j))) (2 : ℝ≥0) hT
    (w494006 c₂ (le_trans (le_max_left _ _) (le_max_right _ _))) (w332475.mono (by linarith) hSup) hP' w883588
    (fun α => (w604852 α).trans w134867) w922698 (by rw [w132578]; linarith) w181890 (by push_cast; linarith)
    (by rw [w132578]; linarith) (by push_cast; linarith) (fun α => by linarith [w604852 α])
    (by linarith [hloc c₂ (le_trans (le_max_left _ _) (le_max_right _ _))]) w275866 hσ2
    (by linarith) (by norm_num) (by norm_num) hκ s₁
  obtain ⟨s₃, w731926, w617571⟩ := hres (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T - 10 * Real.log sc.T) (zc := zc) (z := z) (σ := σ ⊕ σ)
    (P := w773381 2 (Sum.elim (w391350 (1 / 2) P) (w161837 (1 / 2) P)))
    (q := Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ (e - j))) (fun _ => 2 ^ (e - 2 * j)) hT
    (w494006 c₃ (le_trans (le_max_right _ _) (le_max_right _ _))) (w332475.mono (by linarith) hSup)
    (fun α => by rw [w113441 P]; exact w102212 hP α) w883588 (fun α => (w604852 α).trans w134867) w922698
    (by rw [w132578]; linarith) w181890 (by push_cast; linarith) (by rw [w132578]; linarith)
    (by push_cast; linarith) (fun α => by linarith [w604852 α])
    (by linarith [hloc c₃ (le_trans (le_max_right _ _) (le_max_right _ _))]) w275866 (by linarith)
    (by
      rintro (a | a)
      exacts [w214255 w857782 w022437 (by omega), w214255 w857782 w022437 (by omega)])
    (fun _ => w100591) hσ2 s₂
  obtain ⟨s₄, w962612⟩ := v568754.mono (D' := 2 * D + 50 * S₁ ^ 6 * Real.log S)
    (R' := 2 * R + 5000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + w480636) (o' := 2 * o + 70 * w480636)
    (ε' := 2 * ε + 4 * o₁ sc) (by push_cast; linarith) (by rw [w886000]; push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith) s₃
  refine ⟨s₄, ?_, fun δ hδ => ?_⟩
  · rw [w962612, w731926, hy₂, hy₁]
  · rw [w962612]
    exact w004620 (by linarith) (by push_cast; linarith) (w617571 _ (hab₂ _ (hab₁ δ hδ)))

end w920300.v468098.v811615
