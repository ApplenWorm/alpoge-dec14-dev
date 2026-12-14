module
public import P.M58418
public import P.M09036
public import P.M46242
public import P.M13199
public import P.M75580
public import P.M40427
public import P.M00998
public import P.M47067
public import P.M88122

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

open Classical in
theorem w269596 (hH : w416668 L) : ∃ w168776 : ℕ, 10 ≤ w168776 ∧ ∀ c₂ : ℕ, w168776 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
      σ = 1 →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, letI := U.lv.w536504; ∀ p (hp : p ∈ Ps),
      w741691 w J X V U.lv.w421579 s p ≤ w030227 sc g iA Θ s p := by
  obtain ⟨w168776, w754179, hG⟩ := w524491.w106777 hH
  refine ⟨w168776, w754179, fun c₂ hc₂ cF hcF => ?_⟩
  obtain ⟨w430468, hG'⟩ := hG c₂ hc₂ cF hcF
  clear hG
  obtain ⟨w949653, hN⟩ := w524491.w615508 (L := L) c₂ cF
  refine ⟨max (max w430468 w949653) 10, fun c hc => ?_⟩
  have hcg : w430468 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have w621878 : w949653 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have w450995 : 10 ≤ c := le_trans (le_max_right _ _) hc
  intro w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hC hσ U p hp
  letI := U.lv.w536504
  have w902941 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w254702 : w225675 (U.lv.Λ.v749107 U.lv.w117843) ≤ sc.T ^ 3 := by
    have h2 := hN c w621878 w sc g σ κ iA w563421 S q J Θ X V Ps s hC hσ U
    have h0 : 0 ≤ w225675 (U.lv.Λ.v749107 U.lv.w117843) := w603083 _
    by_contra hcon
    push_neg at hcon
    have : (sc.T ^ 3) ^ 2 < w225675 (U.lv.Λ.v749107 U.lv.w117843) ^ 2 := by
      have h3 : 0 ≤ sc.T ^ 3 := by positivity
      nlinarith
    nlinarith
  clear hN
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w971392 : sc.T ^ c ≤ g.β := hC.w654594.1.2.2.2.1
  have hβ : sc.T ^ 10 ≤ g.β := le_trans (pow_le_pow_right₀ w857782 w450995) w971392
  have w814361 : (0 : ℝ) < g.β := lt_of_lt_of_le (by positivity) hβ
  have w944431 : U.sc₂.T = sc.T ^ 30 := U.inner.1.2.2.2.2
  have w090455 := (w834876 (E := fun α o => (X α o, V α o))).1 hC.w405995
  have w815779 : ∀ α, w369767 (X α) := fun α => w369767.v206528 (w090455.1 α)
  have w598021 : w380137 X := w883580.w908958 w090455.2 (fun α (x : w778835 w.D (q α) × Θ α) => x.1)
  have hX : w369767 fun o α => X α o := w834876.2 ⟨w815779, w598021⟩
  obtain ⟨s', hs'⟩ : ∃ s' : κ → ℝ≥0, s' = fun α => (s α p).toNNReal := ⟨_, rfl⟩
  have w269514 : ∀ α, (s' α : ℝ) = s α p := fun α => by
    rw [hs']; exact Real.coe_toNNReal _ (hC.weights α p).1
  obtain ⟨w282358, w193930⟩ : ∃ m : ℝ≥0, m = Finset.univ.sup s' := ⟨_, rfl⟩
  have hle : ∀ α, s' α ≤ w282358 := fun α => w193930 ▸ Finset.le_sup (Finset.mem_univ α)
  obtain ⟨t, ht⟩ : ∃ t : κ → ℝ≥0, t = fun α => s' α / w282358 := ⟨_, rfl⟩
  have hst : s' = w282358 • t := by
    funext α
    rw [ht, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : w282358 = 0
    · have : s' α = 0 := le_antisymm (h0 ▸ hle α) (by positivity)
      rw [this, h0, zero_mul]
    · exact (mul_div_cancel₀ _ h0).symm
  have w038255 : ∀ α, t α ≤ 1 := fun α => by rw [ht]; exact div_le_one_of_le₀ (hle α) (by positivity)
  have w445201 : (w282358 : ℝ) ≤ g.β * sc.T := by
    have : w282358 ≤ (g.β * sc.T).toNNReal :=
      w193930 ▸ Finset.sup_le fun α _ => by rw [hs']; exact Real.toNNReal_le_toNNReal (hC.weights α p).2
    have h' := NNReal.coe_le_coe.2 this
    rwa [Real.coe_toNNReal _ (by positivity)] at h'
  have w237077 := w524491.w431080 w sc g σ κ iA w563421 S q J Θ X V Ps s hC U p
  have w974735 := w524491.w503013 w p X hX (U.lv.Λ.v749107 U.lv.w117843) s' t w282358 hst
  have w066773 := hG' c hcg w sc g σ κ iA w563421 S q J Θ X V Ps s hC hσ U p hp t w038255
  clear hG'
  have w213519 : w233149 w p U.lv.w117843 Sum.inl t = w392675 (w.A.res p.1.P) (fun α => w487558 p (X α)) t := by
    have hE : ∀ α, w487558 p (U.lv.w117843 (Sum.inl α)) = w487558 p (X α) := fun α => by rw [U.lv.w427814]; rfl
    unfold w233149
    exact congrArg (fun F => w392675 (w.A.res p.1.P) F t) (funext hE)
  rw [w213519] at w066773
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = (p.1.P : ℕ) :=
    w524491.w052788 p fun a => by
      have := (hC.w473136 p hp).1 a
      rwa [hσ, one_smul] at this
  rw [hcard] at w066773
  have w829029 : w225675 (U.lv.Λ.v749107 U.lv.w117843).w219048 ≤ sc.T ^ 3 := le_trans (w560912.w257955 (w322504.w948958.trans w.W.mass) _) w254702
  have w400209 : U.sc₂.T ^ (-10 : ℤ) ≤ ((sc.T ^ 4)⁻¹) ^ 2 := by
    rw [w944431, show ((sc.T ^ 30) ^ (-10 : ℤ)) = (sc.T ^ 300)⁻¹ by rw [zpow_neg, zpow_ofNat, ← pow_mul], inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num))
  have w076856 : 0 ≤ U.sc₂.T ^ (-10 : ℤ) := by rw [w944431]; positivity
  have hsq : √(U.sc₂.T ^ (-10 : ℤ)) ≤ (sc.T ^ 4)⁻¹ := by
    calc √(U.sc₂.T ^ (-10 : ℤ)) ≤ √(((sc.T ^ 4)⁻¹) ^ 2) := Real.sqrt_le_sqrt w400209
      _ = (sc.T ^ 4)⁻¹ := Real.sqrt_sq (by positivity)
  have w957510 : U.sc₂.T ^ (-10 : ℤ) ≤ (sc.T ^ 8)⁻¹ := by
    calc _ ≤ ((sc.T ^ 4)⁻¹) ^ 2 := w400209
      _ = (sc.T ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  have w686054 : sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) ≤ 2 * (sc.T ^ 3)⁻¹ := by
    have h1 : sc.T * √(U.sc₂.T ^ (-10 : ℤ)) ≤ (sc.T ^ 3)⁻¹ := by
      calc sc.T * √(U.sc₂.T ^ (-10 : ℤ)) ≤ sc.T * (sc.T ^ 4)⁻¹ := by gcongr
        _ = (sc.T ^ 3)⁻¹ := by field_simp
    have h2 : (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num))
    linarith
  have w719089 : 0 ≤ sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by positivity
  have hsum : (w282358 : ℝ) * ∑ α, (t α : ℝ) * Real.log ((p.1.P : ℕ) : ℝ) = ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← w269514 α, hst, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  have hs0 : (0 : ℝ) ≤ w282358 := w282358.2
  have hb : (w.v485645 p).b (U.lv.Λ.v749107 U.lv.w117843) ((w.v485645 p).v885041 (w464398 w p X s')) ≤
      ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) + g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) + 2 * sc.T ^ 3 := by
    refine w974735.trans ?_
    have hm : (w282358 : ℝ) * w530770 (w.w420401 p (U.lv.Λ.v749107 U.lv.w117843)) (w392675 (w.A.res p.1.P) (fun α => w487558 p (X α)) t) ≤
        (w282358 : ℝ) * (∑ α, (t α : ℝ) * Real.log ((p.1.P : ℕ) : ℝ) +
          (sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ))) := by
      refine mul_le_mul_of_nonneg_left ?_ hs0
      linarith [w066773]
    have w304552 : (w282358 : ℝ) * (sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ)) ≤ g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) :=
      mul_le_mul w445201 w686054 w719089 (by positivity)
    rw [mul_add, hsum] at hm
    linarith
  have w537259 : s' = fun α => (s α p).toNNReal := hs'
  rw [w537259] at hb
  have hR : w030227 sc g iA Θ s p = ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, (s α p * (3 * g.η) + 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
      g.β / sc.T := by
    simp only [w030227, mul_add, Finset.sum_add_distrib]
    ring
  have hη : 0 ≤ g.η := le_trans (by positivity) hC.eta
  have w996621 : 0 ≤ Real.log (g.β * sc.T) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ w857782) hβ) w857782)
  have w220781 : 0 ≤ ∑ α, (s α p * (3 * g.η) + 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) := by
    refine Finset.sum_nonneg fun α _ => ?_
    have := (hC.weights α p).1
    positivity
  have w740289 : g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) + 2 * (2 * sc.T ^ 3) ≤ g.β / sc.T := by
    have e1 : g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) = 2 * g.β / sc.T ^ 2 := by field_simp
    have a1 : 2 * g.β / sc.T ^ 2 ≤ g.β / (2 * sc.T) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ g.β * sc.T * (sc.T - 4) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have w911673 : (8 : ℝ) ≤ sc.T ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 6)
    have w626904 : 8 * sc.T ^ 4 ≤ sc.T ^ 10 := by
      calc 8 * sc.T ^ 4 ≤ sc.T ^ 6 * sc.T ^ 4 := mul_le_mul_of_nonneg_right w911673 (by positivity)
        _ = sc.T ^ 10 := by ring
    have a2 : 2 * (2 * sc.T ^ 3) ≤ g.β / (2 * sc.T) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have a3 : g.β / (2 * sc.T) + g.β / (2 * sc.T) = g.β / sc.T := by field_simp; ring
    rw [e1]
    linarith
  have w828013 : 0 ≤ sc.T ^ 3 := by positivity
  rw [hR]
  linarith [w237077, hb, w740289, w220781]

end w883580.Field.v690086.w993584
