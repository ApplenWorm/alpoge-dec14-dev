module
public import P.M05827
public import P.M59553
public import P.M74842
public import P.M98304
public import P.M79685
public import P.M02685
public import P.M81030
public import P.M03723

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w771498
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w665743

structure w369613 (c₂ : ℝ) (c : ℕ) (Θ : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U δ zc : ℝ) : Prop where
  w076532 : 10 ^ 9 ≤ Θ
  w206267 : m ≤ sc.n
  w247121 : w875043 η f
  w079639 : ∀ ℓ k, f ℓ k ≤ m
  w174030 : ∀ s ≤ m, e s ≤ e' s
  w265309 : e' 0 = e 0
  w919198 : Θ ^ c₂ ≤ 2 ^ G
  w938749 : ∀ s < m, e s + G + 1 ≤ e (s + 1)
  floor : (m + 1) * Real.log 5 + c * Real.log sc.T ≤ ((e 0 : ℝ) - 1) * Real.log 2
  w938900 : ∀ s ≤ m, (m : ℝ) ^ 2 * e' s ≤ Θ
  w462804 : ρ ≤ Θ
  w261260 : 0 ≤ E
  w435526 : E ≤ Θ
  w421817 : ε ≤ Θ ^ (-c₂)
  w690389 : 0 ≤ o
  w301840 : o ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2
  w741525 : ∀ s ≤ m, Real.log (2 ^ e' s) ≤ sc.T ^ (1 / 2000 : ℝ)
  w686269 : ∀ s ≤ m, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (2 ^ e s)
  w406919 : 2 * sc.n * Real.log sc.Y + c * Real.log sc.T ≤ lo
  lo_le : lo ≤ 3 * Θ
  w185369 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)
  w832733 : 0 ≤ δ
  w883062 : 2 * sc.T ^ (1 / 2000 : ℝ) + Θ ^ 3 ≤ U
  w407971 : 0 ≤ zc
  w350735 : zc ≤ lo
  w746093 : w332475 w sc h η m 0 (w355499 η) lo (U + 30 * Real.log sc.T) zc
  env : w579524 c Θ sc h η (Fintype.card Λ * (m + 1))
  w219237 : (Fintype.card Λ * (m + 1) : ℝ) * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ)

def w216018 (Θ : ℝ) : ℝ≥0 := (Θ ^ (-(10 : ℝ))).toNNReal
def w320304 (w809109 : ℕ) (Θ : ℝ) : ℕ := ⌈(Θ ^ 4) ^ w809109 * Θ ^ 20⌉₊
def w171419 (h Θ : ℝ) : ℝ := 2 * h * Θ ^ 10
def v924429 (w809109 : ℕ) (h Θ : ℝ) : ℝ≥0 := (w171419 h Θ / w320304 w809109 Θ).toNNReal
def w858513 (k : ℕ) : Fin k → ℤ := fun v => (v : ℤ) + 1
def w494796 (sc : w816080) (G k : ℕ) : ℝ := min (2 ^ G / (2 * k)) sc.T
def w325261 (J : ℝ) : ℝ := Real.sqrt (10 * Real.log J / J)

structure w505321 (w809109 w229224 cS : ℕ) (c₁ Θ : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U zc : ℝ) (L : List ℕ) : Prop where
  w084270 : w595523 w809109 (Θ ^ 4) w sc h η m f (w216018 Θ) (w858513 (w320304 w809109 Θ)) (w320304 w809109 Θ) (w494796 sc G (w320304 w809109 Θ))
    (w325261 (w494796 sc G (w320304 w809109 Θ))) (w171419 h Θ) (v924429 w809109 h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4)
  w136271 : w050564 w229224 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4)
  hG : 2 * (w320304 w809109 Θ : ℝ) * w494796 sc G (w320304 w809109 Θ) ≤ 2 ^ G
  w312673 : 0 ≤ h
  w890138 : 0 < η
  w265309 : 1 ≤ e 0
  w654594 : ∀ α ≤ m, ((e 0 : ℝ) - 1) + 1 ≤ e α ∧ (e' α : ℝ) + 2 ≤ Θ + 2
  w226739 : 1 / 2 + 2 * L.sum * (w216018 Θ : ℝ) ≤ 1
  w307285 : ((1 - 2 * L.sum * w216018 Θ : ℝ≥0) : ℝ) = 1 - 2 * L.sum * (w216018 Θ : ℝ)
  w916412 : w330231 h η m f e E + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), w807021 η m f s * ((e' s : ℝ) - e s) +
      w807021 η m f m) + L.sum * w713965 w809109 sc h η (Fintype.card (Λ × Fin (m + 1))) (w320304 w809109 Θ) (Θ ^ 4) (w171419 h Θ)
      (Θ ^ (-c₁) / 4) (w325261 (w494796 sc G (w320304 w809109 Θ))) (v924429 w809109 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10
  w129118 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4
  w910680 : o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (v924429 w809109 h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹) ≤
    o + sc.T⁻¹ / 4
  w990353 : ε + L.sum * ((Θ ^ 4) ^ w809109 * (Real.sqrt (w325261 (w494796 sc G (w320304 w809109 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
    L.length * o₁ sc ≤ Θ ^ (-c₁) / 4
  w311306 : (Θ + 2) * Real.log 2 + (Real.log (w320304 w809109 Θ) + (70 + w809109) * Real.log sc.T + 20 * Θ ^ 4) +
    (lo + (w229224 + 30) * Real.log sc.T) + (L.sum * (Real.log (w320304 w809109 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U
  w285291 : 0 ≤ w330231 h η m f e E
  w429411 : 0 ≤ w713965 w809109 sc h η (Fintype.card (Λ × Fin (m + 1))) (w320304 w809109 Θ) (Θ ^ 4) (w171419 h Θ) (Θ ^ (-c₁) / 4)
      (w325261 (w494796 sc G (w320304 w809109 Θ))) (v924429 w809109 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ∧
    0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ∧ 0 ≤ (sc.T ^ 2)⁻¹ ∧
    0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (v924429 w809109 h Θ : ℝ) ∧ 0 ≤ 2 * (sc.T ^ 2)⁻¹ ∧
    0 ≤ (Θ ^ 4) ^ w809109 * (Real.sqrt (w325261 (w494796 sc G (w320304 w809109 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc ∧ 0 ≤ o₁ sc ∧
    0 ≤ Real.log (w320304 w809109 Θ) + 50 * Real.log sc.T ∧ 0 ≤ 10 * Real.log sc.T ∧
    0 ≤ Real.log (w320304 w809109 Θ) + (70 + w809109) * Real.log sc.T + 20 * Θ ^ 4 ∧ 0 ≤ lo + (w229224 + 30) * Real.log sc.T
  w289699 : ∀ α, (w323308 m f α).v364617 m 0 (w355499 η)
  w052744 : ∀ α, (w773381 (1 - 2 * L.sum * w216018 Θ : ℝ≥0) (w323308 m f) α).v364617 m 0 (w355499 η)
  w550998 : ∀ s ≤ m, zc ≤ Real.log (2 ^ e' s)
  w555943 : ∀ s ≤ m, Real.log (2 ^ e' s) ≤ (Θ + 2) * Real.log 2 + 1
  w166199 : ∀ s ≤ m, Real.log (2 ^ e' s) + 30 * Real.log sc.T ≤
    U - (L.sum * (Real.log (w320304 w809109 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))
  w977899 : lo + (cS + 30) * Real.log sc.T ≤
    U - (L.sum * (Real.log (w320304 w809109 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))
  w696228 : w330231 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), w807021 η m f s * ((e' s : ℝ) - e s) +
      L.sum * w713965 w809109 sc h η (Fintype.card (Λ × Fin (m + 1))) (w320304 w809109 Θ) (Θ ^ 4) (w171419 h Θ) (Θ ^ (-c₁) / 4)
        (w325261 (w494796 sc G (w320304 w809109 Θ))) (v924429 w809109 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10
  w263792 : ∀ κ : ℝ≥0, (κ : ℝ) * (1 - 2 * L.sum * w216018 Θ) = 1 →
    (κ : ℝ) ≤ sc.T ^ 2 ∧ 1 ≤ (κ : ℝ) ∧ sc.e ≤ (sc.T ^ cS)⁻¹ ∧
    (κ * (w330231 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), w807021 η m f s * ((e' s : ℝ) - e s) +
      L.sum * w713965 w809109 sc h η (Fintype.card (Λ × Fin (m + 1))) (w320304 w809109 Θ) (Θ ^ 4) (w171419 h Θ) (Θ ^ (-c₁) / 4)
        (w325261 (w494796 sc G (w320304 w809109 Θ))) (v924429 w809109 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3))) + (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ≤
      w330231 h η m f e' (E + 1 / Θ)) ∧
    (κ * (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹) + (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ∧
    (κ * (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (v924429 w809109 h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹)) +
      (sc.T ^ 2)⁻¹ ≤ 2 * o + sc.T⁻¹) ∧
    (κ * (ε + L.sum * ((Θ ^ 4) ^ w809109 * (Real.sqrt (w325261 (w494796 sc G (w320304 w809109 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
      L.length * o₁ sc) + o₁ sc ≤ Θ ^ (-c₁)) ∧
    (U - Θ ^ 3 ≤ U - (L.sum * (Real.log (w320304 w809109 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) -
      10 * Real.log sc.T) ∧
    ∀ δ : ℝ, 0 ≤ δ → κ * (δ + L.sum * (100 * (o + sc.T⁻¹ / 4) + 5 * o₁ sc + 100 / (v924429 w809109 h Θ : ℝ) +
      Θ ^ 4 * Real.sqrt η) + L.length * o₁ sc) + o₁ sc ≤ 2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η)

theorem w855312 (w809109 w229224 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * w809109 + 20 : ℝ) ≤ c₁) : ∃ (c₂ : ℝ) (c : ℕ), ∀ {Θ : ℝ} {w : w178017} {sc : w816080} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ},
    1 ≤ m → w369613 c₂ c Θ w sc h η m f e e' G E ρ o ε lo U δ zc → (∀ S ∈ L, 1 ≤ S ∧ S ≤ m) →
    L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) →
    w505321 w809109 w229224 cS c₁ Θ w sc h η m f e e' G E ρ o ε lo U zc L := by
  refine ⟨(w361931.w944859 w809109 w229224 cS c₁ : ℝ), w361931.w944859 w809109 w229224 cS c₁, ?_⟩
  intro Θ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc L hm H hL hN
  have H' : w361931.w369613 (w361931.w944859 w809109 w229224 cS c₁ : ℝ) (w361931.w944859 w809109 w229224 cS c₁) Θ w sc h η m f e e' G
      E ρ o ε lo U δ zc :=
    ⟨w369613.w076532 H, w369613.w206267 H, w369613.w247121 H, w369613.w079639 H, w369613.w174030 H,
      w369613.w265309 H, w369613.w919198 H, w369613.w938749 H, w369613.floor H, w369613.w938900 H,
      w369613.w462804 H, w369613.w261260 H, w369613.w435526 H, w369613.w421817 H, w369613.w690389 H,
      w369613.w301840 H, w369613.w741525 H, w369613.w686269 H, w369613.w406919 H, w369613.lo_le H,
      w369613.w185369 H, w369613.w832733 H, w369613.w883062 H, w369613.w407971 H, w369613.w350735 H,
      w369613.w746093 H, w369613.env H, w369613.w219237 H⟩
  have hc : 10 ^ 6 * (w809109 + w229224 + cS + ⌈c₁⌉₊ + 1) ≤ w361931.w944859 w809109 w229224 cS c₁ := le_rfl
  have hc' : 10 ^ 6 * (w809109 + 1) ≤ w361931.w944859 w809109 w229224 cS c₁ :=
    le_trans (Nat.mul_le_mul_left (10 ^ 6) (by omega)) hc
  have F := w361931.w014216 w809109 _ hc' hm H' hL hN
  obtain ⟨hG, hD, hR, hO, hE, hU, hD0, hK, hD1, w908310, w274091⟩ :=
    w361931.w096514 w809109 w229224 cS c₁ hc₁ _ hc hm H' hL hN F
  obtain ⟨w966771, w053091⟩ := w361931.w480500 w809109 w229224 cS c₁ hc₁ _ hc hm H' hL hN F
  have w269974 := w361931.w398262 w809109 w229224 cS c₁ hc₁ _ hc hm H' hL hN F
  have w857782 : (1 : ℝ) ≤ sc.T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans F.w487912
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w428898 : (8 : ℝ) ≤ Θ := le_trans (by norm_num) F.w076532
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w203211 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hθ : (w216018 Θ : ℝ) = (Θ ^ 10)⁻¹ := by
    unfold w216018
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg w423507.le _), Real.rpow_neg w423507.le,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have w210513 : 8 * Θ ≤ Θ ^ 10 := by
    have w004267 : 8 ≤ Θ ^ 9 := w428898.trans (le_self_pow₀ (by linarith) (by norm_num))
    calc 8 * Θ ≤ Θ ^ 9 * Θ := mul_le_mul_of_nonneg_right w004267 w423507.le
      _ = Θ ^ 10 := by ring
  have w840813 : 2 * (L.sum : ℝ) * (w216018 Θ : ℝ) ≤ 1 / 2 := by
    rw [hθ, ← div_eq_mul_inv, div_le_iff₀ (pow_pos w423507 10)]
    linarith [F.w880545]
  have hcoe : ((2 * (L.sum : ℝ≥0) * w216018 Θ : ℝ≥0) : ℝ) = 2 * (L.sum : ℝ) * (w216018 Θ : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  have hle : 2 * (L.sum : ℝ≥0) * w216018 Θ ≤ 1 := by
    rw [← NNReal.coe_le_coe, hcoe, NNReal.coe_one]
    linarith
  have w313712 : w773381 (1 : ℝ≥0) (w323308 m f) = w323308 m f := by
    funext β j k
    simp [w773381]
  refine
    { w084270 := w966771
      w136271 := w053091
      hG := hG
      w312673 := ?_
      w890138 := F.w890138
      w265309 := F.w820742
      w654594 := ?_
      w226739 := by linarith
      w307285 := by rw [NNReal.coe_sub hle, hcoe, NNReal.coe_one]
      w916412 := hD
      w129118 := hR
      w910680 := hO
      w990353 := hE
      w311306 := hU
      w285291 := hD0
      w429411 := hK
      w289699 := fun α => by
        simpa [w313712] using w959246.w020871 F.w890138 (A := 1) le_rfl H.w247121 H.w079639 α
      w052744 := fun α => w959246.w020871 F.w890138 tsub_le_self H.w247121 H.w079639 α
      w550998 := ?_
      w555943 := ?_
      w166199 := w908310
      w977899 := w274091
      w696228 := hD1
      w263792 := w269974 }
  · have h0 := F.T_pow 0 (Nat.zero_le _)
    rw [pow_zero] at h0
    linarith
  · intro α hα
    have h1 : (e 0 : ℝ) ≤ e α := by exact_mod_cast (F.w318824 α hα).1
    have h2 := F.w938900 α hα
    constructor
    · linarith
    · linarith
  · intro s hs
    have h1 := H.w686269 s hs
    have h2 : Real.log (2 ^ e s) ≤ Real.log (2 ^ e' s) :=
      Real.log_le_log (by positivity) (pow_le_pow_right₀ (by norm_num) (F.w318824 s hs).2)
    have h3 : 0 ≤ (w361931.w944859 w809109 w229224 cS c₁ : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) w154330
    linarith
  · intro s hs
    rw [Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_right (F.w938900 s hs) w203211.le
    linarith

end w920300.w771498
