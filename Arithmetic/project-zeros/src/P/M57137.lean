module
public import P.M24467
public import P.M14048
public import P.M63372
public import P.M89178
public import P.M34272
public import P.M04360

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w495863

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.w556070

private def w372270 : v617641 → ℕ
  | none => 4
  | some _ => 3

private theorem w483973 (v : v617641) : w364621 v = (w372270 v : ℝ≥0) := by
  cases v <;> simp [w364621, w372270]

private theorem w956413 (v : v617641) : ((w364621 v : ℝ≥0) : ℝ) ≤ 4 := by
  cases v <;> norm_num [w364621]

private theorem w514163 (v : v617641) : w372270 v ≤ 4 := by
  cases v <;> simp [w372270]

private theorem w004012 (ρ : v617641 → ℕ) :
    w218967 (fun v => (ρ v : ℝ≥0)) = ((∑ i : Fin 3, w372270 (w071925 i) * ρ (w071925 i) : ℕ) : ℝ≥0) := by
  simp only [w218967, w483973]
  push_cast
  rfl

private theorem v247274 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] (c : ℝ≥0) (F : ∀ α, w889322 w (Γ α)) :
    w889322.smul c (w889322.v361912 F) = w889322.v361912 fun α => w889322.smul c (F α) := by
  apply w920300.v193216.w467935.w547256
  funext X
  show c • w381257 Finset.univ (fun α => (F α).Y fun o => X o α) =
    w381257 Finset.univ (fun α => c • (F α).Y fun o => X o α)
  unfold w381257
  generalize (Finset.univ : Finset σ).toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, w903466.w658576, ih]

private theorem w241529 {sc : w816080} {g : w566519} {c : ℕ} (hR : w111917 c sc g) {ϖ : ℝ≥0} {i₀ : ℕ}
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) : 0 < (ϖ : ℝ) ∧ (ϖ : ℝ)⁻¹ ≤ 3 * (sc.T ^ 8)⁻¹ := by
  have w665466 : g.β⁻¹ ≤ sc.τ := hR.1.2
  have hβ := g.w751549
  have hη := g.w890138
  have w354342 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have he0 := sc.w126749
  have w845218 : 0 < (ϖ : ℝ) := by rw [hϖ]; positivity
  refine ⟨w845218, ?_⟩
  have hτ : sc.τ ≤ (sc.T ^ 8)⁻¹ := by
    have h1 := sc.w840497
    have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right sc.w174030 w404670.le
    have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
    have h4 : (1 / sc.T / sc.T) ^ 4 = (sc.T ^ 8)⁻¹ := by field_simp
    linarith
  have w004160 : g.β⁻¹ ≤ (sc.T ^ 8)⁻¹ := w665466.trans hτ
  have w263270 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hϖ]; nlinarith
  have h5 : (ϖ : ℝ)⁻¹ ≤ (2 / 5 * g.β)⁻¹ := inv_anti₀ (by positivity) w263270
  have w911673 : (2 / 5 * g.β)⁻¹ = 5 / 2 * g.β⁻¹ := by field_simp
  have h7 : (0 : ℝ) ≤ (sc.T ^ 8)⁻¹ := by positivity
  linarith

private theorem w544415 (sc : w816080) :
    0 ≤ w648824.v670591 sc 6 ∧ w648824.v670591 sc 6 ≤ w648824.v670591 sc 7 ∧ sc.T⁻¹ ≤ w648824.v670591 sc 7 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  refine ⟨by unfold w648824.v670591; positivity, ?_, ?_⟩
  · unfold w648824.v670591
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num
  · unfold w648824.v670591
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num

private theorem w785592 {T Θ M Gc S ϖ δ' o o₁ w727708 w586233 : ℝ} (hT : 100 ≤ T) (w423507 : 0 ≤ Θ) (w671688 : Θ ≤ T)
    (hM : 1 ≤ M) (w121071 : Gc ≤ M) (w736210 : 0 ≤ Gc) (w232560 : Gc ≤ T) (hS0 : 0 ≤ S) (hS : S ≤ 12 * Θ)
    (hϖ : 0 < ϖ) (w131113 : ϖ⁻¹ ≤ 3 * (T ^ 8)⁻¹) (w472162 : 0 ≤ δ') (ho : 0 ≤ o) (ho₁ : o₁ = 8 * Θ * (T ^ 10)⁻¹)
    (w439291 : 0 ≤ w727708) (w710631 : w727708 ≤ w586233) (w122025 : T⁻¹ ≤ w586233) :
    3 * (4 * (δ' * √M) + 20 * (o + Gc * o₁) + 100 / ϖ) +
        2 * (3 * ((2 * o₁ + 22 / ϖ) * Gc) + √(Gc * (3 * (10 * (1 + S) * o₁ + 100 * (1 + S) / ϖ) + w727708) ^ 2)) ≤
      100 * (δ' + o + w586233) * √M := by
  have w404670 : 0 < T := by linarith
  have w933533 : T * T⁻¹ = 1 := mul_inv_cancel₀ w404670.ne'
  set v := T⁻¹ with w573381
  have w961853 : 0 < v := inv_pos.mpr w404670
  have hv1 : v ≤ 1 / 100 := by
    rw [w573381, inv_le_comm₀ w404670 (by norm_num)]
    norm_num
    linarith
  rw [← inv_pow] at w131113 ho₁
  rw [← w573381] at w131113 ho₁
  set q := ϖ⁻¹ with hq
  have w190203 : 0 < q := inv_pos.mpr hϖ
  simp only [div_eq_mul_inv]
  rw [← hq]
  have w787560 : 0 ≤ o₁ := by
    rw [ho₁]
    exact mul_nonneg (mul_nonneg (by norm_num) w423507) (pow_nonneg w961853.le _)
  have w572637 : o₁ ≤ 8 * v ^ 9 := by
    rw [ho₁]
    have h1 : Θ * v ^ 10 ≤ T * v ^ 10 := mul_le_mul_of_nonneg_right w671688 (pow_nonneg w961853.le _)
    have h2 : T * v ^ 10 = v ^ 9 := by linear_combination v ^ 9 * w933533
    have h3 : 8 * Θ * v ^ 10 = 8 * (Θ * v ^ 10) := by ring
    rw [h3]
    linarith
  have w039175 : Gc * o₁ ≤ 8 * v ^ 8 := by
    have h1 : Gc * o₁ ≤ T * (8 * v ^ 9) := mul_le_mul w232560 w572637 w787560 (by linarith)
    have h2 : T * (8 * v ^ 9) = 8 * v ^ 8 := by linear_combination 8 * v ^ 8 * w933533
    linarith
  have w305340 : Gc * q ≤ 3 * v ^ 7 := by
    have h1 : Gc * q ≤ T * (3 * v ^ 8) := mul_le_mul w232560 w131113 w190203.le (by linarith)
    have h2 : T * (3 * v ^ 8) = 3 * v ^ 7 := by linear_combination 3 * v ^ 7 * w933533
    linarith
  have w575649 : 1 + S ≤ 13 * T := by linarith
  have w639091 : 0 ≤ 1 + S := by linarith
  have hSo : (1 + S) * o₁ ≤ 104 * v ^ 8 := by
    have h1 : (1 + S) * o₁ ≤ (13 * T) * (8 * v ^ 9) := mul_le_mul w575649 w572637 w787560 (by linarith)
    have h2 : (13 * T) * (8 * v ^ 9) = 104 * v ^ 8 := by linear_combination 104 * v ^ 8 * w933533
    linarith
  have w641307 : (1 + S) * q ≤ 39 * v ^ 7 := by
    have h1 : (1 + S) * q ≤ (13 * T) * (3 * v ^ 8) := mul_le_mul w575649 w131113 w190203.le (by linarith)
    have h2 : (13 * T) * (3 * v ^ 8) = 39 * v ^ 7 := by linear_combination 39 * v ^ 7 * w933533
    linarith
  have w393719 : v ^ 8 ≤ v ^ 7 := pow_le_pow_of_le_one w961853.le (by linarith) (by norm_num)
  have w530462 : 0 ≤ v ^ 7 := pow_nonneg w961853.le _
  set X := 3 * (10 * (1 + S) * o₁ + 100 * (1 + S) * q) + w727708 with hX
  have hXe : X = 30 * ((1 + S) * o₁) + 300 * ((1 + S) * q) + w727708 := by rw [hX]; ring
  have w966046 : 0 ≤ X := by
    rw [hXe]
    have := mul_nonneg w639091 w787560
    have := mul_nonneg w639091 w190203.le
    linarith
  have w755456 : X ≤ 15000 * v ^ 7 + w586233 := by
    rw [hXe]
    linarith
  have hsG : √(Gc * X ^ 2) = √Gc * X := by
    rw [Real.sqrt_mul w736210, Real.sqrt_sq w966046]
  rw [hsG]
  have w630804 : 1 ≤ √M := Real.one_le_sqrt.mpr hM
  have w619474 : √Gc ≤ √M := Real.sqrt_le_sqrt w121071
  have w456038 : √Gc * X ≤ √M * (15000 * v ^ 7 + w586233) :=
    mul_le_mul w619474 w755456 w966046 (by linarith)
  have k1' : √Gc * X ≤ 15000 * (v ^ 7 * √M) + w586233 * √M := by
    have : √M * (15000 * v ^ 7 + w586233) = 15000 * (v ^ 7 * √M) + w586233 * √M := by ring
    linarith
  have w626395 : v ^ 6 ≤ (1 / 100) ^ 6 := pow_le_pow_left₀ w961853.le hv1 6
  have w121118 : 32000 * v ^ 7 ≤ v := by
    have e1 : 32000 * v ^ 7 = v * (32000 * v ^ 6) := by ring
    have e2 : 32000 * v ^ 6 ≤ 1 := by norm_num at w626395 ⊢; linarith
    rw [e1]
    calc v * (32000 * v ^ 6) ≤ v * 1 := mul_le_mul_of_nonneg_left e2 w961853.le
      _ = v := mul_one v
  have w631381 : 0 ≤ √M := by linarith
  have w475049 : o ≤ o * √M := le_mul_of_one_le_right ho w630804
  have w303567 : v ^ 7 ≤ v ^ 7 * √M := le_mul_of_one_le_right w530462 w630804
  have w824431 : 32000 * (v ^ 7 * √M) ≤ w586233 * √M := by
    have : 32000 * (v ^ 7 * √M) = (32000 * v ^ 7) * √M := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (w121118.trans w122025) w631381
  have w353047 : 0 ≤ δ' * √M := mul_nonneg w472162 w631381
  have w629055 : 0 ≤ w586233 * √M := mul_nonneg (le_trans w961853.le w122025) w631381
  have w839076 : 0 ≤ o * √M := mul_nonneg ho w631381
  have eL : 3 * (4 * (δ' * √M) + 20 * (o + Gc * o₁) + 100 * q) +
      2 * (3 * ((2 * o₁ + 22 * q) * Gc) + √Gc * X) =
      12 * (δ' * √M) + 60 * o + 72 * (Gc * o₁) + 300 * q + 132 * (Gc * q) + 2 * (√Gc * X) := by ring
  have w316332 : 100 * (δ' + o + w586233) * √M = 100 * (δ' * √M) + 100 * (o * √M) + 100 * (w586233 * √M) := by ring
  rw [eL, w316332]
  linarith

theorem w714217 : ∀ c₀ ce : ℕ, ∃ C₁ : ℕ, ∀ (C c : ℕ), 8 ≤ C → 1 ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T →
    (sc.T ^ ce)⁻¹ ≤ sc.e →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → w648824.w841544 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ), kl ≤ i₀ → i₀ + w202795 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → w202795 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), 𝓔.Nonempty → Function.Injective (w877402 𝓔 N) →
      (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      v477383.w623087 (w954675 (w := w) 𝓔 N ϖ R) (v477383.w062687 (5 * m : ℝ≥0) id (w204465 𝓔 N ϖ R)) (w648824.v670591 sc 6) →
      v477383.v974137 (w204465 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (w648824.v670591 sc 7) →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : w049437 G κ m → ℕ) [∀ α, NeZero (q α)]
    (x : v617641 → w889322 w (∀ α, ZMod (q α))) (ρ : v617641 → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
    S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
    (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
    (∀ v, v477383.v974137 (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, v477383.w790130 (w889322.smul (w364621 v) (x v)) (Rx / ϖ) o) →
    (∀ v, Le (w690536 𝓔 N) (x v)
      (w889322.v361912 fun _ : G => v477383.w062687 (ρ v : ℝ≥0) id (v211162 (w := w) m v (w877402 𝓔 N))) (δ' * √(Fintype.card (w049437 G κ m)))) →
      Le (w690536 𝓔 N) (w966174 ϖ Rx x)
        (w889322.v361912 fun _ : G => v477383.w062687 ((5 * m : ℝ≥0) + w218967 fun v => (ρ v : ℝ≥0)) id (w204465 (w := w) 𝓔 N ϖ R))
        (C₁ * (δ' + o + w648824.v670591 sc 7) * √(Fintype.card (w049437 G κ m))) := by
  intro c₀ ce
  refine ⟨100, ?_⟩
  intro C c w067852 hc w sc g w106278 w643445 hce w465659 w528228 w889606 ε Θ m κ hε w316566 hη hκ hm hmn w394628 w263410 w886349 hY hΘ w641282
    w671688 ϖ i₀ kl w202795 w794563 w407437 hϖ w550424 w171090 N _ hN w587115 𝓔 w608516 hinj w240261 R hR1 w043364 w752278 w245098 G _ _ _ q _ x ρ
    δ' S Λ e hG hS hΛ hρ hq hx Rx o hxR hle
  set M : ℕ := Fintype.card (w049437 G κ m) with w357003
  obtain ⟨w845218, w013963⟩ := w241529 w106278 hϖ
  have ht : (0 : ℝ≥0) < ϖ := by exact_mod_cast w845218
  have w167635 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
    refine ⟨by decide, fun v => by simp⟩
  have hk : 0 < 3 := by norm_num
  have w999325 : (ϖ : ℝ) * Θ ^ 8 ≤ R :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) w067852) w845218.le).trans hR1
  obtain ⟨w384548, w167078, hIP⟩ := w951082 (w := w) (sc := sc) hc (by omega) hε w316566 hκ hm w394628 w263410 hΘ w641282 w671688 hN w587115
    hinj w240261 w845218 w999325
  set o₁ : ℝ := 8 * Θ * (sc.T ^ 10)⁻¹ with ho₁
  set z : Fin 3 → w889322 w (w799124 𝓔 N) := fun i =>
    v477383.w062687 ((w372270 (w071925 i) * ρ (w071925 i) : ℕ) : ℝ≥0) id
      (w889322.smul (w364621 (w071925 i)) (v211162 (w := w) m (w071925 i) (w877402 𝓔 N))) with hz
  have w149818 : ∀ i : Fin 3, w889322.smul (w364621 (w071925 i))
      (w889322.v361912 fun _ : G => v477383.w062687 (ρ (w071925 i) : ℝ≥0) id (v211162 (w := w) m (w071925 i) (w877402 𝓔 N))) =
      w889322.v361912 fun _ : G => z i := by
    intro i
    have hc' : w364621 (w071925 i) * (ρ (w071925 i) : ℝ≥0) = ((w372270 (w071925 i) * ρ (w071925 i) : ℕ) : ℝ≥0) := by
      rw [w483973]; push_cast; ring
    rw [v247274]
    congr 1
    funext _
    rw [w920300.v193216.w467935.w931413, hc']
  have w012733 : ∀ i : Fin 3, ((w372270 (w071925 i) * ρ (w071925 i) : ℕ) : ℝ) ≤ 4 * Θ := by
    intro i
    push_cast
    exact mul_le_mul (by exact_mod_cast w514163 _) (hρ _) (by positivity) (by norm_num)
  have hzI : ∀ i, v477383.w790130 (z i) (R / ϖ) o₁ := fun i => w167078 _ _ (w012733 i)
  have w404670 : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w787560 : 0 ≤ o₁ := mul_nonneg (mul_nonneg (by norm_num) w423507) (inv_nonneg.mpr (pow_nonneg w404670.le _))
  have w498617 : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have w931902 : 0 < M := Fintype.card_pos_iff.mpr ⟨((Classical.arbitrary G, ⟨0, w498617⟩), 0)⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast w931902
  have w630804 : 0 < √(M : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have : Nonempty 𝓔 := w608516.to_subtype
  obtain ⟨E, -, -, hE, -⟩ := w945056 ((∀ α, ZMod (q α)) × (G → w799124 𝓔 N)) ∅
  have w604623 : 0 ≤ δ' := by
    have h := dist_nonneg.trans ((hle none).2 (fun ω => (E ω).1) (fun ω => (E ω).2) hE)
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) w630804
    linarith
  have w116903 : 0 ≤ o := by
    have w745764 : w369767 (v908891 (fun ω => (E ω).1) (fun ω => (E ω).2)) := hE
    obtain ⟨u, -, hd⟩ := hxR none (fun ω => (E ω).1) (w250976.mp w745764).1
    exact dist_nonneg.trans hd
  have hyI : ∀ i : Fin 3, v477383.w790130 (w889322.v361912 fun _ : G => z i) (((Fintype.card G * R : ℕ) : ℝ) / ϖ)
      (Fintype.card G * o₁) := by
    intro i
    refine w186290 (w421992 fun _ => hzI i) (le_of_eq ?_) le_rfl
    push_cast
    ring
  have hA : ∀ i : Fin 3, Le (w690536 𝓔 N) (w889322.smul (w364621 (w071925 i)) (x (w071925 i)))
      (w889322.v361912 fun _ : G => z i) (4 * (δ' * √(M : ℝ))) := by
    intro i
    rw [← w149818 i]
    exact v477383.w879698 (v477383.w196144 (hle _) _)
      (mul_le_mul_of_nonneg_right (w956413 _) (mul_nonneg w604623 w630804.le))
  have w736210 : (0 : ℝ) ≤ Fintype.card G * o₁ := mul_nonneg (Nat.cast_nonneg _) w787560
  have w386164 := v477383.w322387 w999859 w167635 hk ht (R := Rx) (R' := Fintype.card G * R)
    (ξ := fun i => w889322.smul (w364621 (w071925 i)) (x (w071925 i))) (y := fun i => w889322.v361912 fun _ : G => z i)
    (o := o + Fintype.card G * o₁) hA
    (fun i => w186290 (hxR _) le_rfl (by linarith)) (fun i => w186290 (hyI i) le_rfl (by linarith))
  have hD := v477383.w196144 w386164 3
  have w926895 := v477383.w253849 w999859 w167635 hk ht (σ := G) (R := Fintype.card G * R) (R' := R) le_rfl
    (fun i (_ : G) => z i) (o := o₁) (fun i _ => hzI i)
  have w194244 := v477383.w623087.smul 3 w926895
  rw [v247274] at w194244
  have w912665 := w920300.v173046.w614230 w999859 w167635 hk ht (R := R) (R₀ := R)
    (fun i => w372270 (w071925 i) * ρ (w071925 i))
    (fun i => w889322.smul (w364621 (w071925 i)) (v211162 (w := w) m (w071925 i) (w877402 𝓔 N)))
    (o := o₁) (fun i => w384548 _) (fun i => w167078 _ _ (w012733 i)) hIP
  have w725258 := v477383.w623087.smul 3 w912665
  rw [w920300.v193216.w467935.w931413] at w725258
  have h3 : (3 : ℝ≥0) * (((∑ v : Fin 3, w372270 (w071925 v) * ρ (w071925 v) : ℕ) : ℝ≥0) / ((3 : ℕ) : ℝ≥0)) =
      w218967 fun v => (ρ v : ℝ≥0) := by
    rw [w004012]
    push_cast
    field_simp
  rw [h3] at w725258
  have w270133 := v477383.w623087.w062687 (w218967 fun v => (ρ v : ℝ≥0)) id w752278
  rw [w920300.v193216.w467935.w633227] at w270133
  have E2 := w920300.v193216.w467935.w503970 w725258 w270133
  have w209888 := v477383.w623087.v361912 (σ := G) (fun _ : G => E2)
  have E := w920300.v193216.w467935.w503970 w194244 w209888
  have hF := v477383.w958393 hD E
  refine v477383.w879698 hF ?_
  obtain ⟨w439291, w710631, w122025⟩ := w544415 sc
  have w517208 : Θ ≤ sc.T := (le_self_pow₀ (by linarith) (by omega)).trans w671688
  have w121071 : (Fintype.card G : ℝ) ≤ M := by
    have : Fintype.card G ≤ M := by
      rw [w357003, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos w498617 (Nat.succ_pos m))
    exact_mod_cast this
  have hS0 : (0 : ℝ) ≤ ∑ v : Fin 3, ((w372270 (w071925 v) * ρ (w071925 v) : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hS : ∑ v : Fin 3, ((w372270 (w071925 v) * ρ (w071925 v) : ℕ) : ℝ) ≤ 12 * Θ := by
    rw [Fin.sum_univ_three]
    linarith [w012733 0, w012733 1, w012733 2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_ofNat, Nat.cast_ofNat]
  exact w785592 sc.w487912 w423507 w517208 hM1 w121071 (Nat.cast_nonneg _) hG hS0 hS w845218 w013963 w604623 w116903 rfl w439291 w710631 w122025

end w495863

end w920300.v193216
