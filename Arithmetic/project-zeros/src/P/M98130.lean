module
public import P.M91130
public import P.M69944
public import P.M48164
public import P.M82399
public import P.M07945
public import P.M14048
public import P.M60266

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w187325

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.Filter w920300.v193216 w920300.v599355 w920300.w047857

namespace w094384

theorem w597045 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {ξ ζ : w889322 w Γ} (h : ξ.Y = ζ.Y) : ξ = ζ := by
  cases ξ
  cases ζ
  cases h
  rfl

theorem w112297 {κ m : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N e : ℕ) [NeZero N]
    (hinj : Function.Injective (w877402 𝓔 N)) (hb : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ 2 ^ e) :
    Fintype.card (w799124 𝓔 N) ≤ (2 ^ (e + 2)) ^ Fintype.card (w536022 κ m) := by
  classical
  have hmem : ∀ x, w877402 𝓔 N x ∈ Fintype.piFinset fun _ : w536022 κ m => Finset.Icc (-(2 : ℤ) ^ e) (2 ^ e) := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    have h := abs_le.1 (hb x α)
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have h1 := Fintype.card_le_of_injective
    (fun x => (⟨w877402 𝓔 N x, hmem x⟩ : Fintype.piFinset fun _ : w536022 κ m => Finset.Icc (-(2 : ℤ) ^ e) (2 ^ e)))
    (fun x y hxy => hinj (congrArg Subtype.val hxy))
  rw [Fintype.card_coe, Fintype.card_piFinset] at h1
  refine h1.trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun _ _ => ?_
  rw [Int.card_Icc, Int.toNat_le]
  have h2 : (1 : ℤ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h3 : (2 : ℤ) ^ (e + 2) = 2 ^ e * 4 := by rw [pow_add]; norm_num
  push_cast
  rw [h3]
  linarith

end w094384

open w094384 in
theorem w996897 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ w779472 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N],
    ∀ hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, w883580.w081091 sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.w514595 sc q (a φ),
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), w604850 w779472 𝓔 N →
      (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : v617641, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      Le (w870006 𝓔 N (2 ^ e)) (w889322.smul (w364621 v) (v173046.v493246 (fun _ : w536022 κ m => 2 ^ e) v 0 (v173046.w782227 (Q := fun _ : w536022 κ m => q) 0 fun α => J₀ α.1)))
        (w889322.smul (w364621 v) (v211162 (w := w) m v (w877402 𝓔 N))) (4 * w648824.v670591 sc 5) := by
  refine ⟨0, fun _ _ w779472 => ⟨0, fun _ _ => ⟨3000, fun c hc => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hS e q _ he1 w441559 w679150 w341552 a _ J₀ 𝓔 w965514 hB v _
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hS.w350050.1
  have w404670 : 0 < sc.T := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [hS.w076532]
  set u := sc.T ^ (1 / 1000 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg w404670.le _
  have w195143 : u ^ 1000 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w109153 : sc.T ^ (1 / 100 : ℝ) = u ^ 10 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w573712 : Θ ^ 3 ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hu0 ?_
    rw [w195143, ← pow_mul]
    exact (pow_le_pow_right₀ w650868 (by omega)).trans hS.w817031
  have w134156 : Θ ≤ Θ ^ 3 := le_self_pow₀ w650868 (by norm_num)
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have w070823 : u ≤ sc.T := by
    rw [← w195143]
    exact le_self_pow₀ hu1 (by norm_num)
  have w391890 : u * u ≤ u ^ 10 := by
    calc u * u = u ^ 2 := by ring
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  have hK : (Fintype.card (w536022 κ m) : ℝ) ≤ u := by
    show (Fintype.card (Fin κ × Fin (m + 1)) : ℝ) ≤ u
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hS.w592938 (by linarith [hS.w937904]) (by positivity) (by linarith)
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ))
          (by linarith [hS.w076532] : (0 : ℝ) ≤ Θ - 2),
        mul_nonneg (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ - 1)]
    linarith
  have w663595 : ∀ x α, |(w877402 𝓔 N x α : ℝ)| * sc.T ^ 4 ≤ 2 ^ e := fun x α =>
    (mul_le_mul_of_nonneg_right (w965514.2.2 x α) (by positivity)).trans hB
  have w700477 : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ 2 ^ e := fun x α =>
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ w857782)).trans (w663595 x α)
  have w667311 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have w746835 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΓ : Real.log (Fintype.card (w799124 𝓔 N)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hpos : 0 < Fintype.card (w799124 𝓔 N) := by
      obtain ⟨y, hy⟩ := w965514.1
      exact Fintype.card_pos_iff.2 ⟨(⟨y, hy⟩, 0)⟩
    have hcR : (Fintype.card (w799124 𝓔 N) : ℝ) ≤ ((2 : ℝ) ^ (e + 2)) ^ Fintype.card (w536022 κ m) := by
      exact_mod_cast w112297 𝓔 N e w965514.2.1 w700477
    have w463900 := Real.log_le_log (by exact_mod_cast hpos) hcR
    rw [Real.log_pow, Real.log_pow] at w463900
    have hE : ((e + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
      push_cast
      rw [add_mul]
      linarith [hS.w076532]
    calc Real.log (Fintype.card (w799124 𝓔 N)) ≤ (Fintype.card (w536022 κ m) : ℝ) * (((e + 2 : ℕ) : ℝ) * Real.log 2) := w463900
      _ ≤ u * u := mul_le_mul hK hE (mul_nonneg (Nat.cast_nonneg _) w746835.le) hu0
      _ ≤ u ^ 10 := w391890
      _ = sc.T ^ (1 / 100 : ℝ) := w109153.symm
  have hq : Real.log (∏ _α : w536022 κ m, (q : ℝ)) + Real.log (∏ _α : w536022 κ m, ((2 ^ e : ℕ) : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Real.log_pow, Real.log_pow, Finset.card_univ, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow]
    have w190203 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have h1 : Real.log q + e * Real.log 2 ≤ u := by linarith
    have key : (Fintype.card (w536022 κ m) : ℝ) * (Real.log q + e * Real.log 2) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [w109153]
      exact (mul_le_mul hK h1 (by positivity) hu0).trans w391890
    rw [mul_add] at key
    linarith
  have hF : v173046.w573252 (w := w) (m := m) v 0 (w877402 𝓔 N) = v211162 (w := w) m v (w877402 𝓔 N) :=
    w597045 (funext fun X => by simp only [v173046.w573252, v173046.w871600, w903466.v720974, w903466.w360789])
  have h1 := v173046.w356972 (w := w) (Φ := Fin κ) (r := m) (q := fun _ => q) (q' := fun _ => 2 ^ e)
    (Γ := w799124 𝓔 N) hS.w350050 v 0 (by simp only [NNReal.coe_zero, add_zero]; linarith [hS.w937904])
    (v173046.w782227 (Q := fun _ : w536022 κ m => q) 0 fun α => J₀ α.1) (w877402 𝓔 N)
    (fun γ α => by push_cast; exact w663595 γ α) hq hΓ hK
  rw [hF] at h1
  have h2 := v477383.w196144 h1 (w364621 v)
  have w351557 : (w364621 v : ℝ) ≤ 4 := by rcases v with _ | k <;> norm_num [w364621]
  have w032394 : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg w404670.le _
  exact v477383.w879698 h2 (mul_le_mul_of_nonneg_right w351557 w032394)

end w920300.Base.w187325
