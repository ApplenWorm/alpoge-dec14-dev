import P.M56965
import P.M88036

namespace w595962

open w242173.K

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : v748001 g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem w127752 (n : ℕ) (a b : V (Fin g)) : sym (n • a) b = n * sym a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, w561525.w370283]

theorem w066929 (n : ℕ) (a b : V (Fin g)) : sym a (n • b) = n * sym a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, w561525.w542873]

theorem w067903 {n : ℕ} (h : n ≠ 0) (a : V (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]

namespace v748001

theorem w181545 {a b : V (Fin g)} (ha : X.map a = 0) (hb : X.map b = 0) : ∃ z : ℤ, sym a b = z := by
  obtain ⟨l, rfl⟩ := X.integral a ha
  obtain ⟨l', rfl⟩ := X.integral b hb
  exact ⟨_, w561525.w319795 l l'⟩

theorem w298080 {m n : ℕ} {a : V (Fin g)} (h : X.map (m • a) = 0) (hn : m ∣ n) : X.map (n • a) = 0 := by
  obtain ⟨c, rfl⟩ := hn
  rw [mul_comm, mul_smul, map_nsmul, h, smul_zero]

theorem w591505 {a a' : V (Fin g)} (h : X.action σ (X.map a) = X.map a') (n : ℕ) :
    X.map (n • a') = 0 ↔ X.map (n • a) = 0 := by
  rw [map_nsmul, ← h, ← map_nsmul, ← map_nsmul]
  refine ⟨fun z => ?_, fun z => by rw [z, map_zero]⟩
  simpa [← Module.End.mul_apply, ← map_mul] using congrArg (X.action σ⁻¹) z

theorem w401989 (σ : Γ) (a' : V (Fin g)) : ∃ a, X.action σ (X.map a) = X.map a' :=
  (X.surjective (X.action σ⁻¹ (X.map a'))).imp fun a e => by simp [e, ← Module.End.mul_apply, ← map_mul]

theorem v907411.smul (h : X.v907411 F) (c : ℂ) : X.v907411 (c • F) :=
  ⟨h.1.smul c, fun l hl => by rw [w561525.w006831, h.2 l hl]⟩

theorem v907411.v159054 (h : X.v907411 F) {b : V (Fin g)} (hb : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym b l = z) :
    X.v907411 (v159054 1 b F) := by
  refine ⟨h.1.v159054 X.w499241 b, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := hb l hl
  conv_rhs => rw [← h.2 l hl]
  rw [w883849, w883849, add_comm, w561525.w129431 _ b, w066929, Nat.cast_ofNat, hz, w561525.w001669 z]
  push_cast
  ring

theorem v907411.w287657 (h : X.v907411 F) {l y : V (Fin g)} (hl : X.map l = 0) {z : ℤ} (hz : 8 * sym l y = z) :
    F (y + 16 • l) = F y := by
  have e := congrFun (h.2 l hl) y
  rwa [w242173.K.v159054, w127752, w561525.w001669 (t := 0) z (by norm_cast; push_cast; linarith), w561525.w287139, one_mul] at e

theorem w770401 : X.v907411 (w385834 X.Ω) := by
  refine ⟨X.w499241.w499379, fun l hl => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral l hl
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_natCast, ← w561525.w586524, X.w499241.w518426, Even.neg_one_zpow, one_smul]
  rw [Prod.smul_fst, smul_dotProduct]
  exact Even.mul_right (by decide) _

theorem v907411.v262091 (h : X.v907411 F) : w884518 (16 * k) X.Ω 1 F := by
  refine ⟨by simpa using h.1, fun l => ?_⟩
  rw [Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_one]
  exact h.2 _ (X.exponent l)

theorem w415959 (b) : X.v907411 (X.v414582 b) := by
  unfold v414582
  split_ifs with h
  · exact w770401.v159054 fun l hl => w561525.w370283 _ l 16 ▸ h l hl
  · simpa using (w770401 (X := X)).smul 0

theorem w803867 {r : ℕ} (h : w884518 (16 * k) X.Ω r F) (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M)
    (z : ∀ x, X.map (M • x) = 0 → F x = 0) : F = 0 := by
  obtain ⟨c, rfl⟩ := hM
  by_contra F₀
  have h₀ : 16 * k * r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  obtain ⟨l, hl⟩ := h.w163248 X.w499241 (Even.mul_right (by decide) k) h₀ dvd_rfl F₀
  refine hl (z _ (w298080 ?_ (dvd_mul_right _ c)))
  rw [mul_comm, mul_smul, v422919, w067903 h₀, X.exponent]

theorem w767608 (σ : Γ) (M₀ : M ≠ 0) {x' : V (Fin g)} (h : X.map (M • x') = 0) : ∃ x, X.map (M • x) = 0 ∧
    ∀ F F', X.w290905 σ F F' → F' x' = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  obtain ⟨a, ha⟩ := X.w401989 σ (((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x')
  have e : (16 * M) ^ 2 = M * (16 * (16 * M)) := by ring
  have h₁ : X.map ((16 * M) ^ 2 • a) = 0 := by rw [← w591505 ha, e, mul_smul, w067903 h₀, h]
  refine ⟨(16 * (16 * M)) • a, by rw [← mul_smul, ← e, h₁], fun F F' k => ?_⟩
  rw [k _ a _ (by omega) h₁ ha, w067903 h₀]

theorem w290905.w293580 (h : X.w290905 σ F F') (M₀ : M ≠ 0)
    (fixed : ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y) {x} (hx : X.map (M • x) = 0) : F' x = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  have h₁ : X.map ((16 * M) ^ 2 • ((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x) = 0 := by
    rw [show (16 * M) ^ 2 = M * (16 * (16 * M)) by ring, mul_smul, w067903 h₀, hx]
  simpa only [w067903 h₀] using (h _ _ _ (by omega) h₁ (fixed _ (map_nsmul X.map _ _ ▸ h₁))).symm

theorem w290905.trans (h : X.w290905 σ F F') (h' : X.w290905 τ F' F'') : X.w290905 (τ * σ) F F'' := by
  intro n a a'' n₀ ha e
  obtain ⟨a', ha'⟩ := X.surjective (X.action σ (X.map a))
  rw [map_mul, Module.End.mul_apply, ← ha'] at e
  rw [← h' n a' a'' n₀ ((w591505 ha'.symm _).2 ha) e, ← h n a a' n₀ ha ha'.symm]
  rfl

theorem w761063 (hF : X.v907411 F) {n : ℕ} (n₀ : n ≠ 0) {U : V (Fin g) →ₗ[ℝ] V (Fin g)} {d : ℂ}
    (hU : ∀ a, X.map (n • a) = 0 → X.action σ (X.map a) = X.map (U a) ∧ σ.1 (w385834 X.Ω (4 • a)) = d * F (4 • U a) ∧
      ∀ b, X.map (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)))
    {β β' : V (Fin g)} (hβ : X.map (n • β) = 0) (e : X.action σ (X.map β) = X.map β')
    (dual : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β) l = z) :
    (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β') l = z) ∧ ∀ (m : ℕ) a a', m ^ 2 ∣ n → X.map (m ^ 2 • a) = 0 →
      X.action σ (X.map a) = X.map a' →
        σ.1 (w242173.K.v159054 1 (32 • β) (w385834 X.Ω) ((16 * m) • a)) = d * w242173.K.v159054 1 (32 • β') F ((16 * m) • a') := by
  have mul {a} (ha : X.map (n • a) = 0) (c : ℕ) : X.map (n • c • a) = 0 := by rw [smul_comm, map_nsmul, ha, smul_zero]
  have sub {a a'} (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') : ∃ l, X.map l = 0 ∧ U a = a' + l :=
    ⟨U a - a', by rw [map_sub, ← (hU a ha).1, e, sub_self], by simp⟩
  obtain ⟨μ, μ₀, hμ⟩ := sub hβ e
  have w108307 (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * sym (32 • β') l = z := by
    obtain ⟨y, hy⟩ := X.w401989 σ ((n : ℝ)⁻¹ • l)
    have y₀ : X.map (n • y) = 0 := by rw [← w591505 hy, w067903 n₀, hl]
    obtain ⟨ν, w366876, hν⟩ := sub y₀ hy
    obtain ⟨z, hz⟩ := dual _ y₀
    have h₁ := (hU _ (mul (mul hβ 32) 2)).2.2 _ (mul y₀ n)
    rw [w127752, w561525.w001669 (t := 0) z (by norm_cast; push_cast; linarith), w561525.w287139, map_one] at h₁
    obtain ⟨z₁, h₂⟩ := w431108 (r := 8 * sym (U (2 • 32 • β)) (U (n • y))) (by rw [h₁]; congr 1; push_cast; ring)
    obtain ⟨z₂, h₃⟩ := w181545 ((w591505 e n).2 hβ) w366876
    obtain ⟨z₃, h₄⟩ := w181545 μ₀ hl
    obtain ⟨w094868, h₅⟩ := w181545 μ₀ w366876
    simp only [map_nsmul, hμ, hν, smul_add, w067903 n₀, w561525.w728276, w561525.w668331, w127752,
      w066929, h₄, h₅] at h₂ h₃ ⊢
    exact ⟨z₁ - 512 * (z₂ + z₃ + n * w094868), by push_cast at h₂ ⊢; linear_combination h₂ - 512 * h₃⟩
  refine ⟨w108307, fun m a a' hm ha e' => ?_⟩
  have a₀ := w298080 ha hm
  obtain ⟨ν, w366876, hν⟩ := sub a₀ e'
  obtain ⟨z, hz⟩ := w108307 μ μ₀
  obtain ⟨w, hw⟩ := w181545 w366876 ((w591505 e' _).2 ha)
  have h₁ : w242173.K.v159054 1 (32 • β') F = w242173.K.v159054 1 (32 • U β) F := by
    conv_lhs => rw [← hF.2 (2 • μ) (by rw [map_nsmul, μ₀, smul_zero])]
    rw [w883849, w561525.w129431, w066929, w066929, w561525.w001669 (t := 0) (-z) (by norm_cast; push_cast; linarith),
      w561525.w287139, one_smul, hμ, smul_add, smul_smul]
    rfl
  have h₂ := (hU ((4 * m) • a + 8 • β) (by rw [smul_add, map_add, mul a₀, mul hβ, add_zero])).2.1
  have h₃ := (hU _ (mul hβ 32)).2.2 _ (mul a₀ m)
  rw [← (hF.v159054 w108307).w287657 (l := m • ν) (z := 128 * w) (by rw [map_nsmul, w366876, smul_zero])
    (by rw [w066929] at hw ⊢; rw [w127752]; push_cast at hw ⊢; linear_combination 128 * hw),
    smul_smul, ← smul_add, ← hν, h₁]
  simp only [map_add, map_nsmul, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul] at h₂ h₃
  simp only [w242173.K.v159054, map_mul, mul_smul 16 m, w066929 16, Complex.ofReal_one, one_mul, Complex.ofReal_mul,
    Nat.cast_ofNat, Complex.ofReal_ofNat, h₃]
  rw [← mul_smul, ← mul_smul, h₂]
  ring

theorem w848908 (σ : Γ) (b) : ∃ F', X.v907411 F' ∧ X.w290905 σ (X.v414582 b) F' := by
  unfold v414582
  split_ifs with hb
  swap
  · exact ⟨0, by simpa using (w770401 (X := X)).smul 0, fun _ _ _ _ _ _ => map_zero _⟩
  simp only [w101243, w561525.w370283] at hb
  obtain ⟨F, h₁, h₂, hF⟩ := X.conjugate σ
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (w971493 X.w499241 even_two two_ne_zero 0)
  have k₀ := X.ne_zero
  have order {N : ℕ} (b : w529675 (Fin g) N) (N₀ : N ≠ 0) : X.map ((k * N * 32) • ((32 : ℕ) : ℝ)⁻¹ • v749107 b) = 0 := by
    rw [mul_smul, w067903 (by omega), mul_smul, w561525.w971033, w067903 N₀, X.exponent]
  have dual (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * sym (v749107 c) l = z := by
    simpa only [w561525.w370283] using w523697 (Λ := X.map.ker) X.integral c l hl
  obtain ⟨β, hβ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • v749107 b)))
  obtain ⟨γ, hγ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • v749107 c)))
  have key (m : ℕ) (m₀ : m ≠ 0) : (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * sym (32 • β) l = z) ∧ ∀ a a',
      X.map (m ^ 2 • a) = 0 → X.action σ (X.map a) = X.map a' → σ.1 (w242173.K.v159054 1 (v749107 b) (w385834 X.Ω) ((16 * m) • a)) =
        σ.1 (v779970 2 X.Ω 0 c) / w242173.K.v159054 1 (32 • γ) F 0 * w242173.K.v159054 1 (32 • β) F ((16 * m) • a') := by
    have n₀ : k * (16 * k) * 32 * m ^ 2 ≠ 0 := by positivity
    obtain ⟨U, d, hU⟩ := hF _ n₀
    have u := w761063 ⟨h₁, h₂⟩ n₀ hU (w298080 (order b (by omega)) (dvd_mul_right _ _)) hβ.symm
      (by rwa [w067903 (by omega)])
    have v := (w761063 ⟨h₁, h₂⟩ n₀ hU (w298080 (order c two_ne_zero) ⟨8 * k * m ^ 2, by ring⟩) hγ.symm
      (by rwa [w067903 (by omega)])).2 1 0 0 (by simp) (by simp) (by simp)
    rw [w067903 (by omega)] at u v
    rw [smul_zero, ← w791820 X.w499241] at v
    rw [v, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (v ▸ (map_ne_zero σ.1).2 hc))]
    exact ⟨u.1, fun a a' => u.2 m a a' (dvd_mul_left _ _)⟩
  exact ⟨_, (v907411.v159054 ⟨h₁, h₂⟩ (key 1 one_ne_zero).1).smul _, fun m a a' m₀ => (key m m₀).2 a a'⟩

end v748001

end w595962
