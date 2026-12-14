import P.M92176
import P.M97574

section

open w403962 w403962.w732699
namespace w595962

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : v748001 g k C Γ}
  {F F' F'' G G' : w340506 (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → w340506 (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem w941737 (n : ℕ) (a b : w340506 (Fin g)) :
    w040172 (n • a) b = n * w040172 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, w478646]

theorem w537319 (n : ℕ) (a b : w340506 (Fin g)) :
    w040172 a (n • b) = n * w040172 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, w844390]

theorem w067903 {n : ℕ} (h : n ≠ 0) (a : w340506 (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]

namespace v748001

theorem w911925 {a b : w340506 (Fin g)} (ha : X.map a = 0) (hb : X.map b = 0) :
    ∃ z : ℤ, w040172 a b = z := by
  obtain ⟨l, rfl⟩ := X.integral a ha
  obtain ⟨l', rfl⟩ := X.integral b hb
  exact ⟨_, w699023 l l'⟩

theorem w298080 {m n : ℕ} {a : w340506 (Fin g)} (h : X.map (m • a) = 0) (hn : m ∣ n) :
    X.map (n • a) = 0 := by
  obtain ⟨c, rfl⟩ := hn
  rw [mul_comm, mul_smul, map_nsmul, h, smul_zero]

theorem w591505 {a a' : w340506 (Fin g)} (h : X.action σ (X.map a) = X.map a') (n : ℕ) :
    X.map (n • a') = 0 ↔ X.map (n • a) = 0 := by
  rw [map_nsmul, ← h, ← map_nsmul, ← map_nsmul]
  refine ⟨fun z => ?_, fun z => by rw [z, map_zero]⟩
  simpa [← Module.End.mul_apply, ← map_mul] using congrArg (X.action σ⁻¹) z

theorem w401989 (σ : Γ) (a' : w340506 (Fin g)) : ∃ a, X.action σ (X.map a) = X.map a' :=
  (X.surjective (X.action σ⁻¹ (X.map a'))).imp fun a e => by
    simp [e, ← Module.End.mul_apply, ← map_mul]

theorem v907411.smul (h : X.v907411 F) (c : ℂ) : X.v907411 (c • F) :=
  ⟨h.1.smul c, fun l hl => by rw [w001789, h.2 l hl]⟩

theorem v907411.w360844 (h : X.v907411 F) {b : w340506 (Fin g)} (hb : ∀ l, X.map l = 0 →
    ∃ z : ℤ, 16 * w040172 b l = z) :
    X.v907411 (w732699.w360844 1 b F) := by
  refine ⟨h.1.w360844 X.w499241 b, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := hb l hl
  conv_rhs => rw [← h.2 l hl]
  rw [w089151, w089151, add_comm,
    w925503 _ b, w537319, Nat.cast_ofNat, hz, w205253 z]
  push_cast
  ring

theorem v907411.w287657 (h : X.v907411 F) {l y : w340506 (Fin g)} (hl : X.map l = 0) {z : ℤ}
    (hz : 8 * w040172 l y = z) :
    F (y + 16 • l) = F y := by
  have e := congrFun (h.2 l hl) y
  rwa [w732699.w360844, w941737, w205253 (t := 0) z (by
    norm_cast; push_cast; linarith), w922061, one_mul] at e

theorem w249923 : X.v907411 (w498431 X.Ω) := by
  refine ⟨X.w499241.w515119, fun l hl => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral l hl
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_natCast, ← w896139,
    X.w499241.w065110, Even.neg_one_zpow, one_smul]
  rw [Prod.smul_fst, smul_dotProduct]
  exact Even.mul_right (by decide) _

theorem v907411.v262091 (h : X.v907411 F) : w884518 (16 * k) X.Ω 1 F := by
  refine ⟨by simpa using h.1, fun l => ?_⟩
  rw [Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_one]
  exact h.2 _ (X.exponent l)

theorem w415959 (b) : X.v907411 (X.v414582 b) := by
  unfold v414582
  split_ifs with h
  · exact v748001.w249923.w360844 fun l hl => w478646 _ l 16 ▸ h l hl
  · simpa using (v748001.w249923 (X := X)).smul 0

theorem w803867 {r : ℕ} (h : w884518 (16 * k) X.Ω r F) (M₀ : M ≠ 0)
    (hM : 16 * k * r * k ∣ M)
    (z : ∀ x, X.map (M • x) = 0 → F x = 0) : F = 0 := by
  obtain ⟨c, rfl⟩ := hM
  by_contra F₀
  have h₀ : 16 * k * r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  obtain ⟨l, hl⟩ := h.w163248 X.w499241 (Even.mul_right (by decide) k) h₀ dvd_rfl F₀
  refine hl (z _ (w298080 ?_ (dvd_mul_right _ c)))
  rw [mul_comm, mul_smul, v422919, w067903 h₀, X.exponent]

theorem w767608 (σ : Γ) (M₀ : M ≠ 0) {x' : w340506 (Fin g)} (h : X.map (M • x') = 0) :
    ∃ x, X.map (M • x) = 0 ∧
    ∀ F F', X.w290905 σ F F' → F' x' = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  obtain ⟨a, ha⟩ := X.w401989 σ (((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x')
  have e : (16 * M) ^ 2 = M * (16 * (16 * M)) := by ring
  have h₁ : X.map ((16 * M) ^ 2 • a) = 0 := by
    rw [← w591505 ha, e, mul_smul, w067903 h₀, h]
  refine ⟨(16 * (16 * M)) • a, by rw [← mul_smul, ← e, h₁], fun F F' k => ?_⟩
  rw [k _ a _ (by omega) h₁ ha, w067903 h₀]

theorem w290905.w293580 (h : X.w290905 σ F F') (M₀ : M ≠ 0)
    (fixed : ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y) {x} (hx : X.map (M • x) = 0) :
      F' x = σ.1 (F x) := by
  have h₀ : 16 * (16 * M) ≠ 0 := by omega
  have h₁ : X.map ((16 * M) ^ 2 • ((16 * (16 * M) : ℕ) : ℝ)⁻¹ • x) = 0 := by
    rw [show (16 * M) ^ 2 = M * (16 * (16 * M)) by ring, mul_smul, w067903 h₀, hx]
  simpa only [w067903 h₀] using (h _ _ _ (by
    omega) h₁ (fixed _ (map_nsmul X.map _ _ ▸ h₁))).symm

theorem w290905.trans (h : X.w290905 σ F F') (h' : X.w290905 τ F' F'') :
    X.w290905 (τ * σ) F F'' := by
  intro n a a'' n₀ ha e
  obtain ⟨a', ha'⟩ := X.surjective (X.action σ (X.map a))
  rw [map_mul, Module.End.mul_apply, ← ha'] at e
  rw [← h' n a' a'' n₀ ((w591505 ha'.symm _).2 ha) e, ← h n a a' n₀ ha ha'.symm]
  rfl

theorem w251681 (hF : X.v907411 F) {n : ℕ} (n₀ : n ≠ 0)
    {U : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)} {d : ℂ}
    (hU : ∀ a, X.map (n • a) = 0 → X.action σ (X.map a) = X.map (U a) ∧
      σ.1 (w498431 X.Ω (4 • a)) = d * F (4 • U a) ∧
      ∀ b, X.map (n • b) = 0 → σ.1 (w244397 (16 * w040172 a b)) = w244397 (16 * w040172
        (U a) (U b)))
    {β β' : w340506 (Fin g)} (hβ : X.map (n • β) = 0) (e : X.action σ (X.map β) = X.map β')
    (dual : ∀ l, X.map l = 0 → ∃ z : ℤ, 16 * w040172 (32 • β) l = z) :
    (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * w040172 (32 • β') l = z) ∧ ∀ (m : ℕ) a a', m ^ 2 ∣ n →
      X.map (m ^ 2 • a) = 0 →
      X.action σ (X.map a) = X.map a' →
        σ.1 (w360844 1 (32 • β) (w498431 X.Ω) ((16 * m) • a)) = d * w360844 1
          (32 • β') F ((16 * m) • a') := by
  have mul {a} (ha : X.map (n • a) = 0) (c : ℕ) : X.map (n • c • a) = 0 := by
    rw [smul_comm, map_nsmul, ha, smul_zero]
  have sub {a a'} (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') :
    ∃ l, X.map l = 0 ∧ U a = a' + l :=
    ⟨U a - a', by rw [map_sub, ← (hU a ha).1, e, sub_self], by simp⟩
  obtain ⟨μ, μ₀, hμ⟩ := sub hβ e
  have w108307 (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * w040172 (32 • β') l = z := by
    obtain ⟨y, hy⟩ := X.w401989 σ ((n : ℝ)⁻¹ • l)
    have y₀ : X.map (n • y) = 0 := by rw [← w591505 hy, w067903 n₀, hl]
    obtain ⟨ν, w366876, hν⟩ := sub y₀ hy
    obtain ⟨z, hz⟩ := dual _ y₀
    have h₁ := (hU _ (mul (mul hβ 32) 2)).2.2 _ (mul y₀ n)
    rw [w941737, w205253 (t := 0) z (by norm_cast; push_cast; linarith),
      w922061, map_one] at h₁
    obtain ⟨z₁, h₂⟩ :=
      w739347 (r := 8 * w040172 (U (2 • 32 • β)) (U (n • y))) (by
        rw [h₁]; congr 1; push_cast; ring)
    obtain ⟨z₂, h₃⟩ := v748001.w911925 ((w591505 e n).2 hβ) w366876
    obtain ⟨z₃, h₄⟩ := v748001.w911925 μ₀ hl
    obtain ⟨w094868, h₅⟩ := v748001.w911925 μ₀ w366876
    simp only [map_nsmul, hμ, hν, smul_add, w067903 n₀, w626434,
      w685715, w941737,
      w537319, h₄, h₅] at h₂ h₃ ⊢
    exact ⟨z₁ - 512 * (z₂ + z₃ + n * w094868), by push_cast at h₂ ⊢; linear_combination h₂ - 512 * h₃⟩
  refine ⟨w108307, fun m a a' hm ha e' => ?_⟩
  have a₀ := w298080 ha hm
  obtain ⟨ν, w366876, hν⟩ := sub a₀ e'
  obtain ⟨z, hz⟩ := w108307 μ μ₀
  obtain ⟨w, hw⟩ := v748001.w911925 w366876 ((w591505 e' _).2 ha)
  have h₁ : w360844 1 (32 • β') F = w360844 1 (32 • U β) F := by
    conv_lhs => rw [← hF.2 (2 • μ) (by rw [map_nsmul, μ₀, smul_zero])]
    rw [w089151, w925503, w537319,
      w537319, w205253 (t := 0) (-z) (by norm_cast; push_cast; linarith),
      w922061, one_smul, hμ, smul_add, smul_smul]
    rfl
  have h₂ := (hU ((4 * m) • a + 8 • β) (by rw [smul_add, map_add, mul a₀, mul hβ, add_zero])).2.1
  have h₃ := (hU _ (mul hβ 32)).2.2 _ (mul a₀ m)
  rw [← (hF.w360844 w108307).w287657 (l := m • ν) (z := 128 * w) (by
    rw [map_nsmul, w366876, smul_zero])
    (by
      rw [w537319] at hw ⊢
      rw [w941737]
      push_cast at hw ⊢
      linear_combination 128 * hw),
    smul_smul, ← smul_add, ← hν, h₁]
  simp only [map_add, map_nsmul, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul] at h₂ h₃
  simp only [w360844, map_mul, mul_smul 16 m, w537319 16,
    Complex.ofReal_one, one_mul, Complex.ofReal_mul,
    Nat.cast_ofNat, Complex.ofReal_ofNat, h₃]
  rw [← mul_smul, ← mul_smul, h₂]
  ring

theorem w848908 (σ : Γ) (b) :
    ∃ F', X.v907411 F' ∧ X.w290905 σ (X.v414582 b) F' := by
  unfold v414582
  split_ifs with hb
  swap
  · exact ⟨0, by simpa using (v748001.w249923
      (X := X)).smul 0, fun _ _ _ _ _ _ => map_zero _⟩
  simp only [w101243, w478646] at hb
  obtain ⟨F, h₁, h₂, hF⟩ := X.conjugate σ
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (w971493 X.w499241 even_two two_ne_zero 0)
  have k₀ := X.ne_zero
  have order {N : ℕ} (b : v892385 (Fin g) N) (N₀ : N ≠ 0) :
    X.map ((k * N * 32) • ((32 : ℕ) : ℝ)⁻¹ • w680086 b) = 0 := by
    rw [mul_smul, w067903 (by omega), mul_smul, w881204,
      w067903 N₀, X.exponent]
  have dual (l) (hl : X.map l = 0) : ∃ z : ℤ, 16 * w040172 (w680086 c) l = z := by
    simpa only [w478646] using w210111
      (Λ := X.map.ker) X.integral c l hl
  obtain ⟨β, hβ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • w680086 b)))
  obtain ⟨γ, hγ⟩ := X.surjective (X.action σ (X.map (((32 : ℕ) : ℝ)⁻¹ • w680086 c)))
  have key (m : ℕ) (m₀ : m ≠ 0) : (∀ l, X.map l = 0 → ∃ z : ℤ, 16 * w040172 (32 • β) l = z) ∧
    ∀ a a',
      X.map (m ^ 2 • a) = 0 → X.action σ (X.map a) = X.map a' →
        σ.1 (w360844 1 (w680086 b) (w498431 X.Ω) ((16 * m) • a)) =
        σ.1 (v779970 2 X.Ω 0 c) / w360844 1 (32 • γ) F 0 * w360844 1 (32 • β) F
          ((16 * m) • a') := by
    have n₀ : k * (16 * k) * 32 * m ^ 2 ≠ 0 := by positivity
    obtain ⟨U, d, hU⟩ := hF _ n₀
    have u := v748001.w251681 ⟨h₁, h₂⟩ n₀ hU (w298080 (order b (by
      omega)) (dvd_mul_right _ _)) hβ.symm
      (by rwa [w067903 (by omega)])
    have v := (v748001.w251681 ⟨h₁, h₂⟩ n₀ hU (w298080 (order c two_ne_zero)
      ⟨8 * k * m ^ 2, by ring⟩) hγ.symm
      (by rwa [w067903 (by omega)])).2 1 0 0 (by simp) (by simp) (by simp)
    rw [w067903 (by omega)] at u v
    rw [smul_zero, ← w944069 X.w499241] at v
    rw [v, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (v ▸ (map_ne_zero σ.1).2 hc))]
    exact ⟨u.1, fun a a' => u.2 m a a' (dvd_mul_left _ _)⟩
  exact ⟨_, (v907411.w360844 ⟨h₁, h₂⟩ (key 1 one_ne_zero).1).smul _, fun m a a' m₀ =>
    (key m m₀).2 a a'⟩

end v748001

end w595962

end

section

open w403962 w403962.w732699
namespace w595962

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : v748001 g k C Γ}
  {F F' F'' G G' : w340506 (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → w340506 (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

namespace v748001

theorem v907411.add (h : X.v907411 F) (h' : X.v907411 G) : X.v907411 (F + G) :=
  ⟨h.1.add h'.1, fun l hl => funext fun a => by
    have e := congrFun (h.2 l hl) a
    have e' := congrFun (h'.2 l hl) a
    simp only [w732699.w360844, Pi.add_apply] at e e' ⊢
    rw [mul_add, e, e']⟩

theorem w290905.add (h : X.w290905 σ F F') (h' : X.w290905 σ G G') :
    X.w290905 σ (F + G) (F' + G') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.add_apply, Pi.add_apply, map_add, h n a a' h₀ h₁ h₂, h' n a a' h₀ h₁ h₂]

theorem w290905.smul (h : X.w290905 σ F F') (c : ℂ) :
    X.w290905 σ (c • F) (σ.1 c • F') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, h n a a' h₀ h₁ h₂]

theorem w290905.symm (h : X.w290905 σ F F') : X.w290905 σ⁻¹ F' F :=
  fun n a' a h₀ h₁ h₂ => by
    have e₁ : X.map (n ^ 2 • a) = 0 := by
      rw [map_nsmul, ← h₂, ← map_nsmul, ← map_nsmul, h₁, map_zero]
    have e₂ : X.action σ (X.map a) = X.map a' := by
      rw [← h₂, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← h n a a' h₀ e₁ e₂]
    exact σ.1.symm_apply_apply _

theorem v907411.ext (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.v907411 F) (h' : X.v907411 G)
    (e : ∀ x, X.map (M • x) = 0 → F x = G x) : F = G := by
  have z := w803867 (h.add (h'.smul (-1))).v262091 M₀ (by rwa [mul_one]) fun x hx => by
    simp [e x hx]
  rwa [neg_one_smul, add_neg_eq_zero] at z

theorem w290905.v633342 (h : X.w290905 σ F F') (h' : X.w290905 σ F F'')
    (t : X.v907411 F') (t' : X.v907411 F'') : F' = F'' := by
  have M₀ : 16 * k * k ≠ 0 := by simp [X.ne_zero]
  refine t.ext M₀ dvd_rfl t' fun x hx => ?_
  obtain ⟨y, -, e⟩ := w767608 σ M₀ hx
  rw [e _ _ h, e _ _ h']

variable (X) in
def w526344 : Submodule ℂ (w340506 (Fin g) → ℂ) where
  carrier := {F | X.v907411 F ∧ ∀ σ : Γ, ∃ F', X.v907411 F' ∧ X.w290905 σ F F'}
  add_mem' := fun ⟨t, h⟩ ⟨t', h'⟩ => ⟨t.add t', fun σ =>
    let ⟨_, u, v⟩ := h σ
    let ⟨_, u', v'⟩ := h' σ
    ⟨_, u.add u', v.add v'⟩⟩
  zero_mem' := by
    have t : X.v907411 0 :=
      ⟨by simpa using X.w499241.w515119.smul 0,
        fun l _ => funext fun a => by simp [w360844]⟩
    exact ⟨t, fun σ => ⟨0, t, fun _ _ _ _ _ _ => by simp⟩⟩
  smul_mem' := fun c _ ⟨t, h⟩ => ⟨t.smul c, fun σ =>
    let ⟨_, u, v⟩ := h σ
    ⟨_, u.smul _, v.smul c⟩⟩

private theorem w731751 (σ : Γ) (w : X.w526344) :
    ∃ w' : X.w526344, X.w290905 σ w.1 w'.1 := by
  obtain ⟨F, t, h⟩ := w.2.2 σ
  refine ⟨⟨F, t, fun τ => ?_⟩, h⟩
  obtain ⟨G, u, v⟩ := w.2.2 (τ * σ)
  exact ⟨G, u, by simpa using h.symm.trans v⟩

theorem w917216 :
    ∃ a : Γ → X.w526344 →+ X.w526344, (∀ σ w, X.w290905 σ w.1 (a σ w).1) ∧
    (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) ∧ ∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w := by
  choose a ha using w731751 (X := X)
  have u : ∀ σ (w w' : X.w526344), X.w290905 σ w.1 w'.1 → a σ w = w' := fun σ w w' h =>
    Subtype.ext ((ha σ w).v633342 h (a σ w).2.1 w'.2.1)
  exact ⟨fun σ => AddMonoidHom.mk' (a σ) fun w w' => u _ _ _ ((ha σ w).add (ha σ w')), ha,
    fun σ τ w => u _ _ _ ((ha τ w).trans (ha σ _)), fun σ c w => u _ _ _ ((ha σ w).smul c)⟩

theorem w773997.v251235 (M₀ : M ≠ 0) (h : X.w773997 M B F)
    (e : X.w290905 σ F F') :
    X.w773997 M B F' where
  w363672 n x n₀ hx := by
    obtain ⟨y, hy, e'⟩ := w767608 σ n₀ hx
    rw [e' _ _ e]
    exact (h.w363672 n y n₀ hy).algHom σ.1.toRingHom.toRatAlgHom
  low x hx := by
    obtain ⟨y, hy, e'⟩ := w767608 σ M₀ hx
    rw [e' _ _ e]
    exact (h.low y hy).map _

end v748001

theorem v748001.w401965 (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.v149832 M B ω) {c : ℂ}
    (c₀ : c ≠ 0)
    (low : ∀ b, X.w773997 M B (c • X.v414582 b))
    (fixed : ∀ b (σ : Γ), σ.1 ω = ω → ∀ x, X.map (M • x) = 0 →
      σ.1 (c * X.v414582 b x) = c * X.v414582 b x) :
    ∃ m ≤ (16 * k) ^ (2 * g) * B, ∃ ψ : Fin m → w340506 (Fin g) → ℂ, X.w528823 ψ ∧
      ∀ i, X.w773997 M (w764789 B B) (ψ i) := by
  obtain ⟨r, hr, s, hs⟩ := w578874 h.orbit
  obtain ⟨a, ha, mul, lin⟩ := w917216 (X := X)
  let w : v892385 (Fin g) (16 * k) → X.w526344 := fun b =>
    c • ⟨X.v414582 b, w415959 b, fun σ => w848908 σ b⟩
  have hw : ∀ b (σ : Γ), σ.1 ω = ω → a σ (w b) = w b := fun b σ e =>
    Subtype.ext ((a σ (w b)).2.1.ext M₀ hM (w b).2.1 fun x hx =>
      ((ha σ (w b)).w293580 M₀ (h.fixed σ e) hx).trans (fixed b σ e x hx))
  let φ : v892385 (Fin g) (16 * k) × Fin r → X.w526344 := fun p =>
    ∑ j, (s j).1 ω ^ (p.2 : ℕ) • a (s j) (w p.1)
  let e := (Fintype.equivFin (v892385 (Fin g) (16 * k) × Fin r)).symm
  have lw : ∀ b j, X.w773997 M B (a (s j) (w b)).1 :=
    fun b j => (low b).v251235 M₀ (ha (s j) (w b))
  have val : ∀ p x, (φ p).1 x = ∑ j, (s j).1 ω ^ (p.2 : ℕ) * (a (s j) (w p.1)).1 x := fun p x => by
    simp [φ]
  refine ⟨_, ?_, fun i => (φ (e i)).1, ⟨fun i => (φ (e i)).2.1, fun σ i => ?_, fun b => ?_⟩,
    fun i => ⟨fun n x n₀ hx => ?_, fun x hx => ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    rw [← pow_add, ← two_mul]
    exact Nat.mul_le_mul_left _ hr
  · have k₁ := ha σ (φ (e i))
    rwa [show a σ (φ (e i)) = φ (e i) from (hs _ a mul lin _ (hw _)).1 _ σ] at k₁
  · have k₁ := Submodule.mem_map_of_mem (f := X.w526344.subtype) (hs _ a mul lin _ (hw b)).2
    rw [Submodule.map_span] at k₁
    have k₂ : X.v414582 b = c⁻¹ • X.w526344.subtype (w b) := (inv_smul_smul₀ c₀ _).symm
    rw [k₂]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ k₁)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm (b, i), by simp only [Equiv.apply_symm_apply]; rfl⟩
  · beta_reduce
    rw [val]
    exact Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((h.low.map _).v021012.pow _).mul ((lw _ j).w363672 n x n₀ hx)
  · beta_reduce
    rw [val]
    exact w623600.trace hr ((e i).2.2.le.trans hr) (fun j => h.low.map _) fun j => (lw _ j).low x hx

end w595962

end
