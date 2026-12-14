module
public import P.M58766

public section

namespace w387988.w007212

open WeierstrassCurve PadicInt

variable {p : ℕ} [Fact p.Prime]

private def w163058 {R : Type*} [CommRing R] (a b c : R) : R :=
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2

private lemma w993399 {x : ℤ_[p]} : toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

private lemma w308638 : toZMod (p : ℤ_[p]) = 0 := w993399.2 dvd_rfl

private lemma w989132 {u v : ℤ_[p]} (k : ℕ)
    (h : (p : ℤ_[p]) ^ k * u = (p : ℤ_[p]) ^ (k + 1) * v) : (p : ℤ_[p]) ∣ u := by
  refine ⟨v, mul_left_cancel₀ (pow_ne_zero k ?_) (by rw [h]; ring)⟩
  exact_mod_cast (Fact.out : p.Prime).ne_zero

private lemma w802285 {a b c a' b' c' : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a - a')
    (hb : (p : ℤ_[p]) ∣ b - b') (hc : (p : ℤ_[p]) ∣ c - c') :
    (p : ℤ_[p]) ∣ w163058 a b c - w163058 a' b' c' := by
  rw [← w993399, map_sub] at ha hb hc ⊢
  rw [sub_eq_zero] at ha hb hc ⊢
  simp only [w163058, map_sub, map_add, map_mul, map_pow, map_ofNat, ha, hb, hc]

private lemma w942815 (W : WeierstrassCurve ℤ_[p]) (r s t : ℤ_[p]) :
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₁ = W.a₁ + 2 * s ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₂ = W.a₂ - s * W.a₁ + 3 * r - s ^ 2 ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₃ = W.a₃ + r * W.a₁ + 2 * t ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₄ =
      W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t ∧
    ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₆ =
      W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ := by
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul, and_self]

private lemma w418852 {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : w022120 W 1 1 2 2 3)
    (hW' : w022120 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 2 3) :
    (p : ℤ_[p]) ∣ r ∧ (p : ℤ_[p]) ∣ s ∧ (p : ℤ_[p]) ^ 2 ∣ t := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := w942815 W r s t
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, w122372⟩, ⟨A₄, w445722⟩, ⟨w270243, w876055⟩⟩ := hW
  obtain ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩, ⟨B₃, w028606⟩, ⟨B₄, w654516⟩, ⟨w903183, w989705⟩⟩ := hW'
  rw [h₁, hA₁] at hB₁
  rw [h₂, hA₁, hA₂] at hB₂
  rw [h₃, hA₁, w122372] at w028606
  rw [h₄, hA₁, hA₂, w122372, w445722] at w654516
  rw [h₆, hA₁, hA₂, w122372, w445722, w876055] at w989705
  have e₁ := congrArg toZMod hB₁
  have e₃ := congrArg toZMod w028606
  have e₄ := congrArg toZMod w654516
  have e₆ := congrArg toZMod w989705
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, w308638] at e₁ e₃ e₄ e₆
  have hr : (p : ℤ_[p]) ∣ r := by
    rw [← w993399, ← pow_eq_zero_iff (n := 4) (by norm_num)]
    linear_combination (3 * toZMod r ^ 2 + 2 * toZMod s * toZMod t) * e₄ +
      2 * toZMod s * toZMod t ^ 2 * e₁ - 8 * toZMod r * e₆ - 4 * toZMod r * toZMod t * e₃
  obtain ⟨x, rfl⟩ := hr
  have e₂ := congrArg toZMod hB₂
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, w308638] at e₂ e₆
  have hs : (p : ℤ_[p]) ∣ s := by
    rw [← w993399, ← pow_eq_zero_iff (n := 2) (by norm_num)]
    linear_combination -e₂
  have ht : (p : ℤ_[p]) ∣ t := by
    rw [← w993399, ← pow_eq_zero_iff (n := 2) (by norm_num)]
    linear_combination -e₆
  obtain ⟨z, rfl⟩ := ht
  have hz : (p : ℤ_[p]) ∣ z ^ 2 := w989132 2
    (v := w270243 + x * A₄ + x ^ 2 * A₂ + x ^ 3 - z * A₃ - x * z * A₁ - w903183) (by linear_combination -w989705)
  rw [← w993399, map_pow, pow_eq_zero_iff two_ne_zero,
    w993399] at hz
  exact ⟨dvd_mul_right _ _, hs, by rw [pow_two]; exact mul_dvd_mul_left _ hz⟩

private lemma w432052 {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : w022120 W 1 1 2 2 3)
    (hW' : w022120 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 2 3)
    (h : (p : ℤ_[p]) ^ 7 ∣ w416330 W) :
    (p : ℤ_[p]) ^ 7 ∣ w416330 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) := by
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := w418852 hW hW'
  obtain ⟨_, h₂, _, h₄, h₆⟩ := w942815 W (p * x) (p * y) (p ^ 2 * z)
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, w122372⟩, ⟨A₄, w445722⟩, ⟨w270243, w876055⟩⟩ := hW
  set π : ℤ_[p] := (p : ℤ_[p])
  have hD : w416330 W = π ^ 6 * w163058 A₂ A₄ w270243 := by
    rw [w416330, w163058, hA₂, w445722, w876055]
    ring
  have hD' : w416330 ((⟨1, π * x, π * y, π ^ 2 * z⟩ : VariableChange ℤ_[p]) • W) =
      π ^ 6 * w163058 (A₂ + 3 * x + π * (-(y * A₁) - y ^ 2))
        (A₄ + 2 * x * A₂ + 3 * x ^ 2 + π * (-(y * A₃) - (z + x * y) * A₁ - 2 * y * z))
        (w270243 + x * A₄ + x ^ 2 * A₂ + x ^ 3 + π * (-(z * A₃) - z ^ 2 - x * z * A₁)) := by
    rw [w416330, w163058, h₂, h₄, h₆, hA₁, hA₂, w122372, w445722, w876055]
    ring
  have hT : w163058 (A₂ + 3 * x) (A₄ + 2 * x * A₂ + 3 * x ^ 2)
      (w270243 + x * A₄ + x ^ 2 * A₂ + x ^ 3) = w163058 A₂ A₄ w270243 := by
    simp only [w163058]
    ring
  have hp : (p : ℤ_[p]) ^ 6 ≠ 0 := pow_ne_zero 6 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [hD, pow_succ, mul_dvd_mul_iff_left hp] at h
  rw [hD', pow_succ]
  refine mul_dvd_mul_left _ ?_
  rw [← hT] at h
  refine (dvd_sub_left h).1 (w802285 ?_ ?_ ?_) <;>
    exact ⟨_, add_sub_cancel_left _ _⟩

private lemma w289543 {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (hW : w022120 W 1 1 2 3 4)
    (hW' : w022120 ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1 1 2 3 4)
    (h : (p : ℤ_[p]) ^ 2 ∣ W.a₂) :
    (p : ℤ_[p]) ^ 2 ∣ ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).a₂ := by
  have weaken {V : WeierstrassCurve ℤ_[p]} (hV : w022120 V 1 1 2 3 4) :
      w022120 V 1 1 2 2 3 :=
    ⟨hV.1, hV.2.1, hV.2.2.1, (pow_dvd_pow _ (by norm_num)).trans hV.2.2.2.1,
      (pow_dvd_pow _ (by norm_num)).trans hV.2.2.2.2⟩
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ := w418852 (weaken hW) (weaken hW')
  obtain ⟨_, h₂, _, h₄, h₆⟩ := w942815 W (p * x) (p * y) (p ^ 2 * z)
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, w122372⟩, ⟨A₄, w445722⟩, ⟨w270243, w876055⟩⟩ := hW
  obtain ⟨-, -, -, ⟨B₄, w654516⟩, ⟨w903183, w989705⟩⟩ := hW'
  rw [h₄, hA₁, hA₂, w122372, w445722] at w654516
  rw [h₆, hA₁, hA₂, w122372, w445722, w876055] at w989705
  have e₄ := w989132 2 (u := 2 * x * A₂ + 3 * x ^ 2)
    (v := B₄ - A₄ + y * A₃ + (z + x * y) * A₁ + 2 * y * z) (by linear_combination w654516)
  have e₆ := w989132 3 (u := x ^ 2 * A₂ + x ^ 3)
    (v := w903183 - w270243 - x * A₄ + z * A₃ + z ^ 2 + x * z * A₁) (by linear_combination w989705)
  rw [← w993399] at e₄ e₆
  simp only [map_add, map_mul, map_pow, map_ofNat] at e₄ e₆
  have hx : (p : ℤ_[p]) ∣ x := by
    rw [← w993399, ← pow_eq_zero_iff (n := 3) (by norm_num)]
    linear_combination toZMod x * e₄ - 2 * e₆
  obtain ⟨w, rfl⟩ := hx
  rw [h₂, hA₁, show ∀ a : ℤ_[p], a - p * y * (p ^ 1 * A₁) + 3 * (p * (p * w)) - (p * y) ^ 2 =
    a + p ^ 2 * (3 * w - y * A₁ - y ^ 2) from fun _ => by ring]
  exact dvd_add h (dvd_mul_right _ _)

theorem w604592 : w131688 := by
  intro p _ W W' ⟨r, s, t, hW'⟩
  subst hW'
  exact ⟨w432052, w289543⟩

end w387988.w007212
