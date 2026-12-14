import P.M07700
import P.M03077
import P.M19919
import P.M04784
import P.M17088

namespace w892023

open w217432 w239205 w123946 w242173.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : w870640} [NumberField M] {E : ℚ → w340002} {θ : w811617 n → w340002}
  {Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w829584 n)} {e : w340002 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (w811617 n)} {R : Finset (w811617 n)} {F : V n → ℂ}
set_option linter.unusedSectionVars false

def w073952 (Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w829584 n)) (g : v419327 M) (A : ℕ) : Prop :=
  ∀ y, A • y = 0 → Φ g y = y

theorem w863283 (h : w294945 E θ Φ) (g : v419327 M) {N : ℕ} (hN : N ≠ 0) : ∃ U, w140551 E θ g.1 N U ∧
    (∀ a : w811617 n, N • a ∈ w829584 n → Φ g a = U a) ∧
      ∀ A, A ∣ N → w073952 Φ g A → ∀ a, A • a ∈ w829584 n → U a - a ∈ w829584 n := by
  obtain ⟨U, u1, w780697⟩ := h.law g N hN
  refine ⟨U, u1, w780697, ?_⟩
  rintro A ⟨c, rfl⟩ f a ha
  rw [← QuotientAddGroup.eq_iff_sub_mem, ← w780697 a (by
    rw [mul_comm, mul_smul]; exact nsmul_mem ha c)]
  exact f _ ((QuotientAddGroup.eq_zero_iff (A • a)).2 ha)

theorem w234642 {A B : ℕ} (h : A ∣ B) {a : w811617 n} (ha : A • a ∈ w829584 n) : B • a ∈ w829584 n :=
  w264821.w935568 h ha

theorem w309150 (h : w294945 E θ Φ) {g : v419327 M} {m : ℕ} (hm : m ≠ 0) (f : w073952 Φ g (2 * m ^ 2))
    {a : w811617 n} (ha : m • a ∈ w829584 n) : g.1 (θ a) = θ a := by
  obtain ⟨U, u1, -, w991243⟩ := w863283 h g (N := 2 * m ^ 2) (by positivity)
  obtain ⟨y, w223984, y2, w501625⟩ := w286834 (h.w178655 2 le_rfl) hm (w991243 _ dvd_rfl f) ha
  rw [(u1.2 a (w234642 ⟨2 * m, by ring⟩ ha)).1, y2, (h.w178655 2 le_rfl).w443008 _ _ w223984, w501625, one_mul]

theorem w235576 {g : v419327 M} {A : ℕ} (hA : A ≠ 0) (h₁ : w073952 Φ g A)
    (h₂ : ∀ j, w073952 Φ g (2 ^ j)) (j : ℕ) : w073952 Φ g (A * 2 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, e, he⟩ := T.w459602.v804236 (r := 2) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have e1 : D = x • c • D + y • 2 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [e1, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 2 ^ (k + j) * c = e * (A * 2 ^ j) by
      rw [pow_add]; linear_combination 2 ^ j * he, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 2 ^ (k + j) = 2 ^ k * (A * 2 ^ j) by ring, mul_smul, h, smul_zero])]

theorem w343615 (h : w294945 E θ Φ) {A : ℕ} (hA : A ≠ 0) : ∃ (K : w870640) (_ : NumberField K) (le : M ≤ K),
    ∀ g : v419327 K, w073952 Φ (v163401 le g) A := by
  obtain ⟨S, hS⟩ := h.cont A hA
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set w340002)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  exact ⟨M ⊔ IntermediateField.adjoin ℚ (S : Set w340002), ⟨⟩, le_sup_left, fun g => hS _ fun t ht =>
    g.2 t (le_sup_right (a := M) (IntermediateField.subset_adjoin _ _ ht))⟩

theorem w274670 (h : w294945 E θ Φ) (k : w558391 e Ω c E θ) [Fact l.Prime] (h2 : ¬ l ∣ 2)
    (ι : w340002 →+* PadicAlgCl l) (u : ∀ g : v419327 M, w963085 ι 1 g.1 → ∀ j, w073952 Φ g (2 ^ j)) :
    ∃ a₀, 2 • a₀ ∈ w829584 n ∧ θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧
      ∃ b, 2 • b ∈ w829584 n ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖ := by
  obtain ⟨a₀, z0, w382937⟩ := (w973756 (h.w178655 2 le_rfl) ι).v928440 le_rfl (w417666 h2)
    (w191950 k.sg le_rfl e k.w456816 ι) fun N w314287 => by
      obtain ⟨K, _, le, hK⟩ := w343615 h (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, w288486, hρ⟩ := w663529.w739387 ι K
      refine ⟨ρ, w288486, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := w711555.w847113 K l ι (θ a) fun g hg =>
        w309150 h (g := v163401 le g) (m := N * 2 ^ j) (by positivity) (by
          rw [show 2 * (N * 2 ^ j) ^ 2 = 2 * N ^ 2 * 2 ^ (2 * j) by ring]
          exact w235576 (by positivity) (hK g) (u _ hg) _) ha
      by_cases w579066 : w = 0
      · left
        simpa [w579066] using hw
      · exact Or.inr (hw ▸ hρ w w579066)
  obtain ⟨b, w747348, w583709⟩ := (w382937 0).2
  rw [zero_add] at w583709
  refine ⟨b, w747348, fun d => z0 (norm_eq_zero.1 (by rw [← w583709, d, map_zero, norm_zero])), ?_⟩
  rwa [w583709]

end w892023
