import P.M92621
import P.M54537
set_option autoImplicit false
noncomputable section
namespace w249175.P.w782477
open Matrix w123946 w242173.K w872523.P.w515290 w249175.P.w538980
open w872523 (v930430)

theorem w793081 (d w k a c e e' : ℕ) (hd : 0 < d) (hk : k ≤ w * d) (hb : 1 ≤ a) (he : 9 * (1 + w) * (a + c) ≤ e) (w221971 : e ≤ e')
    (t : ℝ) (h : 1 ≤ (2 * ((w * d : ℕ) : ℝ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0)) :
    (2 * ((w * d : ℕ) : ℝ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0) ≤ (2 * (d : ℝ)) ^ e' * t := by
  simpa using w282520.w621021 0 d w k a a c e' hd hk le_rfl hb (he.trans w221971) t (by simpa using h)

theorem w075445 (m g : ℕ) (hm : 5 ≤ m) : 2 * (8 * g) ≤ ack m g := by
  have h := ack_add_one_sq_lt_ack_add_three 2 g
  rw [ack_two] at h
  exact le_trans (by nlinarith) (h.trans (ack_le_ack hm le_rfl))

theorem w006465 {E G : Type} [AddCommGroup E] [AddCommGroup G] {Λ : AddSubgroup E} {u : AddSubgroup (E × G)}
    (ker : ∀ z, (z, 0) ∈ u ↔ z ∈ Λ) (N : E →+ E) (hN : ∀ l ∈ Λ, N l ∈ Λ) {S : Set G}
    (h : ∀ a ∈ S, ∃ z, ∃ a' ∈ AddSubgroup.closure S, (z, a) ∈ u ∧ (N z, a') ∈ u) (z : E) (a : G)
    (ha : a ∈ AddSubgroup.closure S) (hz : (z, a) ∈ u) : ∃ a' ∈ AddSubgroup.closure S, (N z, a') ∈ u := by
  obtain ⟨w, a', h1, h2, h3⟩ : ∃ z, ∃ a' ∈ AddSubgroup.closure S, (z, a) ∈ u ∧ (N z, a') ∈ u := by
    clear hz
    induction ha using AddSubgroup.closure_induction with
    | mem a ha => exact h a ha
    | zero => exact ⟨0, 0, zero_mem _, zero_mem _, by rw [map_zero]; exact zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨z, a', h1, h2, h3⟩ := ha
      obtain ⟨w, b', w456038, w475049, w303567⟩ := hb
      exact ⟨z + w, a' + b', add_mem h1 w456038, add_mem h2 w475049, by rw [map_add]; exact add_mem h3 w303567⟩
    | neg a _ ha =>
      obtain ⟨z, a', h1, h2, h3⟩ := ha
      exact ⟨-z, -a', neg_mem h1, neg_mem h2, by rw [map_neg]; exact neg_mem h3⟩
  have := add_mem ((ker _).2 (hN _ ((ker (z - w)).1 (by simpa using sub_mem hz h2)))) h3
  exact ⟨a', h1, by simpa using this⟩

theorem w111197 {h : ℕ} {W N : w810138.w300491 h} (hN : ∀ a ∈ w239205.T.w433119 h, ∃ a' ∈ w239205.T.w433119 h, w443008 W a' = N *ᵥ w443008 W a) :
    ∃ y : w811617 (Fin h) →ₗ[ℚ] w811617 (Fin h), (∀ a, w443008 W (v382633 (y a)) = N *ᵥ w443008 W (v382633 a)) ∧ ∀ l ∈ w829584 (Fin h), y l ∈ w829584 (Fin h) := by
  have key : ∀ k : w810138.w613553 h, ∃ m : w810138.w613553 h → ℤ, (w810138.w805591 W *ᵥ fun i => (m i : ℂ)) = (N * w810138.w805591 W) *ᵥ Pi.single k 1 := fun k => by
    obtain ⟨_, m, e⟩ := hN _ (w239205.T.w407663.w803498.2 (w663529.w495393.1 (w648181.2 ⟨Pi.single k 1, rfl⟩)))
    obtain ⟨l, rfl⟩ := w239205.T.w407663.w803498.1 m
    have e1 : w502884 l = v054026 fun i => ((Sum.elim l.2 (-l.1) i : ℤ) : ℝ) := by ext <;> simp [v054026, w502884]
    rw [e1, w676205, w105844, mulVec_mulVec] at e
    refine ⟨Sum.elim l.2 (-l.1), Eq.trans ?_ (e.trans ?_)⟩
    · simp only [Complex.ofReal_intCast]
    · congr 1
      ext i
      by_cases q : i = k <;> simp [Pi.single_apply, q]
  choose m hm using key
  have e : w810138.w805591 W * v930430 ℂ (of m)ᵀ = N * w810138.w805591 W := by
    ext i k
    have := congrFun (hm k) i
    rw [mulVec_single_one] at this
    exact this
  refine ⟨v858588 (of m)ᵀ, fun a => ?_, w978296 _⟩
  obtain ⟨y, rfl⟩ := co.surjective a
  rw [w865496, w105844, w105844, mulVec_mulVec, ← e, ← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec, dotProduct]

end w249175.P.w782477
