import P.M27224
import P.M06476

namespace w595962

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

theorem w715752.mono (h : w715752 j N) (le : N ≤ k) : w715752 j k := by
  intro F hF
  obtain ⟨a, b, ne, h⟩ := h (fun i => F (i.castLE (Nat.succ_le_succ le))) fun i => hF _
  exact ⟨_, _, fun h => ne (Fin.castLE_injective _ h), h⟩

theorem w687449.mono (h : w687449 j E t) (le : t ≤ k) : w687449 j E k := by
  intro T hT
  obtain ⟨n, hn, h⟩ := h T hT
  refine ⟨n, hn, AddSubgroup.closure_mono (fun S hS => ?_) h⟩
  exact ⟨hS.1, hS.2.trans (by exact_mod_cast le)⟩

theorem w359516 (c : w701240) (s : v593376) (f : v409455) : w810812 := by
  obtain ⟨C, hC, c⟩ := c
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨F, hF, f⟩ := f
  refine ⟨fun n => F (S (C n + 16 * n) + 16 * n), by fun_prop, fun n K _ A σ U t u hK hd good hu => ?_⟩
  obtain ⟨Ω, fac, w312980⟩ := c n K A σ U t u hK hd good hu
  obtain ⟨j, w443008, pr⟩ := w974556 fac.1
  have card : Fintype.card (Fin (8 * w807688.dim A) ⊕ Fin (8 * w807688.dim A)) ≤ 16 * n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have span := s _ j _ (C n + 16 * n) (card.trans (Nat.le_add_left _ _)) pr
    ((w312980 j w443008).mono (Nat.le_add_right _ _))
  exact fac.w306530 w443008 (Nat.factorial_ne_zero _)
    (f _ j _ _ (card.trans (Nat.le_add_left _ _)) pr (span.mono (Nat.le_add_right _ _)))

theorem w967771 (p : w810812) (c : w234970) : w386301 := by
  obtain ⟨H, hH, p⟩ := p
  obtain ⟨B, hB, c⟩ := c
  have ex : ∀ n g, ∃ S : Finset (AddSubgroup (Fin g → ℂ)), S.card ≤ B (n + H n) ∧ (g ≤ n →
      ∀ Λ, w159591 (n + H n) Λ → ∃ Λ' ∈ S, w489685 Λ Λ') := by
    intro n g
    by_cases h : g ≤ n
    · obtain ⟨S, h1, h2⟩ := c (n + H n) g (h.trans (Nat.le_add_right _ _))
      exact ⟨S, h1, fun _ => h2⟩
    · exact ⟨∅, Nat.zero_le _, fun h' => absurd h' h⟩
  choose S card all using ex
  refine ⟨fun n => B (n + H n), by fun_prop, fun n => ⟨S n, card n, fun K _ A σ U t u hK hd good hu => ?_⟩⟩
  obtain ⟨Ω, N, sg, det, h1, h2⟩ := p n K A σ U t u hK hd good hu
  refine all n _ hd _ ⟨K, inferInstance, A, σ, U, t, u, Ω, N, rfl,
    ⟨hK.1.trans (Nat.le_add_right _ _), hK.2.trans (Nat.le_add_right _ _)⟩,
    fun w E h => good w E (lt_of_le_of_lt (Nat.le_add_right _ _) h), hu, sg, det, h1, fun z hz => ?_, rfl⟩
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (H n) n)
  have h3 : u ((H n).factorial • N *ᵥ z) = 0 := h2 z hz
  rw [map_nsmul] at h3
  rw [hq, mul_nsmul, h3, nsmul_zero]

end w595962
