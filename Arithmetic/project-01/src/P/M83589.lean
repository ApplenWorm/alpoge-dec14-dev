module
public import P.M79652
public import P.M62924
public import P.M90612

@[expose] public section

namespace w439130.v875870
open w667230

theorem w713072 : w538305 := by
  intro hL k _ _ V ι t f hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact fun N => ⟨N, fun F _ _ _ P w hreg hb => ⟨hreg j, hb j⟩⟩
  | algebraMap c =>
    intro N
    obtain ⟨N', hN'⟩ := w538305.w297179 k c
    exact ⟨N', fun F _ _ _ P w _ _ => ⟨w956822 _ c, P.v728586 c ▸ hN' F w⟩⟩
  | add x y _ _ hx hy =>
    intro N
    obtain ⟨N₁, h₁⟩ := hx N
    obtain ⟨N₂, h₂⟩ := hy N
    refine ⟨2 * (N₁ * N₂), fun F _ _ _ P w hreg hb => ?_⟩
    obtain ⟨r₁, b₁⟩ := h₁ F P w hreg hb
    obtain ⟨r₂, b₂⟩ := h₂ F P w hreg hb
    obtain ⟨-, -, -, -, w081924⟩ := (hL F).1 w (P.v080867 x) (P.v080867 y)
    obtain ⟨h2, w839396, -, -⟩ := (hL F).2.1 w 2 (N₁ * N₂)
    obtain ⟨w092126, w840724, -, -⟩ := (hL F).2.1 w N₁ N₂
    have w938503 := ((hL F).2.1 w N₂ 1).1
    refine ⟨(w461946 P.pt).add_mem r₁ r₂, ?_⟩
    rw [P.w127389 r₁ r₂, w839396, w840724]
    refine w081924.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h2))
    exact max_le (b₁.trans (le_mul_of_one_le_right (zero_le_one.trans w092126) w938503))
      (b₂.trans (le_mul_of_one_le_left (zero_le_one.trans w938503) w092126))
  | mul x y _ _ hx hy =>
    intro N
    obtain ⟨N₁, h₁⟩ := hx N
    obtain ⟨N₂, h₂⟩ := hy N
    refine ⟨N₁ * N₂, fun F _ _ _ P w hreg hb => ?_⟩
    obtain ⟨r₁, b₁⟩ := h₁ F P w hreg hb
    obtain ⟨r₂, b₂⟩ := h₂ F P w hreg hb
    obtain ⟨hmul, -, hnn, -, -⟩ := (hL F).1 w (P.v080867 x) (P.v080867 y)
    obtain ⟨-, w840724, -, -⟩ := (hL F).2.1 w N₁ N₂
    have w092126 := ((hL F).2.1 w N₁ 1).1
    refine ⟨(w461946 P.pt).mul_mem r₁ r₂, ?_⟩
    rw [P.w289981 r₁ r₂, hmul, w840724]
    exact mul_le_mul b₁ b₂ ((hL F).1 w (P.v080867 y) 0).2.2.1 (zero_le_one.trans w092126)

end w439130.v875870
