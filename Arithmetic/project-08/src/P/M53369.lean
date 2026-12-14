module

public import P.M17080
public import P.M39429
public import P.M49038
public import P.M55099
public import P.M33961

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace w357961.w080701.w072085
open w904492 w322504 w903466
variable {K : Type} [Field K] {M : w322504.{0} K}

section Integer
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem w516705 {q J k n i : ℕ} (hn : n < p ^ J) {H : ℤ}
    (h₁ : (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1) ≤ (i : ℤ)) (h₂ : (i : ℤ) < (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) :
    ((i.choose (p ^ q * n) : ℕ) : K) = w615494 K (-1) (-1) n H := by
  have hq : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have w157548 : (i : ℤ) / (p ^ q : ℕ) = -1 * H + -1 + (p ^ J * k : ℕ) :=
    (Int.ediv_eq_iff_of_pos hq).2 ⟨by linarith, by linarith⟩
  rw [w615494, ← w583052 K p _ hn k, ← w157548, ← w403875, Ring.choose_natCast, Int.cast_natCast]

variable (T : w527648 M) (G : w067741 M) {w856118 : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem w936184 (h₁ : ∀ i, G.v269580 i ≤ w856118 i) (h₂ : ∀ i, w856118 i ≤ G.v269580 (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (w112245 : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.v494659 (H + 1))
    (w270582 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ w856118 H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).v945542 (G.v688623 (w615494 K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ w839332 G w856118 N := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hy⟩ := w754570.1 (w690527.1 hy)
  obtain ⟨hf, w734129⟩ := w862226.1 hf
  have w757149 : (G.v688623 (w615494 K (-1) (-1) n)).1 (∑ i, f i) - co (p ^ q * n) f ∈ v602622 (w839332 G w856118 N) := by
    refine w322430 G h₁ h₂ fun H hH i => ?_
    have w184270 : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by exact_mod_cast hR
    rcases le_or_gt ((p ^ q : ℕ) * (H + 1) : ℤ) (T.R - i) with hi | hi
    · exact .inl (w319274 ((T.x₀.anti (by exact_mod_cast hi)).trans (w112245 H hH)) (hf i).1)
    rcases le_or_gt (T.R - i + d : ℤ) ((p ^ q : ℕ) * H + W) with hi' | hi'
    · refine .inr (.inl (w319274 ((T.x'.anti ?_).trans (w270582 H hH)) (hf i).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - (2 * T.R + d - 1 - i : ℕ) := by have := i.2; omega
      exact_mod_cast this
    · have : (d : ℤ) ≤ W := by exact_mod_cast hd
      exact .inr (.inr (w516705 p hn (by linarith) (by linarith)))
  have := add_mem (w319274 (le_sup_left (b := w839332 G w856118 N)) (w734129 (p ^ q * n))) (w319274 le_sup_right w757149)
  rwa [add_sub_cancel, hy] at this
end Integer

theorem w685047 (f : M.tov747052.w775052) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.v945542 f ≤ P' ⊔ B) :
    w919496.rel (P.v945542 f : M.Sub Unit) P' ≤ w553964 P - w553964 Y + w553964 B := by
  refine (w919496.w668624 (L := M.Sub Unit) _ (Y.v945542 f) _).trans (add_le_add ?_ ?_)
  · rw [w919496.rel, inf_eq_right.2 (v747052.Sub.w316784 f hY)]
    exact w454661 f hY
  · refine (w919496.w473026 h _).trans ?_
    rw [w919496.w759258, sup_right_comm, sup_idem, w230914, w230914]
    linarith [w617414 P' B]

theorem w408450 (R : ℕ) (z : M.F) (m : ℤ) :
    (w381057 R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  rw [w381057, w560912.w722726, w560912.w664324]
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast]
  norm_cast

theorem w057735 {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (w381057 R z).step m ≤ z.step m := by
  rw [w408450, ite_eq_right h.not_ge]
  split_ifs
  exacts [le_rfl, bot_le]

theorem w159932 {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (w381057 R z).step m := by
  rw [w408450, ite_eq_left h]
  split_ifs
  exacts [le_top, le_rfl]

structure w342987 (M : w322504.{0} K) where
  L₀ : M.F
  L' : M.F
  L₁ : M.F
  G : w067741 M
  h : ℝ
  compl : ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge : ∀ i : ℤ, G.v494659 i = L₀.step (i * h)
  lt : ∀ i : ℤ, G.v269580 i = L'.step (-(i * h))

namespace w342987
variable (S : w342987 M)

theorem w604776 {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) (m : ℤ) :
    IsCompl ((w381057 R (Λ • S.L₀)).step m) ((w381057 R ((Λ • S.L').v933416 1)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, w408450, w408450]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), w560912.w328518,
      w560912.w927538 hΛ, w560912.w927538 hΛ, show (((1 - m : ℤ) : ℝ) - 1) / Λ = -(m / Λ) by push_cast; ring]
    exact S.compl _
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def w501155 {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) : w527648 M :=
  ⟨w381057 R (Λ • S.L₀), w381057 R ((Λ • S.L').v933416 1), w381057 R (Λ • S.L₁), R, w179018 _ _,
    w179018 _ _, w179018 _ _, S.w604776 hΛ R⟩

def w856118 (θ : ℝ) (H : ℤ) : M.Sub Unit := S.L'.step (-(H * S.h + θ))

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K]

theorem w687889 {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ} (hQ : ((p ^ q : ℕ) : ℝ) = Λ * S.h)
    (hW : (W : ℝ) = Λ * θ) (w783065 : 0 < W) (w447747 : W ≤ p ^ q) (hn : n < p ^ J) (hR : R = p ^ q * (p ^ J * k))
    (hN : (p ^ q : ℕ) * N ≤ R) (hβ : |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R) {v : K × K} (w573381 : v ≠ 0) :
    w919496.rel ((S.L₁.step β).v945542 (S.G.v688623 (w615494 K (-1) (-1) n)) : M.Sub Unit) (S.L₁.step (β - n * S.h - θ)) ≤
      (w225675 (S.w501155 hΛ R).x₁ ^ 2 - w225675 ((S.w501155 hΛ R).v319415.v565840.v892529 v) ^ 2) / 2 / W ^ 2 + w553964 (w839332 S.G (S.w856118 θ) N) := by
  have w282278 : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΛ)
  have w662329 : 0 ≤ θ := (mul_nonneg_iff_of_pos_left w282278).1 (hW ▸ W.cast_nonneg)
  have w916853 : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast w447747) w282278
  have w571086 : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast w783065.trans_le w447747
  have w162299 : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast w447747
  obtain ⟨hβ₁, w791227⟩ := abs_le.1 (le_refl |⌊Λ * β⌋|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - ⌊Λ * β⌋ := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  set T := S.w501155 hΛ R with hT
  obtain ⟨a, ha, u, hu, hcol⟩ := T.w610321 w573381 (s₀ := s₀) w783065 (show _ ≤ 4 * R by omega)
  set l : ℤ := T.R - (s₀ + a : ℕ) with hl
  have hl' : l = ⌊Λ * β⌋ - a := by rw [hl, Nat.cast_add, hs₀, show T.R = R from rfl]; ring
  have main := w936184 p T S.G (w856118 := S.w856118 θ) (N := N) (W := W)
    (fun i => (S.lt i).le.trans (S.L'.anti (by linarith)))
    (fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge) hn hR
    (fun H hH => ?_) (fun H hH => ?_) (Nat.succ_le_of_lt hu) l
  · have low : S.L₁.step β ≤ T.P l := by
      refine le_trans ?_ (w159932 (Λ • S.L₁) (by omega))
      rw [w560912.w927538 hΛ]
      refine S.L₁.anti ((div_le_iff₀' w282278).2 (le_trans ?_ (Int.floor_le _)))
      exact_mod_cast (by omega : l ≤ ⌊Λ * β⌋)
    have high : T.P (l - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
      refine (w057735 (Λ • S.L₁) (by omega)).trans ?_
      rw [w560912.w927538 hΛ]
      refine S.L₁.anti ((le_div_iff₀' w282278).2 ?_)
      have : ((⌊Λ * β⌋ + 1 - W : ℤ) : ℝ) ≤ l := by exact_mod_cast (by omega : ⌊Λ * β⌋ + 1 - W ≤ l)
      have := Int.lt_floor_add_one (Λ * β)
      rw [Int.cast_sub, Int.cast_natCast, Nat.cast_mul, hQ]
      push_cast at *
      linarith
    refine (w919496.w473026 (v747052.Sub.w316784 _ low) _).trans ((w919496.w895721 _ high).trans
      ((w685047 _ (w589963 _ _) main).trans (add_le_add ?_ le_rfl)))
    exact (le_div_iff₀' (by positivity)).2 hcol
  · have hH := Finset.mem_Ico.1 hH
    refine (w057735 (Λ • S.L₀) (by nlinarith)).trans (le_of_eq ?_)
    rw [w560912.w927538 hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  · have hH := Finset.mem_Ico.1 hH
    refine (w057735 _ (by nlinarith)).trans (le_of_eq ?_)
    rw [w560912.w328518, w560912.w927538 hΛ, w856118, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, hQ, hW]
    congr 1
    field_simp
    simp

end w342987
end w357961.w080701.w072085
