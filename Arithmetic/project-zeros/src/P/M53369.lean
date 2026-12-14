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
  have hQ : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have w157548 : (i : ℤ) / (p ^ q : ℕ) = -H - 1 + (p ^ J * k : ℕ) :=
    le_antisymm (Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hQ).2 (by linarith)))
      ((Int.le_ediv_iff_mul_le hQ).2 (by linarith))
  rw [← Int.cast_natCast, ← Ring.choose_natCast, w403875 K p, w157548, w583052 K p _ hn]
  simp only [w615494]
  ring_nf

variable (T : w527648 M) (G : w067741 M) {w856118 : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem w936184 (h₁ : ∀ i, G.v269580 i ≤ w856118 i) (h₂ : ∀ i, w856118 i ≤ G.v269580 (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (w112245 : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.v494659 (H + 1))
    (w270582 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ w856118 H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).v945542 (G.v688623 (w615494 K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ w839332 G w856118 N := by
  rw [v747052.Sub.w457725]
  intro x hx
  rw [w690527] at hx ⊢
  obtain ⟨f, hf, hs⟩ := w754570.1 hx
  rw [w862226] at hf
  have hR' : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by simp [hR]
  have key := w322430 G h₁ h₂ (f := f) (c := w615494 K (-1) (-1) n) (T := N)
    (b := fun j : Fin (2 * T.R + d) => (((j : ℕ).choose (p ^ q * n) : ℕ) : K)) fun H hH j => by
      rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1)) with h | h
      · refine .inl (w319274 ((T.x₀.anti ?_).trans (w112245 H hH)) (hf.1 j).1)
        exact_mod_cast (by linarith : ((p ^ q : ℕ) * (H + 1) : ℤ) ≤ T.R - ((j : ℕ) : ℤ))
      rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) with h' | h'
      · exact .inr (.inr (w516705 p hn h h'))
      refine .inr (.inl (w319274 ((T.x'.anti ?_).trans (w270582 H hH)) (hf.1 j).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - ((2 * T.R + d - 1 - (j : ℕ) : ℕ) : ℤ) := by
        have e : ((2 * T.R + d - 1 - (j : ℕ) : ℕ) : ℤ) = 2 * T.R + d - 1 - (j : ℕ) := by have := j.isLt; omega
        linarith
      exact_mod_cast this
  rw [← hs, ← add_sub_cancel (co (p ^ q * n) f) ((G.v688623 _).1 _)]
  exact add_mem (w319274 le_sup_left (hf.2 _)) (w319274 le_sup_right key)
end Integer

theorem w685047 (f : M.tov747052.w775052) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.v945542 f ≤ P' ⊔ B) :
    w919496.rel (P.v945542 f : M.Sub Unit) P' ≤ w553964 P - w553964 Y + w553964 B := by
  have w498202 : Y.v945542 f ≤ P.v945542 f := (v747052.Sub.w702029 f).monotone_l hY
  have h₁ : w919496.rel (P.v945542 f : M.Sub Unit) (Y.v945542 f) = w553964 (P.v945542 f) - w553964 (Y.v945542 f) := by
    rw [w919496.rel, inf_eq_right.2 w498202]; rfl
  have h₂ : w919496.rel (Y.v945542 f : M.Sub Unit) P' ≤ w553964 B := by
    refine (w919496.w473026 h P').trans ?_
    rw [w919496.w759258, sup_right_comm, sup_idem, w230914, w230914]
    linarith [w617414 P' B]
  linarith [w919496.w668624 (P.v945542 f : M.Sub Unit) (Y.v945542 f) P', w454661 f hY]

theorem w408450 (R : ℕ) (z : M.F) (m : ℤ) :
    (w381057 R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  simp [w381057, w560912.w722726, w560912.w664324]
  norm_cast

theorem w057735 {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (w381057 R z).step m ≤ z.step m := by
  rw [w408450]
  split_ifs <;> simp_all; omega

theorem w159932 {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (w381057 R z).step m := by
  rw [w408450]
  split_ifs <;> simp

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
  try rw [show (1 : ℝ) - m = ((1 - m : ℤ) : ℝ) by push_cast; ring]
  rw [w408450, w408450]
  split_ifs <;> first | exact isCompl_top_bot | exact isCompl_bot_top | omega | skip
  rw [w560912.w927538 hΛ, w560912.w328518, w560912.w927538 hΛ]
  convert S.compl ((m : ℝ) / Λ) using 3
  push_cast; ring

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
  set T := S.w501155 hΛ R
  have w833291 : (0 : ℝ) < Λ := by positivity
  have hθ : 0 < θ := pos_of_mul_pos_right (by rw [← hW]; exact_mod_cast w783065) w833291.le
  have w196146 : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast w447747) w833291
  have w162299 : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast w447747
  have h₁ : ∀ i, S.G.v269580 i ≤ S.w856118 θ i := fun i => (S.lt i).le.trans (S.L'.anti (by linarith))
  have h₂ : ∀ i, S.w856118 θ i ≤ S.G.v269580 (i + 1) := fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge
  have w112245 : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ S.G.v494659 (H + 1) := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Finset.mem_Ico.1 hH).1 (Int.natCast_nonneg (p ^ q))
    refine (w057735 (R := R) (Λ • S.L₀) (by linarith)).trans_eq ?_
    rw [w560912.w927538 hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  have w270582 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ S.w856118 θ H := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt (Finset.mem_Ico.1 hH).2) (Int.natCast_nonneg (p ^ q))
    refine (w057735 (R := R) ((Λ • S.L').v933416 1) (by linarith)).trans_eq ?_
    rw [w560912.w328518, w560912.w927538 hΛ, w342987.w856118]
    congr 1
    push_cast
    rw [← Nat.cast_pow, hQ, hW]
    field_simp
    ring
  set F := ⌊(Λ : ℝ) * β⌋
  have w948087 : (F : ℝ) ≤ Λ * β := Int.floor_le _
  have w594631 : (Λ : ℝ) * β < F + 1 := Int.lt_floor_add_one _
  have := abs_le.1 (le_refl |F|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - F := ⟨_, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨a, ha, u, hu, hc⟩ := T.w610321 w573381 (s₀ := s₀) w783065 (show s₀ + 2 * W ≤ 4 * R by omega)
  have hl : (T.R : ℤ) - ((s₀ + a : ℕ) : ℤ) = F - a := by show (R : ℤ) - _ = _; push_cast; omega
  rw [w527648.v345744, hl] at hc
  have w010988 : S.L₁.step β ≤ T.P (F - a) := by
    refine (S.L₁.anti ?_).trans ((w560912.w927538 hΛ S.L₁ _).symm.le.trans (w159932 _ (by omega)))
    rw [div_le_iff₀ w833291]
    push_cast
    linarith [a.cast_nonneg (α := ℝ)]
  have w717890 : T.P (F - a - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
    refine (w057735 (R := R) (Λ • S.L₁) (by omega)).trans ?_
    rw [w560912.w927538 hΛ]
    refine S.L₁.anti ?_
    rw [le_div_iff₀ w833291, show (β - n * S.h - θ) * Λ = Λ * β - n * (Λ * S.h) - Λ * θ by ring, ← hQ, ← hW]
    have : (a : ℝ) + 1 ≤ W := by exact_mod_cast ha
    push_cast
    linarith
  have hY := w936184 p T S.G h₁ h₂ hn hR w112245 w270582 (d := u + 1) (by omega) (F - a)
  have key := w685047 _ (w589963 _ _) (hY.trans (sup_le_sup_right w717890 _))
  have mono := w919496.w473026 ((v747052.Sub.w702029 (S.G.v688623 (w615494 K (-1) (-1) n))).monotone_l w010988)
    (S.L₁.step (β - n * S.h - θ))
  have hcol := (le_div_iff₀' (by positivity)).2 hc
  linarith

end w342987
end w357961.w080701.w072085
