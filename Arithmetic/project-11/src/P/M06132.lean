import P.M62208

section

namespace w403962.w179356.v298554.w919207
open w702762 _root_.w351061

theorem w008499 (h x : ℕ) : w719260 h x + 1 ≤ w719260 h (x + 1) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    show 2 ^ w719260 h x + 1 ≤ 2 ^ w719260 h (x + 1)
    have h₁ : 1 ≤ 2 ^ w719260 h x := Nat.one_le_two_pow
    have h₂ : 2 ^ (w719260 h x + 1) ≤ 2 ^ w719260 h (x + 1) := Nat.pow_le_pow_right two_pos ih
    rw [pow_succ] at h₂
    omega

theorem w834081 {h x y : ℕ} (hxy : x ≤ y) : w719260 h x ≤ w719260 h y := by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem w742445 (h x : ℕ) : x ≤ w719260 h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

theorem w614129 (h x : ℕ) : w719260 (h + 2) x ^ 2 ≤ w719260 (h + 2) (x + 1) := by
  show (2 ^ w719260 (h + 1) x) ^ 2 ≤ 2 ^ w719260 (h + 1) (x + 1)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  show 2 ^ w719260 h x * 2 ≤ 2 ^ w719260 h (x + 1)
  rw [← pow_succ]
  exact Nat.pow_le_pow_right two_pos (w008499 h x)

theorem w283457 (g : ℕ) : w289005 (fun g => w719260 6 (7 * (g + 4) ^ 4)) g ≤
    w719260 6 ((g + 2) ^ 27) := by
  show w719260 6 (7 * ((g + 1) ^ 3 + 4) ^ 4) ≤ w719260 6 ((g + 2) ^ 27)
  refine w834081 ?_
  have hy : 2 ≤ g + 2 := Nat.le_add_left 2 g
  have h₁ : (g + 1) ^ 3 + 4 ≤ (g + 2) ^ 3 := by ring_nf; omega
  have h₂ : 8 ≤ (g + 2) ^ 3 := by simpa using Nat.pow_le_pow_left hy 3
  have h₃ : (g + 2) ^ 15 ≤ (g + 2) ^ 24 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 7 * ((g + 1) ^ 3 + 4) ^ 4 ≤ (g + 2) ^ 3 * ((g + 2) ^ 3) ^ 4 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h₁ 4)
    _ = (g + 2) ^ 15 := by ring
    _ ≤ (g + 2) ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem w444003 (g : ℕ) :
    w026530 (w289005 fun g => w719260 6 (7 * (g + 4) ^ 4)) g ≤ w719260 6 ((g + 2) ^ 27) := by
  show (g + 1) ^ (g + 3) * w719260 6 (7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4) ≤ w719260 6 ((g + 2) ^ 27)
  have hb : (g ^ 2 + 1) ^ 3 + 4 ≤ (g + 2) ^ 6 := by
    have h₁ : (g ^ 2 + 1) ^ 3 + 4 ≤ (g ^ 2 + 4) ^ 3 := by ring_nf; omega
    have h₂ : g ^ 2 + 4 ≤ (g + 2) ^ 2 := by ring_nf; omega
    calc (g ^ 2 + 1) ^ 3 + 4 ≤ ((g + 2) ^ 2) ^ 3 := h₁.trans (Nat.pow_le_pow_left h₂ 3)
      _ = (g + 2) ^ 6 := by ring
  have hx : 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 + 1 ≤ (g + 2) ^ 27 := by
    have hy : 2 ≤ g + 2 := Nat.le_add_left 2 g
    have h₂ : 8 ≤ (g + 2) ^ 3 := by simpa using Nat.pow_le_pow_left hy 3
    have h₃ : 1 ≤ (g + 2) ^ 24 := Nat.one_le_pow _ _ (by omega)
    calc 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 + 1 ≤ 7 * ((g + 2) ^ 6) ^ 4 + (g + 2) ^ 24 :=
          Nat.add_le_add (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hb 4)) h₃
      _ = 8 * (g + 2) ^ 24 := by ring
      _ ≤ (g + 2) ^ 3 * (g + 2) ^ 24 := Nat.mul_le_mul_right _ h₂
      _ = (g + 2) ^ 27 := by ring
  have ha : (g + 1) * (g + 3) ≤ 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 := by
    have h₁ : g ^ 2 + 1 ≤ (g ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h₂ : (g ^ 2 + 1) ^ 3 + 4 ≤ ((g ^ 2 + 1) ^ 3 + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
    nlinarith
  generalize 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 = x at hx ha
  have hp : (g + 1) ^ (g + 3) ≤ w719260 6 x := by
    have h₁ : (g + 1) ^ (g + 3) ≤ 2 ^ ((g + 1) * (g + 3)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    have h₂ : 2 ^ ((g + 1) * (g + 3)) ≤ 2 ^ w719260 5 x :=
      Nat.pow_le_pow_right two_pos (ha.trans (w742445 5 x))
    exact h₁.trans h₂
  calc (g + 1) ^ (g + 3) * w719260 6 x ≤ w719260 6 x * w719260 6 x := Nat.mul_le_mul_right _ hp
    _ = w719260 (4 + 2) x ^ 2 := (sq _).symm
    _ ≤ w719260 (4 + 2) (x + 1) := w614129 4 x
    _ ≤ w719260 6 ((g + 2) ^ 27) := w834081 hx

theorem w218012 {G G' : ℕ → ℕ} (hf : ∀ g, w289005 G g ≤ G' g)
    (ht : ∀ g, w026530 (w289005 G) g ≤ G' g) (core : w077639 G) :
        w179356.w932337 G' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := w179356.v534810.w067306 core
  exact ⟨fun g d hd m hm => w179356.v534810.w431476 (h₁ g d hd m hm) subset_rfl
    (w179356.w024301 (hf g) (Nat.cast_nonneg m) _), fun g d hd D hD =>
    w179356.v534810.w431476 (h₂ g d hd D hD) subset_rfl (w179356.w024301 (hf g)
        (Nat.cast_nonneg D) _), fun g d hd X
    hX => w179356.v534810.w431476 (h₃ g d hd X hX) subset_rfl
        (w179356.w024301 (hf g) (zero_le_one.trans hX) _),
        fun g d a hd ha X hX => w179356.v534810.w431476 (h₄ g d a hd ha X hX) subset_rfl
            (w179356.w024301 (hf g) (zero_le_one.trans hX) _),
    fun g l hl hg K _ _ hK => (h₅ g l hl hg K hK).trans
        (w179356.w024301 (ht g) (abs_nonneg _) _)⟩

end w403962.w179356.v298554.w919207

namespace w403962.w179356.v298554

theorem w155617 : w919207 :=
  w919207.w218012 w919207.w283457
      w919207.w444003

end w403962.w179356.v298554
