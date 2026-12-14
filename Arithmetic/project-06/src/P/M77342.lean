import P.M05927
import P.M83746

noncomputable section
namespace w439130.w335420
open NumberField w439130.v875870 w439130.v875870.w604267 w439130.V.w121505 w439130.w056610.w637777

namespace w380228

theorem w692141 {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : w662566 e err)
    (he : ∀ g n d, e g n d ≤ e' g n d) (w032394 : ∀ g n d L, 0 ≤ L → err g n d L ≤ err' g n d L) :
    w662566 e' err' := by
  intro g n k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  exact (h g n k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp (w211533 (he _ _ _))
    fun hb b T Y W c u v w113067 hc => (hb b T Y W c u v w113067 hc).trans
      (add_le_add le_rfl (w032394 _ _ _ _ (w441119 F)))

theorem w994907 {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} {e' : ℕ → ℕ → ℕ} {err' : ℕ → ℕ → ℝ → ℝ}
    (h : w662566 e err) (he : ∀ g d, e g g d ≤ e' g d) (w032394 : ∀ g d L, 0 ≤ L → err g g d L ≤ err' g d L) :
    w604267.w253412 e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  exact (h g g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp (w211533 (he _ _))
    fun hb b T Y W c u v w113067 hc => (hb b T Y W c u v w113067 hc).trans
      (add_le_add le_rfl (w032394 _ _ _ (w441119 F)))

theorem w097695 {a b : ℕ} (L : ℝ) (h : a ≤ b) : L + a ≤ L + b := by
  gcongr

theorem w595501 (N : ℕ) : Real.log N ≤ Nat.log 2 N + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h₁ : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
  have h₂ := Real.log_le_log (by exact_mod_cast hN) h₁
  rw [Real.log_pow] at h₂
  have h₃ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h₄ : (0 : ℝ) ≤ (Nat.log 2 N + 1 : ℕ) := Nat.cast_nonneg _
  have h₅ := mul_le_mul_of_nonneg_left h₃ h₄
  push_cast at h₂ h₅
  linarith

theorem w532659 (s N d : ℕ) :
    (d : ℝ) + d * (1 + 2 * Real.log N) ≤ d * ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := by
  have h := w595501 N
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hc : (2 : ℝ) + 2 * Real.log N ≤ ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := by
    push_cast
    linarith
  calc (d : ℝ) + d * (1 + 2 * Real.log N) = d * (2 + 2 * Real.log N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d)

theorem w228978 {X T Y d : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : X + T ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + d * T ≤ (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : (d : ℝ) * (1 + Real.log d) ^ X + L ≤ d * (1 + Real.log d) ^ Y + L := by
    have := pow_le_pow_right₀ hc (show X ≤ Y by omega)
    gcongr
  have h2 : (d : ℝ) ≤ d * (1 + Real.log d) ^ Y + L :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_right (Nat.cast_nonneg d) (one_le_pow₀ hc)) hL
  have h3 : (X : ℝ) + T ≤ Y := by exact_mod_cast h
  generalize (d : ℝ) * (1 + Real.log d) ^ Y + L = M at h1 h2
  have hM : 0 ≤ M := (Nat.cast_nonneg d).trans h2
  rw [mul_comm (d : ℝ) T]
  calc _ ≤ X * M + T * M := by gcongr
    _ = (X + T) * M := by ring
    _ ≤ _ := by gcongr

theorem w485555 {S Y s x d : ℕ} (h : S + (d + 1) * (s + x + 4) ≤ Y) : S + s ≤ Y := by
  have h₁ : s ≤ (d + 1) * (s + x + 4) := (show s ≤ s + x + 4 by omega).trans (Nat.le_mul_of_pos_left _ d.succ_pos)
  generalize (d + 1) * (s + x + 4) = M at h h₁
  omega

theorem w575729 {S Y s N d : ℕ} {L : ℝ} (h : S + (d + 1) * (s + 2 * Nat.log 2 N + 4) ≤ Y) :
    L + S + d * (1 + 2 * Real.log N) ≤ L + Y := by
  have h₁ := w532659 s N d
  have h₂ : ((S + (d + 1) * (s + 2 * Nat.log 2 N + 4) : ℕ) : ℝ) ≤ Y := by exact_mod_cast h
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ] at h₂
  have hc : (0 : ℝ) ≤ ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  generalize ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) = c at h₁ h₂ hc
  nlinarith

theorem w400411 {X Y s x : ℕ} (h : X + (s + x + 4) ≤ Y) : X + s ≤ Y := by
  omega

theorem w035349 {X Y s N d : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : X + (s + 2 * Nat.log 2 N + 4) ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + d + d * (1 + 2 * Real.log N) ≤
      (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have h₁ := w228978 (d := d) hL h
  have h₂ := w532659 s N d
  linarith

theorem w100030 (hB : w978942)
    (h : w662566 (fun g n d => w160121 (g + d) (w362116 g n) + size (v301926 g + w353121 (v301926 g) 3))
      fun g n d L => L + w160121 (g + d) (w362116 g n) + d * (1 + 2 * Real.log (w815504 g : ℕ))) :
    w335420.w182471 :=
  w692141 h (fun g n d => w485555 (hB g n d).2.1) fun g n d _ _ => w575729 (hB g n d).2.1

theorem w053510 {F : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hFG : ∀ g d, F (g + d) g ≤ G (g + d))
    (h : w662566 (fun g n d => F (g + d) n) fun g n d L => L + F (g + d) n) : w532780 G :=
  w994907 h hFG fun g d L _ => w097695 L (hFG g d)

theorem w101746 (hB : w978942)
    (h : w662566 (fun g n _ => w548268 g n + size (v301926 g + w353121 (v301926 g) 3)) fun g n d L =>
      w548268 g n * (d * (1 + Real.log d) ^ w548268 g n + L) + d + d * (1 + 2 * Real.log (w815504 g : ℕ))) :
    w432065 :=
  w692141 h (fun g n d => w400411 (hB g n d).1) fun g n d _ hL => w035349 hL (hB g n d).1

end w380228

open w380228 in
theorem w323511 : w380228 := fun hB =>
  ⟨fun h => have hS := w100030 hB h
    ⟨hS, w053510 (F := w323711) (G := w995611) (fun g d => (hB g g d).2.2) hS⟩, w101746 hB⟩

end w439130.w335420
