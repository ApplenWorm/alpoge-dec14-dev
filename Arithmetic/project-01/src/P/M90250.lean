import P.M21329

noncomputable section
namespace w439130.V.w121505
open NumberField Module w439130.V.w618655 w439130.v875870
open w351061 (w719260)

namespace w805642

private theorem w211533 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem w781743 {e e' : ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℝ → ℝ} (h : w253412 e err)
    (he : ∀ g d, e g d ≤ e' g d) (w032394 : ∀ g d L, 1 ≤ d → 0 ≤ L → err g d L ≤ err' g d L) :
    w253412 e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (w211533 (he _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (w032394 _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem w692141 {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : w662566 e err)
    (he : ∀ g j d, e g j d ≤ e' g j d) (w032394 : ∀ g j d L, 1 ≤ d → 0 ≤ L → err g j d L ≤ err' g j d L) :
    w662566 e' err' := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (w211533 (he _ _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (w032394 _ _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem w113725 (n : ℕ) : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le

private theorem w839662 {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    2 ^ x + 2 ^ y ≤ 2 ^ (x + y) := by
  have h1 : 2 ≤ 2 ^ x := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hx
  have h2 : 2 ≤ 2 ^ y := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hy
  rw [pow_add]
  nlinarith

private theorem w742445 : ∀ (h x : ℕ), x ≤ w719260 h x
  | 0, _ => le_rfl
  | h + 1, x => (w742445 h x).trans (w113725 _)

private theorem w834081 : ∀ (h : ℕ) {x y : ℕ}, x ≤ y → w719260 h x ≤ w719260 h y
  | 0, _, _, hxy => hxy
  | h + 1, _, _, hxy => Nat.pow_le_pow_right (by norm_num) (w834081 h hxy)

private theorem w808776 :
    ∀ (h : ℕ) {x y : ℕ}, 1 ≤ x → 1 ≤ y → w719260 h x + w719260 h y ≤ w719260 h (x + y)
  | 0, _, _, _, _ => le_rfl
  | h + 1, x, y, hx, hy =>
    (w839662 (hx.trans (w742445 h x)) (hy.trans (w742445 h y))).trans
      (Nat.pow_le_pow_right (by norm_num) (w808776 h hx hy))

private theorem w330816 (h : ℕ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    w719260 (h + 1) x * w719260 (h + 1) y ≤ w719260 (h + 1) (x + y) := by
  change 2 ^ w719260 h x * 2 ^ w719260 h y ≤ 2 ^ w719260 h (x + y)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (w808776 h hx hy)

private theorem w584259 (h x : ℕ) : w719260 (h + 1) x = w719260 h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (2 ^ ·) ih

private theorem w158322 (x : ℕ) : w719260 5 x = w719260 4 (2 ^ x) := w584259 4 x

private theorem w859535 (g k : ℕ) : 1 ≤ w353121 g k := by
  have : 0 < w353121 g k := by unfold w353121; positivity
  omega

private theorem w949211 {g b : ℕ} (h : g ≤ b) :
    10 ^ 4 * (b + 1) ^ 3 + w353121 g 5 + w353121 g 4 + 2 * b + 160 ≤ 2 * 10 ^ 15 * (b + 1) ^ 5 := by
  unfold w353121
  have hq : 1000 * (g + 1) ≤ 1000 * (b + 1) := by omega
  have hb : b ≤ b + 1 := by omega
  have hp : 1 ≤ b + 1 := by omega
  generalize b + 1 = p at hq hb hp ⊢
  have h5 : (1000 * (g + 1)) ^ 5 ≤ 1000 ^ 5 * p ^ 5 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 5
  have h4 : (1000 * (g + 1)) ^ 4 ≤ 1000 ^ 4 * p ^ 4 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 4
  have w238474 : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have w329684 : p ^ 3 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have w147580 : p ≤ p ^ 5 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 5 by norm_num)
  nlinarith

private theorem w720952 {z z' x y j n : ℕ} (hz : 1 ≤ z) (hz' : 1 ≤ z') (he : z + z' = Nat.log 2 (j + 1) * x + y)
    (h : x + y ≤ n) : w719260 4 z + w719260 4 z' ≤ w719260 3 ((j + 2) ^ n) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 2 := (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
  refine (w808776 4 hz hz').trans ?_
  rw [he, w584259 3]
  refine w834081 3 (le_trans ?_ (Nat.pow_le_pow_right (by omega) h))
  rw [pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (Nat.pow_le_pow_left (by omega) _)

private theorem w367510 {u c e y j : ℕ} (he : 1 ≤ e) (h : u + (c + 2) + e ≤ y) :
    w719260 4 (2 ^ u * (2 ^ c + (Nat.log 2 (j + 1) + 1) + 1)) + w719260 4 e ≤ w719260 3 ((j + 2) ^ 2 ^ y) := by
  refine w720952 (x := 2 ^ u) (y := 2 ^ u * (2 ^ c + 2) + e) (Nat.one_le_iff_ne_zero.mpr (by positivity)) he
    (by ring) ?_
  have h1 : 2 ^ u + 2 ^ u * (2 ^ c + 2) ≤ 2 ^ (u + (c + 2)) := by
    have : 0 < 2 ^ c := by positivity
    rw [pow_add, pow_add]
    nlinarith [Nat.zero_le (2 ^ u), Nat.mul_le_mul_left (2 ^ u) this]
  calc _ ≤ 2 ^ (u + (c + 2)) + 2 ^ e := by
        have := w113725 e
        omega
    _ ≤ 2 ^ (u + (c + 2) + e) := w839662 (by omega) he
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h

private theorem w750604 (g j d : ℕ) :
    w160121 (g + d) (w456168 g j) + (d + 1) * w719260 4 (w353121 g 4) ≤ w544595 (g + d) j := by
  have h4 := w859535 g 4
  have hm : (d + 1) * w719260 4 (w353121 g 4) ≤ w719260 4 (d + 1 + w353121 g 4) :=
    (Nat.mul_le_mul_right _ (w742445 4 (d + 1))).trans (w330816 3 (by omega) h4)
  have hs := w949211 (show g ≤ g + d by omega)
  rw [w160121, w456168, w544595]
  generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hs ⊢
  generalize 2 * 10 ^ 15 * (g + d + 1) ^ 5 = y at hs ⊢
  generalize w353121 g 5 = c at hs ⊢
  generalize w353121 g 4 = e at hs h4 hm ⊢
  exact (Nat.add_le_add_left hm _).trans (w367510 (by omega) (by omega))

private theorem w739746 {b j : ℕ} (h : j ≤ b) : w544595 b j ≤ w350872 b := by
  have hs : j + 2 + 2 * 10 ^ 15 * (b + 1) ^ 5 ≤ 10 ^ 16 * (b + 1) ^ 5 := by
    have : b + 1 ≤ (b + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    generalize (b + 1) ^ 5 = q at this ⊢
    omega
  rw [w544595, w350872]
  generalize 2 * 10 ^ 15 * (b + 1) ^ 5 = y at hs ⊢
  generalize 10 ^ 16 * (b + 1) ^ 5 = z at hs ⊢
  rw [w158322, w584259 3]
  refine w834081 3 ((Nat.pow_le_pow_left (w113725 _) _).trans ?_)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul_right _ (w113725 _)).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) hs

private theorem w989089 (g : ℕ) : w719260 3 (w353121 g 3) ≤ w719260 4 (w353121 g 4) := by
  have h : w353121 g 3 ≤ w353121 g 4 := by
    unfold w353121
    exact Nat.pow_le_pow_right (by positivity) (by norm_num)
  exact (w834081 3 h).trans (w113725 _)

private theorem w920690 {A B C E d : ℕ} (hB : B ≤ C) (h : A + (d + 1) * C ≤ E) :
    A + B ≤ E ∧ ∀ L : ℝ, L + A + ((d * C : ℕ) : ℝ) ≤ L + E := by
  rw [add_mul, one_mul] at h
  refine ⟨by omega, fun L => ?_⟩
  have h' : ((A + d * C : ℕ) : ℝ) ≤ (E : ℝ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_add] at h'
  linarith

end w805642

open w805642 in
theorem w702552 : w805642 := by
  intro hAD w432260 hBC
  have h : w182471 :=
    w692141 (hAD (fun n β d => w160121 (n + d) β) (fun n β d L => L + w160121 (n + d) β) w432260)
      (fun g j d => (w920690 (w989089 g) (w750604 g j d)).1)
      fun g j d L _ _ => (w920690 (w989089 g) (w750604 g j d)).2 L
  refine ⟨h, w781743 h.w395759 (fun g d => ?_) fun g d _ _ _ =>
    add_le_add le_rfl (Nat.cast_le.2 (w739746 (Nat.le_add_right g d))), hBC⟩
  rw [w300917]
  exact w739746 (Nat.le_add_right g d)

end w439130.V.w121505
