import P.M78429
import P.M26213

namespace w439130.V.w618655
open w439130.E w439130.E.w980052 w351061

theorem w120644 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem w717458 {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem w258389 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    w126701 G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact w120644 m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := w717458 (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := w717458 (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem w069405 {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : w126701^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact w258389 (by omega) ih b

theorem w956406 (h y : ℕ) : w719260 h y ≤ ack 4 (h + y) := by
  refine le_trans ?_ (w120644 3 h y)
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', w719260]
    have h₁ := w717458 le_rfl (w719260 h y)
    have h₂ := ack_mono_right 3 ih
    have h₃ := Nat.two_pow_pos (w719260 h y)
    omega

theorem w249567 (k : ℕ) : w098372 6 (k + 20) 170 (w347205 w858269 w949398 k) := by
  have hy : 20 ≤ k + 20 := by omega
  have small : ∀ {h j : ℕ}, j ≤ k + 2 → w098372 h (k + 20) 0 j := fun hj =>
    w397003 (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have term : ∀ j ∈ Finset.range (k + 1), (w858269 (w949398 j) + 1) * (w949398 j + 1) ≤ 2 ^ 2 ^ w719260 6 (k + 20 + 164) := by
    intro j hj
    have hs : w098372 0 (k + 20) 30 (w949398 j) := w393331 hy (small (by have := Finset.mem_range.1 hj; omega))
    have hB := (w448740 (le_add_right hy) hs.w340776).w505967
    exact ((hB.add (small (by omega))).mul (hs.up.up.up.up.up.up.add (small (by omega)))).mono (by decide)
  have hsum := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, smul_eq_mul] at hsum
  have w728137 : w098372 6 (k + 20) _ _ := ((small (by omega : k + 1 ≤ k + 2)).mul
    (show w098372 6 (k + 20) 164 (2 ^ 2 ^ w719260 6 (k + 20 + 164)) from le_rfl)).v558824 hsum
  exact ((((small le_rfl).v994885 (small (h := 5) le_rfl))).add w728137).mono (by decide)

theorem w113907 (k : ℕ) : w347205 w858269 w949398 k ≤ (ack 4)^[5] k := by
  refine le_trans (w249567 k) (le_trans (w956406 8 (k + 20 + 170)) ?_)
  rw [Function.iterate_succ_apply']
  refine ack_mono_right 4 ?_
  have h₁ : k + 5 ≤ ack 4 k := by have := add_add_one_le_ack 4 k; omega
  have h₂ := w717458 (m := 4) (by omega) (k + 5)
  have h₃ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₄ := ack_mono_right 4 h₁
  have h₅ := lt_ack_right 4 (ack 4 (ack 4 k))
  have h₆ := lt_ack_right 4 (ack 4 (ack 4 (ack 4 k)))
  rw [pow_add] at h₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

theorem w780623 (g : ℕ) : w235124 w858269 w949398 g ≤ ack 12 (g + 5) := by
  rw [Nat.add_comm]
  exact (w069405 w113907 7 g).trans (w120644 11 5 g)

theorem w367688 (base : w563477) (next : w789465) (size : w588281) (gate : w015205) (step : w971860)
    (w691511 : w863452) (w067306 : w329741) {B w949398 : ℕ → ℕ} (w166170 : w109773 B) (pass : w872128 w949398) :
    w855058 (w235124 B w949398) w902747 := by
  obtain ⟨h₀, hc⟩ := base B w949398 w166170 pass
  unfold w235124
  generalize w347205 B w949398 = G at h₀ hc
  have mid : ∀ i j, v383889 j (w126701^[i] G) (w126701^[j + i] G) := fun i j =>
    ⟨h₀.w812168 i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : w349687 (w126701^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : w634614 (w126701^[4] G) := next _ _ (v383889.lift (i := 0) ⟨h₀, h₀.w375972 1 3⟩)
  exact fun _ hG => w067306 _ _ ⟨h₀.w812168 6, fun b => ((mid 6 1).2 b).trans (hG b)⟩
    (fun _ h => size _ _ ⟨h₀, fun b => (h₀.w375972 3 3 b).trans (h b)⟩)
    fun _ h => w691511 _ _ ⟨h₀.w812168 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end w439130.V.w618655
