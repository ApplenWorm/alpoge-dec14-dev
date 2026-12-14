module
public import P.M60503
public import P.M46548

@[expose] public section

namespace w387988

open w387988.w007212 WeierstrassCurve

private theorem w552475 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0)
    (n : ℕ) : (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← PadicInt.mem_span_pow_iff_le_valuation x hx, Ideal.mem_span_singleton]

private theorem w437822 : padicValNat 2 1728 = 6 := by
  rw [show 1728 = 2 ^ 6 * 27 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

private theorem w095020 : padicValNat 3 1728 = 3 := by
  rw [show 1728 = 3 ^ 3 * 64 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

theorem w550254 (h₁ : w745843) (h₂ : w398804) (h₃ : w503820)
    (h₄ : w131100) (h₅ : w334476) {κ : w594332}
    (hκ : ∀ n, κ ≠ .w316087 n) : w638671 2 κ (κ.w514445 + 8) := by
  cases κ with
  | w316087 n => exact absurd rfl (hκ n)
  | w795114 => exact h₁.1
  | w832021 => exact h₂.1
  | w312668 => exact h₁.2.1
  | w401001 n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h₃.1
    · exact (Nat.even_or_odd n).elim (fun h => h₅ n h hn) (h₄ n)
  | w164508 => exact h₁.2.2
  | w254273 => exact h₂.2
  | w977806 => exact h₃.2

theorem w943746 (h₁ : w586896) (h₂ : w513078) (h₃ : w613114)
    {κ : w594332} (hκ : ∀ n, κ ≠ .w316087 n) :
    w638671 3 κ (κ.w514445 + 5) := by
  cases κ with
  | w316087 n => exact absurd rfl (hκ n)
  | w795114 => exact h₁.1
  | w832021 => exact h₁.2.1
  | w312668 => exact h₁.2.2
  | w401001 n => exact h₃ n
  | w164508 => exact h₂.1
  | w254273 => exact h₂.2.1
  | w977806 => exact h₂.2.2

theorem w859082 (w361885 : w301088) (w577631 : w537325)
    (w210011 : ∀ κ : w594332, (∀ n, κ ≠ .w316087 n) → w638671 2 κ (κ.w514445 + 8))
    (w398506 : ∀ κ : w594332, (∀ n, κ ≠ .w316087 n) →
      w638671 3 κ (κ.w514445 + 5)) : w696498 := by
  intro p hp W κ hΔ hW hκ
  obtain ⟨hc, hd⟩ := w361885 p W κ hW hκ
  refine ⟨hc, (w552475 hΔ _).1 hd, ?_⟩
  by_cases h2 : p = 2
  · subst h2
    have h := mt (w552475 hΔ _).2 (w210011 κ hκ W hW)
    rw [w437822]
    omega
  by_cases h3 : p = 3
  · subst h3
    have h := mt (w552475 hΔ _).2 (w398506 κ hκ W hW)
    rw [w095020]
    omega
  have h5 : 5 ≤ p := hp.out.five_le_of_ne_two_of_ne_three h2 h3
  have h := (w577631 p h5 W κ hΔ hW).2.2.2 ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hd) hc
  omega

theorem w339706 (h₁ : w350436) (h₂ : w229678) (h₃ : w843641)
    (h₄ : w130842) (h₅ : w399880) {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve ℤ_[p]} {κ : w594332} (ho : w022120 W 1 1 1 1 1)
    (hW : w727919 W κ) (hκ : ∀ n, κ ≠ .w316087 n) :
    ∃ m, w759846 W m ∧ m + 1 ≤ min 4 κ.w514445 := by
  cases κ with
  | w316087 n => exact absurd rfl (hκ n)
  | w795114 => exact ⟨0, (h₁ p W ho).1 hW, by decide⟩
  | w832021 => exact ⟨1, (h₁ p W ho).2.1 hW, by decide⟩
  | w312668 => exact ⟨2, (h₁ p W ho).2.2 hW, by decide⟩
  | w401001 n =>
    refine ⟨3, ?_, le_min le_rfl (by simp [w594332.w514445])⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h₃ p W hW
    · exact (Nat.even_or_odd n).elim (fun h => h₅ p W n h hn hW) fun h => h₄ p W n h hW
  | w164508 => exact ⟨2, (h₂ p W).1 hW, by decide⟩
  | w254273 => exact ⟨1, (h₂ p W).2.1 hW, by decide⟩
  | w977806 => exact ⟨0, (h₂ p W).2.2 hW, by decide⟩

theorem w273504 (w265442 : w591680) (w582620 : w214965 → w231714)
    (h₁ : w350436) (h₂ : w229678) (h₃ : w843641) (h₄ : w130842)
    (h₅ : w399880) : w387377 := by
  intro w222618 w335059 p _ W κ _ hW hκ
  obtain ⟨C, ho, hC⟩ := w265442 p W κ hW hκ
  obtain ⟨m, hm, hle⟩ := w339706 h₁ h₂ h₃ h₄ h₅ ho hC hκ
  have h := w582620 w335059 p (C • W) m ho hm
  rw [w222618 p W C] at h
  exact ⟨h.1, h.2.trans hle⟩

theorem w763121 (w864562 : w987362) (w389050 : w147843)
    (w395855 : w419614 → w565852) : w904854 := by
  intro w222618 w570446 p _ W n ⟨hn, hn', hc⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [w864562 p W (by simpa using hn')]
    simp
  have hΔ : W.Δ ≠ 0 := fun h => hn' (h ▸ dvd_zero _)
  obtain ⟨C, hC, hA⟩ := w389050 p W hΔ ((dvd_pow_self _ hpos.ne').trans hn)
    (hc.resolve_left hpos.ne')
  have h := w395855 w570446 p (C • W) hC
  rw [w222618 p W C] at h
  have w573381 : ¬ n + 1 ≤ (C • W).b₈.valuation := fun w573381 =>
    hn' (((w552475 hC.2.2.2.2 _).2 w573381).trans hA.dvd)
  exact ⟨h.1, h.2.trans (le_max_of_le_left (by omega))⟩

end w387988
