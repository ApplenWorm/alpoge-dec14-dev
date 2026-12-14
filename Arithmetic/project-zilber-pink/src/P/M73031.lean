import P.M31386
import P.M02019
import P.M18263
import P.M43306
import P.M70019

set_option autoImplicit false
namespace w399838.w020585
open w810138 w299695

theorem w531508 {x : ℕ} : ack 5 (x + 999) ≤ A 2 x ∨ x < 999 := (lt_or_ge x 999).symm.imp_left fun h => by
  have : x + 999 ≤ ack 6 x := le_trans (by nlinarith [Nat.pow_le_pow_right (show 0 < x by omega) (show 2 ≤ x by omega)]) (w693945.v512875 x)
  exact ack_le_ack (by decide) this
theorem v663444 {x : ℕ} (B : w524132 x) {k : ℕ} (h : k ≤ 400 := by decide) : E k x ≤ A 2 x :=
  ((w716650 (lt_ack_right 5 x).le k).trans (ack_le_ack le_rfl (by omega))).trans (w531508.resolve_right (not_lt.2 (le_trans (by decide) B)))
theorem w038768 (w523995 : ∀ g M, 0 < M → ∀ T, T ∈ w102747 g M ↔ w810138.w527224.w590911 T) (good : w101002) (w596958 : w961974) (eqn : w665263) (w147913 : w636366) (w791791 : w052837)
    (w001567 : w383857) (n1 : w131997) (w809400 : w239677) (w888237 : w421812) : w149537 := fun g R B h => by
  have hM : 0 < 3 * w299695.w499190 g := mul_pos three_pos (Nat.factorial_pos _)
  have m : 3 * w299695.w499190 g ≤ A 4 R := w693945.v665522 B (w693945.w220534 B (by decide)) (w693945.w249014 B ((ack_le_ack le_rfl (by omega)).trans
    (w531508.resolve_right (not_lt.2 (le_trans (by decide) B)))))
  have d3 : 3 ∣ 3 * w299695.w499190 g := dvd_mul_right _ _
  have w113447 := good g _ hM (dvd_mul_left _ _)
  generalize 3 * w299695.w499190 g = M at *
  have w277002 : E 20 M ≤ A 6 R := ((w689939 20 m).trans (v663444 (w693945.w641148 B))).trans_eq w693945.w400815
  generalize E 20 M = b at w113447 w277002
  have w774495 := w113447.w641148
  have u : ∀ {a k}, a ≤ E k b → k ≤ 400 → a ≤ A 9 R := fun p q =>
    w693945.up ((p.trans ((w689939 _ w277002).trans (v663444 (w693945.w641148 B) q))).trans_eq w693945.w400815)
  obtain ⟨e1, e2⟩ := w596958 g M b w113447
  have lv : w810138.w527224.v080436 g M := ⟨dvd_trans ⟨4, rfl⟩ w113447.dvd, ⟨_, w113447.w441847, w523995 g M hM⟩, w113447.w670872, _, e1⟩
  have t := w147913 g M _ lv ⟨w113447.mono (w633640 30 b), e1, (eqn g M b w113447 lv).mono (up le_rfl)⟩
  rw [w579519] at t
  have c := w791791 g M _ (w774495.E _) (w718892 _ w113447.w131021) hM (w718892 _ w113447.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) t
  rw [w579519] at c
  have io : Fintype.card (w613553 g) ≤ E 1 b := by
    rw [Fintype.card_sum, Fintype.card_fin]; exact w938564 w774495 (.add (.v570375 w113447.w131021) (.v570375 w113447.w131021))
  have w460362 : (0 : ℝ) < 1 / w810138.N.v040221 g := one_div_pos.2 (by exact_mod_cast w810138.N.w546157 g)
  obtain ⟨c₁, p1, w886459⟩ := w809400 g _ w460362 b w774495 w113447.w131021 (by rw [one_div, inv_inv]; exact_mod_cast w113447.red.2.2)
  obtain ⟨c₂, p2, s1⟩ := n1 (w613553 g) c₁ w886459.1 _ (w774495.E 2) (up io) p1
  rw [w579519] at p2
  have w915672 := lt_min w886459.1 s1.1
  obtain ⟨C, w042049, w407511⟩ := w888237 (w613553 g × w613553 g) _ (pow_pos w915672 2) _ (w774495.E 4) (by
    rw [Fintype.card_prod]; exact v791119 w774495 (.mul (.v570375 (up io)) (.v570375 (up io)))) (by
    rw [← inv_pow]
    refine w117147 w774495 (.pow (.v570375 (inv_pos.2 w915672).le ?_) .v952775)
    rcases min_choice c₁ c₂ with e | e <;> rw [e]
    exacts [w956890 p1, p2])
  rw [w579519] at w042049
  exact ⟨u io (by decide), ⟨M, w693945.up m, hM, (Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 3) (n := 4) (by decide) d3
    (dvd_trans ⟨16, rfl⟩ w113447.dvd) :), ⟨_, _, w113447.base⟩, w113447.w670872, _, u le_rfl (by decide), _, u le_rfl (by decide), c⟩,
    (w001567 g b w774495 w113447.w131021).imp fun _ p => ⟨u p.1 (by decide), p.2⟩, _, c₁, c₂, C,
    ⟨w460362, fun τ m => (w113447.red.1 τ m).imp fun _ => w113447.red.2.1 _⟩, w886459, s1, w407511, w042049.trans (Nat.cast_le.2 (u le_rfl (by decide)))⟩
end w399838.w020585
