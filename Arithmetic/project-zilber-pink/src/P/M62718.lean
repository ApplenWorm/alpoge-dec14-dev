import P.M02216
import P.M18263

set_option autoImplicit false
namespace w299695.U
open w810138

theorem w118797 (m : ℕ) {a y : ℕ} (h : a ≤ ack (m + 1) y) : ack m a ≤ ack (m + 1) (y + 1) := by
  rw [ack_succ_succ]; exact ack_le_ack le_rfl h
theorem w435526 (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := w716650 (lt_ack_right 5 R).le k
def A (m x k a : ℕ) : Prop := a ≤ ack (m + 6) (x + k)
namespace A
variable {m x k a : ℕ}
theorem mono {k' : ℕ} (h : A m x k a) (hk : k ≤ k' := by norm_num) : A m x k' a :=
  h.trans (ack_le_ack le_rfl (Nat.add_le_add_left hk x))
theorem v570375 (h : a ≤ x) : A m x k a := h.trans ((Nat.le_add_right x k).trans (lt_ack_right _ _).le)
theorem v350253 {r : ℕ} (h : A m x k a) (hr : r ≤ m + 5 := by norm_num) : A m x (k + 1) (ack r a) :=
  (ack_le_ack hr le_rfl).trans (w118797 (m + 5) h)
theorem v357555 (w279451 : w524132 x) (h : a ≤ E 1 (_root_.ack (m + 6) (x + k))) : A m x (k + 2) a := by
  have h1 : A m x (k + 1) (_root_.ack (m + 6) (x + k) + 2 * 1) := by
    refine le_trans ?_ (v350253 (r := 2) (show A m x k _ from le_rfl) (by omega))
    rw [ack_two]; omega
  exact (h.trans (w435526 1 _)).trans (h1.v350253 (by omega))
theorem w641148 (w279451 : w524132 x) : w524132 (_root_.ack (m + 6) (x + k)) := w279451.mono (v570375 le_rfl)
theorem v602622 (w279451 : w524132 x) (h : Le 99 (_root_.ack (m + 6) (x + k)) a) : A m x (k + 2) a := v357555 w279451 (w938564 (w641148 w279451) h)
theorem w731930 {n : ℕ} (w279451 : w524132 x) (hn : A m x k n) (h : A m x k a) : A m x (k + 2) (w731930 n a) :=
  v357555 w279451 ((w249048 hn _).trans (w566885 _ h))
theorem w926895 (w279451 : w524132 x) (h : A m x k a) : A m x (k + 2) (E 1 a) := v357555 w279451 (w689939 1 h)
end A

theorem w473604 {g g' : ℕ} (h : g ≤ g') : w499190 g ∣ w499190 g' :=
  Nat.factorial_dvd_factorial (ack_le_ack le_rfl (Nat.add_le_add_right h 99))
theorem w914996 {g M : ℕ} (hM : 0 < M) (hd : w499190 g ∣ M) : w524132 M ∧ g ≤ M := by
  have h := (Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd)
  refine ⟨le_trans ?_ h, (Nat.le_add_right g 99).trans ((lt_ack_right 5 _).le.trans h)⟩
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) (show 14 ≤ g + 99 by omega))
  rw [ack_three]; norm_num

theorem w547341.mono {g M D D' : ℕ} {V : Set (w300491 g)} (h : w547341 M D V) (hD : D ≤ D') : w547341 M D' V :=
  let ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := h; ⟨Θ, ⟨⟨k, h1.trans hD, h2⟩, h3⟩, h4⟩

theorem w227120 (key : w369628) (lv : w681056) (par : w410146) (down : w825979) (w774360 : w908667) {g M : ℕ} (hM : 0 < M) (hd : w499190 g ∣ M) (e : ℕ)
    (V : Set (w300491 g)) (hV : Sub M V) (he : w239815 Set.univ M (w293545 M V) (e : ℕ) V) : w547341 M (ack 6 (e + M + 40)) V := by
  obtain ⟨bM, w285131⟩ := w914996 hM hd
  have w279451 : w524132 (e + M) := bM.mono (Nat.le_add_left _ _)
  have w379932 : ∀ {k}, A 0 (e + M) k e := A.v570375 (Nat.le_add_right _ _)
  have xM : ∀ {k}, A 0 (e + M) k M := A.v570375 (Nat.le_add_left _ _)
  have w008801 : ∀ {k}, A 0 (e + M) k g := A.v570375 (w285131.trans (Nat.le_add_left _ _))
  have w785567 : A 0 (e + M) 2 (v665522 g M e) := A.v602622 w279451 (Le.mul (Le.pow (Le.v570375 xM) (Le.mul Le.v952775 (Le.v570375 w008801)))
    (Le.pow (Le.add (Le.v570375 w379932) Le.v952775) (Le.add (Le.pow (Le.v570375 xM) (Le.mul Le.v952775 (Le.v570375 w008801))) Le.v952775)))
  generalize hμ : v665522 g M e = μ at w785567
  obtain ⟨j, hj⟩ : ∃ j, j = μ + 4 * g ^ 2 + 1 := ⟨_, rfl⟩
  have xj : A 0 (e + M) 4 j := hj ▸ A.v602622 w279451 (Le.add (Le.add (Le.v570375 w785567) (Le.mul Le.v952775 (Le.pow (Le.v570375 w008801) Le.v952775))) Le.v952775)
  have w915862 : A 0 (e + M) 6 (j * g) := A.v602622 w279451 (Le.mul (Le.v570375 xj) (Le.v570375 w008801))
  have x1 : A 0 (e + M) 9 (ack 5 (j * g + 99)) := (A.v602622 w279451 (Le.add (Le.v570375 w915862) Le.v952775)).v350253
  have w763874 : A 0 (e + M) 11 (M * w499190 (j * g)) := A.v602622 w279451 (Le.mul (Le.v570375 xM) (Le.v576702 (Le.v570375 x1)))
  have hN : 0 < M * w499190 (j * g) := Nat.mul_pos hM (Nat.factorial_pos _)
  have d1 : M ∣ M * w499190 (j * g) := dvd_mul_right _ _
  have d2 : w499190 (j * g) ∣ M * w499190 (j * g) := dvd_mul_left _ _
  generalize M * w499190 (j * g) = N at w763874 hN d1 d2
  have w838305 : A 0 (e + M) 13 (N ^ (2 * g)) := A.v602622 w279451 (Le.pow (Le.v570375 w763874) (Le.mul Le.v952775 (Le.v570375 w008801)))
  have w862646 : A 0 (e + M) 13 (N ^ (2 * (j * g))) := A.v602622 w279451 (Le.pow (Le.v570375 w763874) (Le.mul Le.v952775 (Le.v570375 w915862.mono)))
  have w702372 := (w774360.1 g M 0 hM hd).1
  have l1 := (w774360.1 g N 0 hN (hd.trans d1)).1
  obtain ⟨V', s1, s2, w624511, w886459⟩ := lv g M N V w702372 l1 d1 hV
  obtain ⟨w079641, -, w312980⟩ := w774360.1 (j * g) N (E 1 (ack (0 + 6) (e + M + 13))) hN d2
  have p := par g j M N e _ V V' w702372 l1 w079641 d1 (A.w641148 w279451) (xj.mono (k' := 13)) w763874.mono w838305 (hμ ▸ w785567.mono) hV s1 s2 he
  have w614661 : A 0 (e + M) 15 (E 1 (ack (0 + 6) (e + M + 13))) := A.v357555 w279451 le_rfl
  generalize E 1 (ack (0 + 6) (e + M + 13)) = δ at w312980 p w614661
  have w646428 : A 0 (e + M) 14 (w927159 N) := (A.v602622 w279451 (Le.add (Le.v570375 w763874) Le.v952775)).v350253
  have w629889 : A 0 (e + M) 19 (w131897 (j * g) N δ 1) :=
    A.w731930 w279451 (A.v602622 w279451 (Le.add (Le.mul Le.v952775 (Le.pow (Le.v570375 w915862.mono) Le.v952775)) Le.v952775))
      (A.v602622 w279451 (Le.add (Le.add (Le.v570375 w614661) Le.v952775) (Le.v570375 w646428.mono)))
  rw [hμ, ← w624511] at p
  have k := key g j N μ δ _ _ V' l1 w079641 (A.w641148 w279451) (w862646.mono (k' := 19)) w629889 (by omega) s1 w312980 p
  have w890725 : A 0 (e + M) 23 (E 2 (ack (0 + 6) (e + M + 19))) := by
    rw [← w579519 1 1]; exact A.w926895 w279451 (A.v357555 w279451 le_rfl)
  exact (down g M N e _ V V' w702372 l1 d1 (A.w641148 w279451) (w763874.mono (k' := 23)) w838305.mono w379932 hV s1 s2 w886459 he (k.mono w890725)).mono
    (A.v357555 w279451 le_rfl).mono

theorem top : w424917 := by
  intro key lv par down w730706 w774360 g M hM hd
  obtain ⟨bM, w285131⟩ := w914996 hM hd
  obtain ⟨w702372, eq, -⟩ := w774360.1 g M 0 hM hd
  have w747348 : E 1 M ≤ w927159 M := (w435526 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := w730706 g M _ (fun e => ack 6 (e + M + 40)) w702372 eq ((bM.E 1).mono w747348)
    ((w938564 bM (Le.pow (Le.v570375 le_rfl) (Le.mul Le.v952775 (Le.v570375 w285131)))).trans w747348)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (w227120 key lv par down w774360 hM hd)
  intro Γ hΓ V hV δ hc
  obtain ⟨a, b, c⟩ := w774360.2 g M _ w702372 t Γ hΓ V hV δ hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[w927159 M + 2] (δ + w927159 M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ w927159 M := (w633640 1 M).trans w747348
    have it : ∀ y, w524132 y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y w739879 my n => by
      induction n with
      | zero => exact A.v570375 le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.w926895 w739879 (A.v602622 w739879 (Le.add (Le.add (Le.v570375 ih) (Le.v570375 (A.v570375 my))) Le.v952775)).v350253
    have my : M ≤ δ + w927159 M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.v602622 (bM.mono my) (Le.pow (Le.v570375 (it _ (bM.mono my) my (w927159 M + 2))) (Le.v952775 (a := 2)))
    refine h1.trans ?_
    have w279451 : w524132 (δ + M) := bM.mono (Nat.le_add_left _ _)
    have w646428 : A 0 (δ + M) 3 (w927159 M) := (A.v602622 w279451 (Le.add (Le.v570375 (A.v570375 (Nat.le_add_left M δ))) Le.v952775)).v350253
    have h2 : A 0 (δ + M) 5 (δ + w927159 M + 1 + (5 * (w927159 M + 2) + 2)) :=
      A.v602622 w279451 (Le.add (Le.add (Le.add (Le.v570375 (A.v570375 (Nat.le_add_right δ M))) (Le.v570375 w646428)) Le.v952775)
        (Le.add (Le.mul Le.v952775 (Le.add (Le.v570375 w646428) Le.v952775)) Le.v952775))
    generalize δ + w927159 M + 1 + (5 * (w927159 M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := w279451; omega⟩
    rw [hw] at h2 ⊢
    refine w118797 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (w118797 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  refine ⟨a, b.trans n, fun W hW x => ?_⟩
  obtain ⟨e', P, p1, p2⟩ := c W hW x
  exact ⟨e', P, p1.trans (Nat.cast_le.2 n), p2⟩

end w299695.U
