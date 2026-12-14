import P.M02990
import P.M89906
import P.M18682

set_option autoImplicit false
noncomputable section
namespace w056784.S
open w810138 w228282 w228282.w334846
open w299695 (w524132 E w731930 Le)
attribute [local irreducible] w299695.E w299695.w731930

section
variable {i j R a b : ℕ}
theorem ad (h : Le i R a) (h' : Le j R b) : Le (max i j + 1) R (a + b) :=
  (h.mono (le_max_left _ _)).add (h'.mono (le_max_right _ _))
theorem v665522 (h : Le i R a) (h' : Le j R b) : Le (max i j + 1) R (a * b) :=
  (h.mono (le_max_left _ _)).mul (h'.mono (le_max_right _ _))
theorem w613781 (h : Le i R a) (h' : Le j R b) : Le (max i j + 2) R (a ^ b) :=
  (h.mono (le_max_left _ _)).pow (h'.mono (le_max_right _ _))
theorem w072863 (k : ℕ) (h : Le i R a) : Le (k + i) R (w731930 k a) := fun hR => (w299695.w566885 k (h hR)).trans (w299695.w506559 _ _ _).le
theorem w857491 (a N x : ℕ) : a * (N + 2) ^ x + 1 ≤ (N + 2) ^ (a + x) := by
  have h1 : a + 1 ≤ (N + 2) ^ a := Nat.lt_pow_self (by omega)
  have h2 : 1 ≤ (N + 2) ^ x := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  nlinarith
theorem w205863 (n N e : ℕ) : (box n ((N + 2) ^ e)).card ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n)))) := by
  have := w857491 2 N e
  rw [box, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, pow_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.pow_le_pow_left (by omega) _
end

def w247541 : Prop := ∀ g M, v080436 6 g M → ∀ r R, w863139 g r M R → ∃ e ≤ E 29 R, w348179 g r e
def w422527 : Prop := ∀ g M, v080436 6 g M → ∀ r 𝔲 (D : v974137 g r M 𝔲), D.Spec

theorem w527623 (cn : w804152) {g r M R : ℕ} (w568345 : v080436 6 g M) (w785716 : w863139 g r M R) (δ : ℕ) :
    w888873 g r M δ (w731930 (Fintype.card Empty + 40) (δ + 1 + Fintype.card Empty + E 9 R)) := fun L β S f Q a1 a2 a3 w560602 => by
  obtain ⟨p, w747348, -, -, T, d, w583709, -, w462446, -, -, w810668, w623347⟩ := cn g M w568345 r R w785716 δ 1 Empty L β 1 S (fun _ => Empty.elim) f Q one_pos
    le_rfl a1 a2 (fun p hp => ⟨⟨(a3 p hp).1.1, p, (a3 p hp).1, fun i j => by simp⟩, (a3 p hp).2.1, (a3 p hp).2.2 _,
      fun i => i.elim⟩) (by rw [Real.one_rpow, mul_one]; exact Nat.cast_lt.2 w560602)
  exact ⟨p, w747348, T, w583709, w462446, w810668, fun t ht => ⟨(w623347 t ht).1, _, (w623347 t ht).2⟩⟩

theorem w860070 {M : ℕ} (h : 0 < M) : ex (1 / (2 * M ^ 2)) ∈ F.w340002 := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have hζ : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
    rw [w228282.B.w118667, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (mul_ne_zero two_ne_zero (pow_ne_zero 2 hM)), ex, mul_one, Complex.exp_two_pi_mul_I]
  exact mem_algebraicClosure_iff.2 ⟨_, (Polynomial.monic_X_pow_sub_C (1 : ℚ) (n := 2 * M ^ 2) (by positivity)).ne_zero, by
    rw [map_sub, map_pow, Polynomial.aeval_X, hζ, map_one, map_one, sub_self]⟩

theorem w992543 {R R' Q n M i x r w e c z N B : ℕ} (hR : w524132 R') (h : R ≤ R') (hQ : Q ≤ R') (hn : n ≤ R) (hM : M ≤ R) (hi : i ≤ R)
    (hr : r ≤ R) (hx : x ≤ r * r + 1) (he : e ≤ R') (hc : c ≤ i.factorial * (4 * M) ^ (x * i)) (hz : z = 0) (hw : w ≤ R)
    (hB : B ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n))))) : c * B + 1 ≤ (N + 2) ^ w731930 99 R' ∧
      (w + 1) * (w731930 (z + 40) (R + (4 * (n * n) + 1) * 2 + 1 + z + Q) * (i ^ x * (c * B))) + 1 ≤ (N + 2) ^ w731930 99 R' := by
  subst hz
  have A : ∀ {a}, a ≤ R → Le 0 R' a := fun a => .v570375 (a.trans h)
  have n0 : Le 0 R' 0 := .v952775
  have n1 : Le 0 R' 1 := .v952775
  have w570428 : Le 0 R' 2 := .v952775
  have w809400 : Le 0 R' 4 := .v952775
  have w040329 : Le 2 R' x := (ad (v665522 (A hr) (A hr)) n1).v558824 hx
  have cg : Le 6 R' c := ((v665522 (A hi).v576702 (w613781 (v665522 w809400 (A hM)) (v665522 w040329 (A hi)))).v558824 hc).mono (by norm_num)
  have c2 := ad (A hn) (A hn)
  have ce : Le 98 R' _ := (v665522 (ad w570428 (Le.v570375 (j := 0) he)) (v665522 (v665522 c2 c2) (v665522 c2 c2))).mono (by norm_num)
  have fin : ∀ a, Le 98 R' a → a * B + 1 ≤ (N + 2) ^ w731930 99 R' := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hB)).trans ((w857491 _ _ _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (h.add ce hR)))
  have w067778 : Le 60 R' _ := (w072863 (0 + 40) (ad (ad (ad (ad (A le_rfl) (v665522 (ad (v665522 w809400 (v665522 (A hn) (A hn))) n1) w570428)) n1) n0)
    (Le.v570375 (j := 0) hQ))).mono (by norm_num)
  generalize w731930 (0 + 40) _ = K at w067778 ⊢
  refine ⟨fin _ (cg.mono (by norm_num)), le_of_eq_of_le ?_
    (fin _ ((v665522 (ad (A hw) n1) (v665522 w067778 (v665522 (w613781 (A hi) w040329) cg))).mono (by norm_num)))⟩
  ring

theorem w618783 (f : w299695.w409063) (G : w486896) (l : w326116) (b : w920562) (w057762 : w810138.N.w679189) (w656176 : w638137) (cn : w804152) (al : w422527) (ms : w247541) :
    w933264 := fun g M lv r 𝔲 D R w785716 N => by
  have w568345 : v080436 6 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨w785716, f1, f2, -⟩ := w785716
  have hg := (w656176 g M w568345).good
  obtain ⟨m1, w066881⟩ := (w656176 g M w568345).pure.1.1.le
  have hR : w524132 R := lv.w744622.mono (m1.trans w785716.1)
  obtain ⟨e, e1, ms⟩ := ms g M w568345 r R w785716
  obtain ⟨Γ, g1, hΓ⟩ := (v627290 G l b).w601882 (g := g) (r := r) lv.1 (dvd_trans ⟨2, rfl⟩ hg.w441847.2.1)
  have hs := al g M w568345 r 𝔲 D
  have nu := fun w (hw : w ≤ R) => w992543 (i := Fintype.card (w529675 g M)) (x := Fintype.card (w570889 r)) (hR.E 29) (w299695.w633640 29 R)
    (w299695.w848451 (show 9 ≤ 29 by norm_num) R) w785716.2 (m1.trans w785716.1) (by simpa [two_mul] using w066881.trans w785716.1)
    ((Nat.le_add_left _ _).trans w785716.2) (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) e1
    (g1.trans_eq (by rw [Fintype.card_prod])) Fintype.card_empty hw (w205863 (g + r) N e)
  have up : (N + 2) ^ w731930 99 (E 29 R) ≤ (N + 2) ^ E 30 R :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (w299695.v791119 (k := 29) hR fun _ => le_rfl)
  refine ⟨(w342260 G l b w057762 hg ms hΓ D N).trans ((Nat.le_succ _).trans ((nu 0 R.zero_le).1.trans up)), fun S h1 h2 c => ?_⟩
  have w743629 := (hs.sub S h1).1
  obtain ⟨P, p1, ⟨⟨k, p2, w042049⟩, -⟩, w182631⟩ := w446853 f D.model hs (w860070 lv.1) h1 rfl
    (w283463 G l b w057762 hg ms hΓ D (w527623 cn w568345 w785716 _) (fun i => (f2 i).trans le_self_add) le_add_self w743629.1 h2) c
  rw [Fintype.card_fun (α := w570889 r)] at p2
  exact ⟨P, p1, ⟨⟨k, p2.trans ((nu _ ((w299695.w747705.v815322 f D.model w743629).trans ((Fintype.card_fin _).trans_le f1))).2.trans up),
    w042049⟩, fun _ => trivial⟩, w182631⟩

end w056784.S
