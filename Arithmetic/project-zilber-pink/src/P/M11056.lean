import P.M75002
import P.M63864
import P.M44305

set_option autoImplicit false
noncomputable section
namespace w837530.C
open Matrix w581521 w175273 w175273.D w837530.v593690
open w581521.w234091.w236753 (w326895)
open w810138 (w613553)
open w399838 (w421579 w224615 w583508 w265480 w733626)
open w299695 (E Le)
open w056784.S (v665522 w613781)
attribute [local irreducible] w299695.E w299695.w731930
variable {F : ℕ → ℕ} {D : w063846} {R R' : ℕ}

theorem w788870 (h : w224615 D R) (l : R ≤ R') : w224615 D R' := ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩,
  fun j => let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
variable (a : w481439)
include a
theorem w589052 {P c y} (s : w421579 R P) (h : D.v035323 P c y) (p : 0 < c) (l : c⁻¹ ≤ R) : w583508 D R y :=
  have q := (inv_pos.2 p).trans_le l
  ⟨P, s, w506890 a (one_div_pos.2 q) ((one_div _).le.trans (inv_le_of_inv_le₀ p l)) h⟩
theorem w807692 (w085240 : w399838.K.w061500) (G : w265480 F) : w644555 F := by
  have up : ∀ {R k y}, w299695.w524132 R → Le k (E 2 R) y → k ≤ 99 → y ≤ F R := fun b l o =>
    (w299695.v791119 b (l.mono o)).trans (w029068 G (m := 0) b le_rfl)
  have A : ∀ {R y}, y ≤ R → Le 0 (E 2 R) y := fun l => .v570375 (w299695.w718892 2 l)
  have n1 : ∀ {R}, Le 0 R 1 := .v952775
  have w570428 : ∀ {R}, Le 0 R 2 := .v952775
  refine ⟨fun D D' E' e R y y' p s s' ⟨P, u, v⟩ ⟨P', u', v'⟩ => ?_, fun g D _ π R τ s hg s2 w886459 t => ?_⟩
  · have w669257 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s.1)
    have ce : Le 1 (E 2 R) (Fintype.card (Fin D.n ⊕ Fin D'.n)) := (w056784.S.ad (A s.2.1.1) (A s'.2.1.1)).v558824 (by simp)
    have nu := up s.1 (v665522 (w056784.S.ad (w613781 ce w570428) n1) (A le_rfl)) (by norm_num)
    refine w589052 a (P := ⟨w234091.w283160 e P.1 P'.1, w234091.w283160 e P⁻¹.1 P'⁻¹.1, by rw [w234091.v747052.w832040, P.mul_inv, P'.mul_inv, w234091.v747052.w391132],
      by rw [w234091.v747052.w832040, P.inv_mul, P'.inv_mul, w234091.v747052.w391132]⟩) (w410405 (fun i j => ⟨w470245 e (fun i j => (u i j).1) (fun i j => (u' i j).1) i j,
        w470245 e (fun i j => (u i j).2) (fun i j => (u' i j).2) i j⟩) (w576097 G R).le)
      (w865416 a.G.f.w032616 p (one_div_pos.2 w669257) P P' _ y y' rfl v v') (by positivity) ?_
    rw [inv_div, one_mul, div_div_eq_mul_div, div_one]
    exact_mod_cast nu
  · obtain ⟨b, rfl, h⟩ := w326895 s
    have w669257 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s2.1)
    obtain ⟨c₁, c1, c0, k₁⟩ := w810138.w614009 g (1 / R) (one_div_pos.2 w669257) R s2.1 hg (by rw [one_div, inv_inv])
    obtain ⟨P, w087246, w105579⟩ := w926610 a h c0
    have cg : Le 2 (E 2 R) (Fintype.card (w613553 g × w613553 g)) := (v665522 (w056784.S.ad (A hg) (A hg)) (w056784.S.ad (A hg) (A hg))).v558824 (by simp)
    have nu := up s2.1 (v665522 (v665522 (w056784.S.ad (v665522 w570428 (A hg)) w570428) (w056784.S.ad (w613781 cg w570428) n1)) (w613781 (Le.v570375 (j := 0) le_rfl) w570428)) (by norm_num)
    refine w589052 a (w410405 (w859880 (x := R) P fun k i => ?_) (up s2.1 (w056784.S.ad (v665522 (A s2.2.1.1).v576702
      (w613781 (w056784.S.ad (A le_rfl) n1) (A s2.2.1.1))) (w056784.S.ad (A le_rfl) n1)) (by norm_num))) (w105579 _ t.1 (k₁ _ t).1) (by positivity) ?_
    · obtain ⟨p, q, o⟩ := w087246 k i
      obtain ⟨Q, w802905, w538570, w179563, w413218⟩ := w886459 i p q
      rw [w234091.w236753.w875959] at w413218
      have := (w085240 R (algebraMap ℚ ℂ (b i p q)) ⟨Q, w802905, w538570, w179563, (Polynomial.aeval_algebraMap_apply ℂ _ Q).trans
        ((congrArg _ w413218).trans (map_zero _))⟩).1
      rw [map_intCast, Complex.norm_intCast] at this
      rw [o]; exact_mod_cast this
    · rw [inv_div, div_eq_mul_inv, ← inv_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.2 c0).le c1 2) (by positivity)).trans (by exact_mod_cast nu)
theorem w607615 : w842405 F := by
  rintro ms w924829 G red ⟨r1, r2⟩ g r B R hg ⟨s1, s2, w624511, w886459⟩ N l p n1 h1 ⟨P, u, v⟩ h3 ⟨h4, N', h5, w911673⟩
  have w669257 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) s1.1)
  have f1 := (w576097 G R).le
  obtain ⟨e, he, ms⟩ := ms g r (1 / R) (one_div_pos.2 w669257) R s1.1 (by omega) (by omega) (by rw [one_div, inv_inv])
  obtain ⟨H, L, w747348, w583709, w462446⟩ := ms _ _ N h1 h3.1 h4
  obtain ⟨w, hw⟩ := ((w924829 _ _ _ (w581521.L.w115923 h3.2)).2.1 N').1 w911673
  have w247127 := (red B.E _ (w788870 w624511 (f1.trans (w576097 G _).le))).2.1 _ _ N' w (r1 _ _ _ _ _ _ _ B.w938532 (w788870 s2 f1) (w788870 s1 f1)
    (r2 g _ _ _ R _ B.w979631 (by omega) s2 w886459 h1.2.1) (w589052 a (w410405 u f1) v (one_div_pos.2 w669257) (by
      rw [one_div, inv_inv]; exact Nat.cast_le.2 f1))) (w581521.L.w115923 h3.2) hw
  have e1 : 3 ^ e ≤ w733626 F R := (w299695.v791119 s1.1 ((w613781 (Le.v952775 (j := 0)) (Le.v570375 (j := 0) he)).mono (by norm_num))).trans
    ((w029068 G (m := 0) s1.1 le_rfl).trans (w805401 G (by norm_num) R))
  have e2 : F (F (F R)) ≤ w733626 F R := w805401 G (m := 3) (by norm_num) R
  have w694113 : 2 ≤ w733626 F R := le_trans (le_trans (by norm_num) s1.1) (w805401 G (m := 0) (by norm_num) R)
  have w033666 := (Nat.lt_pow_self (by norm_num)).le.trans e1
  generalize w733626 F R = C at *
  have k : ∀ (z : ℤ) (c d : ℕ), |z| ≤ (c * N ^ d : ℕ) → c ≤ C → d ≤ C → |(z : ℝ)| ≤ C * N ^ C := fun z c d h s t => by
    exact_mod_cast h.trans (Int.ofNat_le.2 (Nat.mul_le_mul s (Nat.pow_le_pow_right n1 t)))
  have y : ∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ C * N ^ C := fun z h => k z _ e (h.trans (by
    exact_mod_cast (Nat.pow_le_pow_left (show N + 2 ≤ 3 * N by omega) e).trans_eq (mul_pow _ _ _))) e1 w033666
  exact ⟨Sum.elim (fun x => H x.1 x.2.1 x.2.2) fun x => w x.1 x.2, Sum.rec (fun x => y _ (w747348 _ _ _).1) fun x => k _ _ 2 ((w247127 _ _).trans (by
      exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 2))) e2 w694113,
    (congrArg (Submodule.span ℂ <| Set.range ·) (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans w583709.symm,
    ⟨L, fun k i j => y _ (w747348 k i j).2, w462446⟩, N', hw⟩
end w837530.C
