import P.M68673
import P.M20339
import P.M31115
import P.M37087
import P.M61683
import P.M99156
import P.M82302
set_option autoImplicit false

namespace w438756.Z
open w858682 w858682.Z w456828 w456828.C Function Matrix
attribute [local irreducible] w731930
theorem v229546 {k b c d w m G ω : ℝ} (w456038 : 1 ≤ k) (x0 : 0 ≤ b * c) (d1 : 1 ≤ d) (m1 : 1 ≤ m) (w579066 : 0 ≤ w) (w322938 : 0 ≤ ω) (c1 : 4 * (k * k * (b * c) * d) ≤ m)
    (c2 : m * (w + 1) ≤ G) : b * (c * ((d * (k * (G * ω)) + w * ω) / m + ω)) ≤ G * ω / k := by
  have m0 := one_pos.trans_le m1
  have w450000 := one_pos.trans_le w456038
  have w400965 : 0 ≤ G := le_trans (by positivity) c2
  have a0 := mul_nonneg w450000.le x0
  have a1 : k * (b * c) ≤ k * (b * c) * (k * d) := le_mul_of_one_le_right a0 (one_le_mul_of_one_le_of_one_le w456038 d1)
  have a2 : w + m ≤ G := le_trans (by linarith [le_mul_of_one_le_left w579066 m1]) c2
  have a3 : k * (b * c) * (d * (k * G) + w + m) ≤ G * m := by
    linarith [mul_le_mul_of_nonneg_right c1 w400965, mul_le_mul a1 a2 (add_nonneg w579066 m0.le) (a0.trans a1), mul_nonneg w400965 m0.le]
  rw [le_div_iff₀ w450000, div_add' _ _ _ m0.ne', ← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ m0]
  linarith [mul_le_mul_of_nonneg_right a3 w322938]
theorem w423827 (f : ℕ → ℕ) (x : ℕ) : f^[3] x = f (f (f x)) := rfl
theorem w134040 (f : ℕ → ℕ) (x : ℕ) : f^[4] x = f (f (f (f x))) := rfl
theorem w079781 [v139598] (w763651 : w937554) (w042049 : w645496) (cr : w954241) (en : w793860) {M κ δ k G : ℕ} {D : w886607 M κ δ} (o : D.v364617 k G) (w382937 : D.w892880) (a : W (w499190 k) ≤ G)
    (lo : D.w135607 1 (k * (G * v139598.ω))) : ∃ g, g.det ≠ 0 ∧ D.w135607 g (G * v139598.ω / k) := by
  obtain ⟨J, w513829⟩ : ∃ x, x = W^[3 * T 42 k] k := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = W (W (W (W J))) := ⟨_, rfl⟩
  have a2 : k ≤ J := w513829 ▸ w285617 (Nat.zero_le _) le_rfl
  have a3 : J ≤ u := ((w567125 J).trans ((w567125 _).trans ((w567125 _).trans (w567125 _)))).trans_eq hu.symm
  have w560602 := w567125 u
  have a0 : u ≤ w499190 k := by
    rw [hu, w513829]
    exact ((iterate_add_apply W 4 (3 * T 42 k) k).trans (w134040 W _)).ge.trans (w285617 (w560616 2 42 (Le.add Le.v952775 (Le.mul Le.v952775 (Le.v570375 le_rfl)))) le_rfl)
  have w531508 := (w555204 a0).trans a
  have w247127 := v139598.one
  have w579066 := one_pos.trans_le w247127
  have w475049 : 1 ≤ k := by have := o.le; have := D.two; omega
  have w456038 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 w475049
  have w383021 : (1 : ℝ) ≤ k * (G * v139598.ω) := one_le_mul_of_one_le_of_one_le w456038 (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (by omega)) w247127)
  obtain ⟨j, w630743, w367541, ⟨w222759⟩⟩ := w763651 _ _ _ D _ _ o ((w059462 40 (a2.trans a3)).trans w531508) _ (fun x => W (W (T 95 x))) w383021 lo
    (fun _ _ h => w555204 (w555204 (w459084 le_rfl h))) fun x => (w459084 (by omega) le_rfl).trans ((w567125 _).trans (w567125 _))
  replace w367541 := (w367541.trans (w844177 (c := 3) w555204 (fun x => (w555204 (w555204 (w059462 95 (le_refl x)))).trans_eq (w423827 W x).symm) _ _)).trans w513829.ge
  have w747348 : W (W (W (T 95 j))) ≤ u := hu ▸ w555204 (w555204 (w555204 (w059462 95 w367541)))
  have w583709 := (w567125 _).trans (w567125 (W (T 95 j)))
  have w462446 := w567125 (W (W (T 95 j)))
  have w810668 : T 50 j ≤ T 95 j := w459084 (by omega) le_rfl
  have w623347 := w433651 40 k
  have w355749 := w433651 50 j
  have w331617 : 65536 ≤ T 95 j := w896229 _ _
  obtain ⟨w794211⟩ := w042049 _ _ _ D _ _ o _ j _ _ _ w623347 w630743 w810668 le_rfl (by omega) w383021 lo w222759
  have c1 : 4 * (k * k * (T 40 (T 50 j) * T 20 (T 50 j)) * T 7 (T 40 k)) ≤ T 95 j := w560616 4 91 (Le.mul Le.v952775
    ((((Le.v570375 (w718892 91 (w623347.trans w630743))).mul (Le.v570375 (w718892 91 (w623347.trans w630743)))).mul ((Le.v570375 (w177507 91 le_rfl)).mul (Le.v570375 (w177507 91 le_rfl)))).mul
      (Le.v570375 (w459084 (by omega) w630743))))
  have c2 : T 95 j * (W (W (T 95 j)) + 1) ≤ G :=
    (((w560616 2 0 ((Le.v570375 (w718892 0 w583709)).mul ((Le.v570375 (w433651 0 _)).add Le.v952775)) le_rfl).trans (w059462 _ le_rfl)).trans w747348).trans (w560602.trans w531508)
  obtain ⟨A, B, Y, w223984, y2, w501625, w822701, w372155⟩ := cr _ _ _ D _ _ o _ _ _ _ (by omega) (by omega) ((w177507 33 (w560616 2 0 (((Le.v570375 (w718892 (x := u) 0)).add
    (Le.v570375 (w718892 0))).add (Le.v570375 (w718892 0 w747348))) le_rfl)).trans ((w059462 33 le_rfl).trans w531508)) (by positivity) w794211
  have p : ∀ a x, (1 : ℝ) ≤ (T a x : ℕ) := fun a x => Nat.one_le_cast.2 (le_trans (by norm_num) (w896229 a x))
  replace c1 := (Nat.cast_le (α := ℝ)).2 c1
  replace c2 := (Nat.cast_le (α := ℝ)).2 c2
  push_cast at c1 c2
  obtain ⟨g, g1, g2⟩ := en _ _ _ D _ _ o (T 50 j) _ (by omega) ((le_add_of_nonneg_left (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) (p 20 (T 50 j)))) w382937 ⟨A, B, Y, w223984, y2, w501625, w822701, fun x h => ⟨(w372155 x h).1, fun a z t =>
      ((w372155 x h).2 a z t).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl w247127) (Nat.cast_nonneg _))⟩⟩
  exact ⟨g, g1, fun z hz => (g2 z hz).trans (v229546 w456038 (by positivity) (p _ _) (p _ _) (Nat.cast_nonneg _) w579066.le c1 c2)⟩
end w438756.Z
