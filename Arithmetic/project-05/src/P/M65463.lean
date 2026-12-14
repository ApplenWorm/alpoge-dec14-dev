module
public import P.M11831
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w190676
open MvPolynomial w439130.V.w618655

theorem w483221 {G G' : ℕ → ℕ} (h : v383889 1 G G') (g : ℕ) :
    g ≤ G g ∧ G (G g) ≤ v258190 G g ∧ 1 ≤ v258190 G g ∧ g ≤ v992182 G g * g + v258190 G g ∧
      G (G g) ≤ v992182 G g * g + v258190 G g ∧ v992182 G g * g + v258190 G g ≤ w131092 G g ∧
      w131092 G g ≤ w601869 G g ∧ v992182 G g ≤ w008383 G g ∧ 2 * w601869 G g ≤ w008383 G g ∧
      G (G g) ≤ w008383 G g ∧ w438239 G g ≤ G' g ∧ 2 * w008383 G g ≤ G' g ∧
      (v992182 G g + 1) ^ g * (2 * w008383 G g + 1) ^ g + 1 ≤ G' g := by
  have hG := h.1
  have hL : Lift G G' := v383889.lift (i := 0) h
  have k : 1000 ≤ G^[2] g := hG.w397981 g
  have c : ∀ {n i : ℕ}, n ≤ 1000 → 2 ≤ i → n ≤ G^[i] g := fun hn hi =>
    (hn.trans k).trans (hG.w324033 hi le_rfl)
  have l1 : g < G g := hG.v269580 g
  have w079641 : G g < G (G g) := hG.v269580 _
  have w166225 : G (G g) < v258190 G g := hG.v269580 _
  have w285968 : v992182 G g * g + v258190 G g < w131092 G g := hG.v269580 _
  have w924829 : w131092 G g < w601869 G g := hG.v269580 _
  have w568345 : 2 * w601869 G g + 1 ≤ (2 * w601869 G g + 1) ^ (w601869 G g + 1) :=
    Nat.le_self_pow (by omega) _
  have w180261 : (2 * w601869 G g + 1) ^ (w601869 G g + 1) < w008383 G g := by
    unfold w008383 w332908
    exact lt_of_le_of_lt (Nat.le_add_left _ _) (hG.v269580 _)
  have w412565 : v992182 G g ≤ v992182 G g * g + v258190 G g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp only [v992182, pow_zero, mul_zero, zero_add]
      omega
    · have := Nat.le_mul_of_pos_right (v992182 G g) hg
      omega
  have d3 : v258190 G g ≤ G^[3] g := le_rfl
  have w886459 : v992182 G g ≤ G^[4] g := hG.v049081 d3 (hG.w016201 3 g)
  have w407511 : v992182 G g * g ≤ G^[5] g := hG.v904578 w886459 (hG.w016201 4 g)
  have w215507 : v992182 G g * g + v258190 G g ≤ G^[6] g := hG.v707039 w407511 (hG.up d3 (by norm_num))
  have w544219 : w131092 G g ≤ G^[7] g := hG.v073861 w215507
  have w844132 : w601869 G g ≤ G^[8] g := hG.v073861 w544219
  have w595379 : 2 * w601869 G g ≤ G^[9] g := hG.v904578 (c (n := 2) (i := 8) (by norm_num) (by norm_num)) w844132
  have w506672 : 2 * w601869 G g + 1 ≤ G^[10] g := hG.v707039 w595379 (c (n := 1) (i := 9) (by norm_num) (by norm_num))
  have w976532 : w601869 G g + 1 ≤ G^[10] g :=
    hG.up (hG.v707039 w844132 (c (n := 1) (i := 8) (by norm_num) (by norm_num))) (by norm_num)
  have p11 : (2 * w601869 G g + 1) ^ (w601869 G g + 1) ≤ G^[11] g := hG.v049081 w506672 w976532
  have w236228 : 2 * (2 * w601869 G g + 1) ^ (w601869 G g + 1) ≤ G^[12] g :=
    hG.v904578 (c (n := 2) (i := 11) (by norm_num) (by norm_num)) p11
  have w793506 : 2 * (2 * w601869 G g + 1) ^ (w601869 G g + 1) + 2 ≤ G^[13] g :=
    hG.v707039 w236228 (c (n := 2) (i := 12) (by norm_num) (by norm_num))
  have w788955 : G (2 * (2 * w601869 G g + 1) ^ (w601869 G g + 1) + 2) +
      (2 * w601869 G g + 1) ^ (w601869 G g + 1) ≤ G^[15] g :=
    hG.v707039 (hG.v073861 w793506) (hG.up p11 (by norm_num))
  have w737898 : w008383 G g ≤ G^[16] g := hG.v073861 w788955
  have w672676 : w008383 G g + 2 ≤ G^[17] g := hG.v707039 w737898 (c (n := 2) (i := 16) (by norm_num) (by norm_num))
  have w761485 : w008383 G g + 4 ≤ G^[17] g := hG.v707039 w737898 (c (n := 4) (i := 16) (by norm_num) (by norm_num))
  have w530493 : w438239 G g ≤ G^[19] g := hG.v073861 (hG.v049081 w672676 w761485)
  have w207593 : 2 * w008383 G g ≤ G^[17] g := hG.v904578 (c (n := 2) (i := 16) (by norm_num) (by norm_num)) w737898
  have w923538 : 2 * w008383 G g + 1 ≤ G^[18] g := hG.v707039 w207593 (c (n := 1) (i := 17) (by norm_num) (by norm_num))
  have w008626 : v992182 G g + 1 ≤ G^[17] g :=
    hG.up (hG.v707039 w886459 (c (n := 1) (i := 4) (by norm_num) (by norm_num))) (by norm_num)
  have w415828 : (v992182 G g + 1) ^ g ≤ G^[19] g := hG.up (hG.v049081 w008626 (hG.w016201 17 g)) (by norm_num)
  have w816622 : (2 * w008383 G g + 1) ^ g ≤ G^[19] g := hG.v049081 w923538 (hG.w016201 18 g)
  have w701371 : (v992182 G g + 1) ^ g * (2 * w008383 G g + 1) ^ g + 1 ≤ G^[21] g :=
    hG.v707039 (hG.v904578 w415828 w816622) (c (n := 1) (i := 20) (by norm_num) (by norm_num))
  refine ⟨l1.le, w166225.le, by omega, by omega, by omega, w285968.le, w924829.le, by omega, by omega, by omega,
    hL.le w530493 (by norm_num), hL.le w207593 (by norm_num), hL.le w701371 (by norm_num)⟩

end w190676
end w387988.w430892
