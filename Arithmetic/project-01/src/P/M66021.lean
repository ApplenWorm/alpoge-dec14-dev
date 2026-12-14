import P.M86950
import P.M78320
set_option autoImplicit false

namespace w858682.Z
open w456828 w456828.C Function
attribute [local irreducible] w731930
variable {i c c' x y : ℕ} {f g : ℕ → ℕ}

theorem w059462 (c : ℕ) (h : x ≤ y := by omega) (hc : c ≤ 999 := by omega) : T c x ≤ W y :=
  w225644 ((show c + x + 4 ≤ y + 65536 by omega).trans (w765902 9 _))
theorem w567125 (x : ℕ) : x ≤ W x := (w433651 0 x).trans (w059462 0)
theorem w555204 : Monotone W := fun _ _ h => w249048 (w459084 le_rfl h) 1
theorem w285617 {a b : ℕ} (h : a ≤ b) (h' : x ≤ y) : W^[a] x ≤ W^[b] y :=
  (w555204.iterate a h').trans (w555204.monotone_iterate_of_le_map (w567125 y) h)
theorem w844177 (m : Monotone g) (h : ∀ x, f x ≤ g^[c] x) (n x : ℕ) : f^[n] x ≤ g^[c * n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iterate_succ_apply', Nat.mul_succ, add_comm, iterate_add_apply]; exact (h _).trans (m.iterate c ih)
attribute [local irreducible] W T

theorem w755921 {a b c d m w U : ℝ} (t0 : 0 ≤ a * (b * c)) (d1 : 1 ≤ d) (m1 : 1 ≤ m) (w579066 : 0 ≤ w) (c1 : 4 * (a * (b * c) * d) ≤ m)
    (c2 : m * (w + 1) ≤ U) : a * (b * (c * ((d * (2 * U) + w) / m + 1))) ≤ U := by
  rw [← mul_assoc b, ← mul_assoc a, div_add_one (by linarith), ← mul_div_assoc, div_le_iff₀ (by linarith)]
  generalize a * (b * c) = t at t0 c1
  have u1 : w + m ≤ U := by linarith [mul_nonneg w579066 (sub_nonneg.2 m1)]
  have t1 : 4 * t ≤ m := by linarith [mul_nonneg t0 (sub_nonneg.2 d1)]
  have w647341 : 0 ≤ U := by linarith
  linarith [mul_le_mul_of_nonneg_right c1 w647341, mul_le_mul t1 u1 (by linarith) (by linarith), mul_nonneg w647341 (show 0 ≤ m by linarith)]
theorem w292663 : w806410 := fun w225675 w683317 w375114 w763651 w042049 cr en M κ δ D k ok => by
  obtain ⟨k₁, h₁⟩ : ∃ x, x = T 60 k := ⟨_, rfl⟩
  obtain ⟨J, w513829⟩ : ∃ x, x = W^[3 * T 42 k₁] k₁ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = W (W (W (W J))) := ⟨_, rfl⟩
  have a1 : k ≤ k₁ := h₁ ▸ w433651 _ _
  have a2 : k₁ ≤ J := w513829 ▸ w285617 (Nat.zero_le _) le_rfl
  have a3 : J ≤ u := hu ▸ w285617 (a := 0) (b := 4) (by omega) le_rfl
  have w560602 := w567125 u
  obtain ⟨M', D₁, o₁, x₁⟩ := w225675 M κ δ D k _ ok (W u) (((w177507 62 (w560616 1 0 ((Le.v570375 (w718892 (x := W u) 0)).add (Le.v570375 (w433651 0 _)))
    le_rfl)).trans (w059462 62 le_rfl)).trans (by
      rw [hu, w513829]
      refine (iterate_add_apply W 6 _ _).ge.trans ((w285617 le_rfl (h₁.trans_le (w059462 60 le_rfl))).trans ((iterate_succ_apply W _ k).ge.trans
        (w285617 (w560616 3 103 ((Le.add Le.v952775 (Le.mul Le.v952775 (Le.v570375 (w177507 103 h₁.le)))).add (Le.v458496 (a := 1) (by omega)))) le_rfl)))))
  rw [← h₁] at o₁
  have u1 : (1 : ℝ) ≤ u := Nat.one_le_cast.2 (le_trans (le_trans (by norm_num) (w896229 60 k)) (by omega))
  have key : ∀ (n : ℕ) (D : w886607 M' κ δ), D.v364617 k₁ (W u) → D.w892880 → ¬ D.w135607 1 (2 ^ n * u) := fun n => by
    induction n with
    | zero =>
      intro D o _
      rw [pow_zero, one_mul]
      exact (w375114 _ _ _ D _ _ o).2 u ((w177507 8 (w560616 1 0 ((Le.v570375 (w718892 (x := u) 0)).add (Le.v570375 (w433651 0 _))) le_rfl)).trans (w059462 8 le_rfl))
    | succ n ih =>
      intro D o w382937 lo
      have n1 : u ≤ 2 ^ n * (u : ℝ) := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
      rw [pow_succ', mul_assoc] at lo
      generalize 2 ^ n * (u : ℝ) = U at ih lo n1
      have w647341 : 0 ≤ U := by linarith
      obtain ⟨j, w630743, w367541, ⟨w222759⟩⟩ := w763651 _ _ _ D _ _ o (w059462 40) _ (fun x => W (W (T 95 x))) (by linarith) lo
        (fun _ _ h => w555204 (w555204 (w459084 le_rfl h))) fun x => (w459084 (by omega) le_rfl).trans ((w567125 _).trans (w567125 _))
      replace w367541 := (w367541.trans (w844177 (c := 3) w555204 (fun x => w555204 (w555204 (w059462 95 le_rfl))) _ _)).trans w513829.ge
      have w747348 : W (W (W (T 95 j))) ≤ u := hu ▸ w555204 (w555204 (w555204 (w059462 95 w367541)))
      have w583709 := (w567125 _).trans (w567125 (W (T 95 j)))
      have w462446 := w567125 (W (W (T 95 j)))
      have w810668 : T 50 j ≤ T 95 j := w459084 (by omega) le_rfl
      have w623347 := w433651 40 k₁
      have w355749 := w433651 50 j
      have w331617 : 65536 ≤ T 95 j := w896229 _ _
      obtain ⟨w794211⟩ := w042049 _ _ _ D _ _ o _ j _ _ _ w623347 w630743 w810668 le_rfl (by omega) (by linarith) lo w222759
      have c1 : 4 * (T 4 k₁ * (T 40 (T 50 j) * T 20 (T 50 j)) * T 4 (T 40 k₁)) ≤ T 95 j := w560616 4 91 (Le.mul Le.v952775
        (((Le.v570375 (w459084 (by omega) (by omega))).mul ((Le.v570375 (w177507 91 le_rfl)).mul (Le.v570375 (w177507 91 le_rfl)))).mul
          (Le.v570375 (w459084 (by omega) w630743))))
      have c2 : T 95 j * (W (W (T 95 j)) + 1) ≤ u :=
        ((w560616 2 0 ((Le.v570375 (w718892 0 w583709)).mul ((Le.v570375 (w433651 0 _)).add Le.v952775)) le_rfl).trans (w059462 _ le_rfl)).trans w747348
      have w915672 := cr _ _ _ D _ _ o _ _ _ _ (by omega) (by omega) ((w177507 33 (w560616 2 0 (((Le.v570375 (w718892 (x := u) 0)).add (Le.v570375 (w718892 0))).add
        (Le.v570375 (w718892 0 w747348))) le_rfl)).trans (w059462 33 le_rfl)) (by positivity) w794211
      have p : ∀ a x, (1 : ℝ) ≤ (T a x : ℕ) := fun a x => Nat.one_le_cast.2 (le_trans (by norm_num) (w896229 a x))
      have p1 := p 4 k₁
      have p2 := p 40 (T 50 j)
      have w042049 := p 20 (T 50 j)
      have w182631 := p 4 (T 40 k₁)
      have w682313 := p 95 j
      replace en := fun ε => en _ _ _ D _ _ o (T 50 j) ε (by omega)
      replace w683317 := fun g U => w683317 _ _ _ D _ _ o g U w382937 (by omega)
      replace c1 := (Nat.cast_le (α := ℝ)).2 c1
      replace c2 := ((Nat.cast_le (α := ℝ)).2 c2).trans n1
      have w734003 := (W (W (T 95 j))).cast_nonneg (α := ℝ)
      push_cast at c1 c2
      generalize ((T 4 k₁ : ℕ) : ℝ) = a, ((T 40 (T 50 j) : ℕ) : ℝ) = b, ((T 20 (T 50 j) : ℕ) : ℝ) = c, ((T 4 (T 40 k₁) : ℕ) : ℝ) = d,
        ((W (W (T 95 j)) : ℕ) : ℝ) = w, ((T 95 j : ℕ) : ℝ) = m at c1 c2 w915672 p1 p2 w042049 w182631 w682313 w734003 en w683317
      have e1 : 1 ≤ c * ((d * (2 * U) + w) / m + 1) := one_le_mul_of_one_le_of_one_le w042049 (le_add_of_nonneg_left (by positivity))
      obtain ⟨g, g1, g2⟩ := en _ e1 w382937 w915672
      obtain ⟨D', o', w404413, lo'⟩ := w683317 g _ g1 (one_le_mul_of_one_le_of_one_le p2 e1) g2
      exact ih D' o' w404413 fun z hz => (lo' z hz).trans (w755921 (by positivity) w182631 w682313 w734003 c1 c2)
  obtain ⟨U, hU⟩ := (w375114 _ _ _ D₁ _ _ o₁).1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt U one_lt_two
  exact key n D₁ o₁ x₁ fun z hz => (hU z hz).trans (hn.le.trans (le_mul_of_one_le_right (by positivity) u1))

end w858682.Z
