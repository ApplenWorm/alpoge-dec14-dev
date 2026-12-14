import P.M94257
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w456828.C
open MvPolynomial Module Matrix w901613.w546555
open E291425 (w687479 w704041 w042895)
open w955610 (v818239)
noncomputable section
attribute [local irreducible] w456828.w731930

theorem w619618.mono {f : w463224 2} {J β β' : ℕ} {H H' : ℝ} (h : w619618 f J β H) (a : β ≤ β') (b : H ≤ H') : w619618 f J β' H' :=
  let ⟨E, V, ⟨e1, e2⟩, v⟩ := h
  ⟨E, V, ⟨fun i => ⟨(e1 i).1, (e1 i).2.1, (e1 i).2.2.trans a⟩, e2⟩, fun i =>
    ⟨⟨(v i).1.1, (v i).1.2.trans a⟩, (v i).2.1.trans b, (v i).2.2⟩⟩
theorem w750724.mono {f : w463224 2} {E : v288669 2} {L L' : ℕ} (h : w750724 f E L) (a : L' ≤ L) : w750724 f E L' :=
  ⟨h.1, h.2.1, fun s t x y => h.2.2 s t x (y.trans a)⟩
theorem w225644 {k x y : ℕ} (h : k + x + 4 ≤ y) : T k x ≤ w731930 y 1 := (w746912 k x).trans (w249048 h 1)

theorem w396532 (one : w018890) (w331617 : w442963) (a7 : w945029) (w201982 : w316062) (w123075 : w795233) (w550863 : w526792) (w683395 : w433369) : w684183 := by
  intro f n J c j hn hj w
  have d2 := c.w942729.1
  obtain ⟨L, hL⟩ : ∃ L, L = T (220 * f.d) f.d := ⟨_, rfl⟩
  rw [← hL] at w
  have w444354 : f.d ≤ L := hL ▸ w433651 _ _
  have bL : 65536 ≤ L := hL ▸ w896229 _ _
  have w433119 : ∀ k ≤ 150, T k L ≤ n := fun k a => (w161764 (w938509 hL.le)).trans hn
  have w779333 : ∀ k ≤ 150, T k L ≤ c.m j := fun k a => (w225644 ((show k + L + 4 ≤ L + 65536 by omega).trans
    (w765902 25 _))).trans w.2.2.1
  have L1 : L + f.d ≤ T 1 L := w560616 1 0 ((Le.v570375 (w433651 0 L)).add (Le.v570375 (w718892 0 w444354)))
  have w647341 : 0 ≤ c.U := zero_le_one.trans c.w942729.2.1
  have w585370 : 15 * T 34 L ≤ J := c.w756520 (w560616 1 34 (Le.mul Le.v952775 (Le.v570375 le_rfl)) le_rfl) (w718892 _ w444354) (w433119 _ (by omega))
  have w153466 : 65536 ≤ T 34 L := w896229 _ _
  have src : ∀ β k : ℕ, β ≤ T 34 L → k ≤ T 34 L → ¬ w619618 f J β (k * c.U) := fun β k a b h => w550863 f n J c _ j (w718892 _ w444354)
    ((w938509 le_rfl).trans (w433119 _ (by omega))) (by omega) (h.mono a (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) w647341))
    ((w938509 le_rfl).trans (w779333 _ (by omega)))
  by_cases w553964 : ∃ E, E ∣ f.v511422 ∧ w750724 f E L
  · obtain ⟨E, e1, e2⟩ := w553964
    by_cases w312980 : ∀ i ≤ 4, (T 20 f.d : ℕ) * (w381933 (c.ι (j + i)) E).encard ≤ c.m (j + i)
    · obtain ⟨e, he, P, p1, p2, w042049⟩ := a7 f _ c.tow151962 j E d2 (by omega) (e2.mono (by omega)) e1
        ((w459084 le_rfl w444354).trans (w779333 30 (by omega))) w312980
      have w694113 : f.d + 1 + e ≤ T 12 L := by
        have := w161764 he le_rfl w444354
        exact w560616 2 10 (((Le.v570375 (w718892 _ w444354)).add Le.v952775).add (Le.v570375 this))
      have := (w683395 f n J c 1 e P one_pos ((w938509 w694113).trans (w433119 _ (by omega))) p1 p2 (by rwa [f.v400021]) j (by omega)).le (c.pr j) p1 p2
      have := w779333 12 (by omega)
      omega
    push Not at w312980
    obtain ⟨i, w532452, hi⟩ := w312980
    obtain ⟨B, w747348, w583709⟩ := w331617 f _ c.tow151962 _ L j (j + i) E d2 (le_trans (w177507 _ (w560616 1 20
      ((Le.v570375 (w433651 _ _)).add (Le.v570375 le_rfl)) le_rfl)) hL.ge) w (by omega) (by omega) e2 e1 hi
    have := (w433651 _ _).trans w747348
    exact src _ _ (w718892 _) (w161764 (w935568 (j := 10) w747348)) (w201982 f _ B E J c.w942729 (e2.mono w747348) w583709)
  rcases w123075 f _ L J c.w942729 (by omega) (fun E a b => w553964 ⟨E, a, b⟩) with h | ⟨G, g1, ⟨G', g2⟩, w731638⟩
  · exact src _ _ (w177507 34 L1) (w177507 34 L1) h
  obtain ⟨w456038, a, a0, w475049⟩ := v387518 f _ c.tow151962 j J (by omega)
  have w303567 := one _ _ _ _ _ _ a (c.pr j) a0 w475049 ((c.one j (by omega) 1 _ G {y | eval y G = 0} one_pos g1 ((w560616 3 3
    ((Le.v570375 (w459084 le_rfl w444354)).mul ((Le.v570375 (w718892 _ w444354)).pow Le.v952775)) le_rfl).trans (w433119 6 (by omega))) (fun _ => id)
    (fun y h x => (w901613.v565175 g1.1.2 x y).trans (mul_eq_zero_of_right _ h)) (by rw [f.v400021]; exact w731638)).anti fun t h => by
      obtain ⟨s, h⟩ := w670847 f h
      replace h : eval (f.v987712^[s] (v749107 (c.ι j) t.rep)) G = 0 := by rw [g2, map_mul, h, zero_mul]
      induction s with
      | zero => exact h
      | succ s ih => exact ih ((w731638 _).2 (by rwa [Function.iterate_succ_apply'] at h)))
  have w824431 := c.le (j + J) (by omega)
  have w353047 : 2 * c.D ≤ f.d ^ J := (Nat.mul_le_mul (by have := w433119 34 (by omega); omega)
    (Nat.le_self_pow (show ex f.d ≠ 0 by rw [ex]; omega) _)).trans c.w641148
  exact ((Nat.mul_le_mul_right _ w353047).trans (w456038.ge.trans (Nat.mul_le_mul_left _ w824431))).not_gt
    ((Nat.mul_lt_mul_of_pos_right w303567 c.w975546).trans_eq (mul_right_comm _ _ _))

theorem w126701 {m : ℕ → ℕ} {δ D M R : ℕ} (h2 : 2 ≤ δ) (h : ∀ j ≤ R, m j ≤ D) (r j : ℕ) (a : D < δ ^ r * m j) (b : j + r * M ≤ R) :
    ∃ j', j ≤ j' ∧ j' + M ≤ R ∧ m j ≤ m j' ∧ ∀ i ≤ M, m (j' + i) ≤ δ * m j' := by
  induction r generalizing j with
  | zero => rw [pow_zero, one_mul] at a; exact absurd (h j (by omega)) (by omega)
  | succ r ih =>
    rw [Nat.succ_mul] at b
    by_cases e : ∀ i ≤ M, m (j + i) ≤ δ * m j
    · exact ⟨j, le_rfl, by omega, le_rfl, e⟩
    push Not at e
    obtain ⟨i, e1, e2⟩ := e
    obtain ⟨j', c, c1, c2, c'⟩ := ih (j + i) (a.trans_le (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ e2.le)) (by omega)
    exact ⟨j', by omega, c1, ((Nat.le_mul_of_pos_left _ (by omega)).trans e2.le).trans c2, c'⟩

theorem w847296 : w103633 := fun w059037 w115491 w375114 δ h2 => by
  obtain ⟨L, hL⟩ : ∃ L, L = T (220 * δ) δ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = w731930 (T 25 L) 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = T 120 b := ⟨_, rfl⟩
  have w444354 : δ ≤ T 0 L := w718892 0 (hL ▸ w433651 _ _)
  have w747348 : T (300 * δ) δ ≤ b := hb ▸ w225644 (w560616 3 0 (((Le.mul Le.v952775 (Le.v570375 w444354)).add (Le.v570375 w444354)).add Le.v952775))
  have w084172 : L ≤ b := hL ▸ (w459084 (by omega) le_rfl).trans w747348
  have w271599 : δ ≤ b := (w433651 _ _).trans w747348
  have w791763 : b ≤ n := hn ▸ w433651 _ _
  refine ⟨n * n, ?_, ⟨fun d => ?_⟩⟩
  · have l : Le (120 + (0 + 1)) b n := hn ▸ (Le.v570375 le_rfl).T 120
    refine ((l.mul l) ((w896229 _ _).mono w747348)).trans ?_
    rw [hb, w506559]
    exact w249048 (w560616 1 (220 * δ + 26) (Le.add Le.v952775 (Le.v570375 (w177507 _ hL.le)))) 1
  obtain ⟨F, rfl, ⟨c⟩⟩ := w059037 δ n h2 (((w459084 (by omega) le_rfl).trans w747348).trans w791763) d
  generalize d.J = J at c
  have w : F.d ^ (L + T 60 b + L) ≤ n := le_trans (w560616 4 60 ((Le.v570375 (w718892 _ w271599)).pow
    (((Le.v570375 (w718892 _ w084172)).add (Le.v570375 le_rfl)).add (Le.v570375 (w718892 _ w084172))))) hn.ge
  have w' := c.w499190 w
  obtain ⟨i, w674330, w399631⟩ := w375114 F n J c b L w271599 hn.ge (by omega)
  have a : L + T 60 b + L + Nat.log F.d c.D * L ≤ J := (Nat.pow_le_pow_iff_right h2).1 (le_trans (by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul w ((Nat.pow_le_pow_left (Nat.pow_log_le_self _ c.w975546.ne') L).trans
      (Nat.pow_le_pow_right c.w975546 hL.le))) c.w641148)
  obtain ⟨j, w630743, w367541, w030712, w437510⟩ := w126701 (R := J) (M := L) h2 (fun j e => c.le j (by omega)) (Nat.log F.d c.D + 1) (L + i)
    ((Nat.lt_pow_succ_log_self h2 _).trans_le (Nat.le_mul_of_pos_right _ (c.pr _).v585129)) (by rw [Nat.succ_mul]; omega)
  exact w115491 F n J c j (w747348.trans w791763) (by omega) (hL ▸ ⟨by omega, by omega, by omega, w437510⟩)

end
end w456828.C
