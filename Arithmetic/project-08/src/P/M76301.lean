module

public import P.M57350

@[expose] public section

namespace w387988

open WeierstrassCurve

section Bounds

variable {L : Type} [Field L] {v : AbsoluteValue L ℝ}

private lemma w263749 (w573381 : IsNonarchimedean v) {a b : L} {M : ℝ} (ha : v a ≤ M)
    (hb : v b ≤ M) : v (a + b) ≤ M :=
  (w573381 a b).trans (max_le ha hb)

private lemma w844810 (w573381 : IsNonarchimedean v) {a b : L} {M : ℝ} (ha : v a ≤ M)
    (hb : v b ≤ M) : v (a - b) ≤ M := by
  rw [sub_eq_add_neg]
  exact w263749 w573381 ha (by rwa [map_neg_eq_map])

private lemma w099342 (a : L) {b : L} {M : ℝ} (ha : v a ≤ 1) (hb : v b ≤ M) :
    v (a * b) ≤ M := by
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) ha).trans hb

private lemma w003217 (a : L) (n : ℕ) (ha : v a ≤ 1) : v (a ^ n) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one₀ (v.nonneg _) ha

private lemma v618140 (w573381 : IsNonarchimedean v) {a b : L} (h : v b < v a) :
    v (a + b) = v a := by
  refine le_antisymm ((w573381 a b).trans (max_le le_rfl h.le)) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h' := w573381 (a + b) (-b)
  rw [add_neg_cancel_right, map_neg_eq_map] at h'
  exact absurd h' (not_le.2 (max_lt hlt h))

private lemma v546104 (w573381 : IsNonarchimedean v) {p n : ℕ} (hp : v (p : L) < 1)
    (hn : Nat.Coprime n p) : v (n : L) = 1 := by
  have hint : ∀ m : ℤ, v (m : L) ≤ 1 := fun m =>
    w573381.apply_intCast_le_one (by simp) (by simp) (fun a => map_neg_eq_map v a)
  refine le_antisymm (w573381.apply_natCast_le_one (by simp) (by simp)) ?_
  by_contra hlt
  rw [not_le] at hlt
  have hg := Nat.gcd_eq_gcd_ab n p
  rw [Nat.Coprime.gcd_eq_one hn] at hg
  have w977443 : (1 : L) = (n : L) * (Nat.gcdA n p : L) + (p : L) * (Nat.gcdB n p : L) := by
    have h' := congrArg (Int.cast : ℤ → L) hg
    push_cast at h'
    exact h'
  have h1 : v (1 : L) < 1 := by
    rw [w977443]
    refine lt_of_le_of_lt (w573381 _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (v.nonneg _) (hint _)) hlt
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (v.nonneg _) (hint _)) hp
  simp at h1

private lemma w040624 (w573381 : IsNonarchimedean v) {A B X : L} (hA : v A ≤ 1)
    (hB : v B ≤ 1) (h4 : v (4 : L) = 1) (hD : v (4 * A ^ 3 + 27 * B ^ 2) = 1) :
    max (v (4 * (X ^ 3 + A * X + B))) (v (X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2)) =
      max 1 (v X) ^ 4 := by
  have hn : ∀ n : ℕ, v (n : L) ≤ 1 := fun n => w573381.apply_natCast_le_one (by simp) (by simp)
  have h2 : v (2 : L) ≤ 1 := by exact_mod_cast hn 2
  have h3 : v (3 : L) ≤ 1 := by exact_mod_cast hn 3
  have h5 : v (5 : L) ≤ 1 := by exact_mod_cast hn 5
  have w376869 : v (8 : L) ≤ 1 := by exact_mod_cast hn 8
  have h12 : v (12 : L) ≤ 1 := by exact_mod_cast hn 12
  have w306891 : v (16 : L) ≤ 1 := by exact_mod_cast hn 16
  have w353514 : v (27 : L) ≤ 1 := by exact_mod_cast hn 27
  rcases le_or_gt (v X) 1 with hX | hX
  · rw [max_eq_left hX, one_pow]
    have hg : v (X ^ 3 + A * X + B) ≤ 1 :=
      w263749 w573381 (w263749 w573381 (w003217 X 3 hX) (w099342 A hA hX)) hB
    have w504046 : v (4 * (X ^ 3 + A * X + B)) ≤ 1 := w099342 4 h4.le hg
    have hφ : v (X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2) ≤ 1 :=
      w263749 w573381 (w844810 w573381 (w844810 w573381 (w003217 X 4 hX)
        (w099342 _ (w099342 2 h2 hA) (w003217 X 2 hX)))
        (w099342 _ (w099342 8 w376869 hB) hX)) (w003217 A 2 hA)
    refine le_antisymm (max_le w504046 hφ) ?_
    by_contra hlt
    rw [not_le] at hlt
    have hf : v (12 * X ^ 2 + 16 * A) ≤ 1 :=
      w263749 w573381 (w099342 12 h12 (w003217 X 2 hX)) (w099342 16 w306891 hA)
    have hh : v (3 * X ^ 3 - 5 * A * X - 27 * B) ≤ 1 :=
      w844810 w573381 (w844810 w573381 (w099342 3 h3 (w003217 X 3 hX))
        (w099342 _ (w099342 5 h5 hA) hX)) (w099342 27 w353514 hB)
    have w759487 : 4 * (4 * A ^ 3 + 27 * B ^ 2) =
        (12 * X ^ 2 + 16 * A) * (X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2) -
          (3 * X ^ 3 - 5 * A * X - 27 * B) * (4 * (X ^ 3 + A * X + B)) := by ring
    have w740289 : v (4 * (4 * A ^ 3 + 27 * B ^ 2)) < 1 := by
      rw [w759487, sub_eq_add_neg]
      refine lt_of_le_of_lt (w573381 _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) hf) (lt_of_le_of_lt
          (le_max_right _ _) hlt)
      · rw [map_neg_eq_map, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) hh) (lt_of_le_of_lt
          (le_max_left _ _) hlt)
    rw [map_mul, h4, hD, one_mul] at w740289
    exact lt_irrefl _ w740289
  · have w966046 : (0 : ℝ) ≤ v X := v.nonneg X
    rw [max_eq_right hX.le]
    have hX1 : 1 ≤ v X := hX.le
    have hX2 : v X ≤ v X ^ 2 := le_self_pow₀ hX1 (by norm_num)
    have w555566 : v X ≤ v X ^ 3 := le_self_pow₀ hX1 (by norm_num)
    have w463467 : (1 : ℝ) ≤ v X ^ 2 := one_le_pow₀ hX1
    have w258586 : (1 : ℝ) ≤ v X ^ 3 := one_le_pow₀ hX1
    have w777271 : v X ^ 2 < v X ^ 4 := pow_lt_pow_right₀ hX (by norm_num)
    have w341115 : v X ^ 3 < v X ^ 4 := pow_lt_pow_right₀ hX (by norm_num)
    have hφ : v (X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2) = v X ^ 4 := by
      have he : X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2 =
          X ^ 4 + (A ^ 2 - 2 * A * X ^ 2 - 8 * B * X) := by ring
      have hr : v (A ^ 2 - 2 * A * X ^ 2 - 8 * B * X) ≤ v X ^ 2 :=
        w844810 w573381 (w844810 w573381 ((w003217 A 2 hA).trans w463467)
          (w099342 _ (w099342 2 h2 hA) (by rw [map_pow])))
          (w099342 _ (w099342 8 w376869 hB) hX2)
      rw [he, v618140 w573381 (by rw [map_pow]; exact lt_of_le_of_lt hr w777271), map_pow]
    have hg : v (4 * (X ^ 3 + A * X + B)) ≤ v X ^ 3 :=
      w099342 4 h4.le (w263749 w573381 (w263749 w573381 (by rw [map_pow])
        (w099342 A hA w555566)) (hB.trans w258586))
    rw [hφ]
    exact max_eq_right (hg.trans w341115.le)

end Bounds

section w569116

variable {L : Type} [Field L]

private lemma w344538 (W : WeierstrassCurve L) (δ : L) (hδ : δ ≠ 0) (x : L) :
    11664 * w526547 W x = δ ^ 6 * (((36 * x + 3 * W.b₂) / δ ^ 2) ^ 3 +
      (-27 * W.c₄ / δ ^ 4) * ((36 * x + 3 * W.b₂) / δ ^ 2) + (-54 * W.c₆ / δ ^ 6)) := by
  simp only [w526547, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  field_simp
  ring

open Classical in
private lemma w013410 (W : WeierstrassCurve L) (P : W.toAffine.Point) (hP : P ≠ 0)
    (h2 : P + P ≠ 0) :
    (P + P).xRep 0 * w526547 W (P.xRep 0) =
      P.xRep 0 ^ 4 - W.b₄ * P.xRep 0 ^ 2 - 2 * W.b₆ * P.xRep 0 - W.b₈ ∧
      w526547 W (P.xRep 0) ≠ 0 := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    by_cases hy : y = W.toAffine.negY x y
    · exact absurd (Affine.Point.add_self_of_Y_eq hy) h2
    rw [Affine.Point.add_self_of_Y_ne hy]
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      (Affine.equation_iff x y).1 h.1
    have hd : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
      intro h0
      apply hy
      simp only [Affine.negY]
      linear_combination h0
    have hψ : w526547 W x = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
      simp only [w526547, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      linear_combination (-4 : L) * heq
    refine ⟨?_, by rw [hψ]; exact pow_ne_zero 2 hd⟩
    set ℓ := W.toAffine.slope x x y y with w832117
    have hℓ : ℓ * (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
      have hd' : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by
        simp only [Affine.negY]
        ring
      rw [w832117, Affine.slope_of_Y_ne rfl hy, hd', div_mul_cancel₀ _ hd]
    simp only [Affine.addX, w526547, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination (ℓ * (2 * y + W.a₁ * x + W.a₃) + (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ -
      W.a₁ * y) + W.a₁ * (2 * y + W.a₁ * x + W.a₃)) * hℓ +
      (-4 * (ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x - x) - (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x)) * heq

private lemma w652279 (W : WeierstrassCurve L) (x : L) :
    46656 * (36 * (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) + 3 * W.b₂ * w526547 W x) =
      (36 * x + 3 * W.b₂) ^ 4 + 54 * W.c₄ * (36 * x + 3 * W.b₂) ^ 2 +
        432 * W.c₆ * (36 * x + 3 * W.b₂) + 729 * W.c₄ ^ 2 := by
  simp only [w526547, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  linear_combination (-419904 : L) * W.b_relation

open Classical in
private lemma w266188 (W : WeierstrassCurve L) (δ : L) (hδ : δ ≠ 0)
    (w314711 : (11664 : L) ≠ 0) (P : W.toAffine.Point) (hP : P ≠ 0) (h2 : P + P ≠ 0) :
    4 * (w615849 W δ P ^ 3 + (-27 * W.c₄ / δ ^ 4) * w615849 W δ P +
        (-54 * W.c₆ / δ ^ 6)) * w615849 W δ (P + P) =
      w615849 W δ P ^ 4 - 2 * (-27 * W.c₄ / δ ^ 4) * w615849 W δ P ^ 2 -
        8 * (-54 * W.c₆ / δ ^ 6) * w615849 W δ P + (-27 * W.c₄ / δ ^ 4) ^ 2 ∧
    w615849 W δ P ^ 3 + (-27 * W.c₄ / δ ^ 4) * w615849 W δ P +
      (-54 * W.c₆ / δ ^ 6) ≠ 0 := by
  obtain ⟨h1, hψ⟩ := w013410 W P hP h2
  have hs := w344538 W δ hδ (P.xRep 0)
  simp only [w615849]
  have hg : ((36 * P.xRep 0 + 3 * W.b₂) / δ ^ 2) ^ 3 +
      (-27 * W.c₄ / δ ^ 4) * ((36 * P.xRep 0 + 3 * W.b₂) / δ ^ 2) + (-54 * W.c₆ / δ ^ 6) =
      11664 * w526547 W (P.xRep 0) / δ ^ 6 := by
    rw [hs]
    field_simp
  rw [hg]
  refine ⟨?_, div_ne_zero (mul_ne_zero w314711 hψ) (pow_ne_zero 6 hδ)⟩
  calc _ = 46656 * (36 * ((P + P).xRep 0 * w526547 W (P.xRep 0)) +
        3 * W.b₂ * w526547 W (P.xRep 0)) / δ ^ 8 := by
        field_simp
        ring
    _ = ((36 * P.xRep 0 + 3 * W.b₂) ^ 4 + 54 * W.c₄ * (36 * P.xRep 0 + 3 * W.b₂) ^ 2 +
        432 * W.c₆ * (36 * P.xRep 0 + 3 * W.b₂) + 729 * W.c₄ ^ 2) / δ ^ 8 := by
        rw [h1, w652279]
    _ = _ := by
        field_simp
        ring

end w569116

private lemma w434275 {G : Type} [AddCommGroup G] (f : G → ℝ) {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) {T : G} (hT : addOrderOf T = p) :
    ∏ k ∈ Finset.Ico 1 p, f (k • T + k • T) = ∏ k ∈ Finset.Ico 1 p, f (k • T) := by
  have hrw : ∀ k : ℕ, k • T + k • T = ((2 * k) % p) • T := fun k => by
    rw [← two_nsmul, smul_smul, ← hT, mod_addOrderOf_nsmul]
  simp_rw [hrw]
  have hmem : ∀ k ∈ Finset.Ico 1 p, (2 * k) % p ∈ Finset.Ico 1 p := by
    intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ hp.pos⟩
    rcases (Nat.Prime.dvd_mul hp).1 (Nat.dvd_of_mod_eq_zero h0) with h | h
    · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hinj : Set.InjOn (fun k => (2 * k) % p) (Finset.Ico 1 p : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    have hcop : Nat.gcd p 2 = 1 :=
      Nat.Coprime.gcd_eq_one ((Nat.coprime_primes hp Nat.prime_two).2 (by omega))
    have h := Nat.ModEq.cancel_left_of_coprime hcop (show 2 * a ≡ 2 * b [MOD p] from hab)
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at h
    exact h
  have himage : (Finset.Ico 1 p).image (fun k => (2 * k) % p) = Finset.Ico 1 p := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
      exact hmem k hk
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.prod_image (f := fun m => f (m • T)) hinj, himage]

theorem w151860 : w176996 := by
  classical
  intro L _ v W δ p T w573381 hΔ hp w729210 hvp hj hδ hT
  have w522544 : δ ≠ 0 := by
    rintro rfl
    exact hΔ (by rw [← hδ]; ring)
  have hcop : ∀ q : ℕ, q.Prime → q < p → Nat.Coprime q p := fun q hq hqp =>
    (Nat.coprime_primes hq hp).2 (by omega)
  have h2 : v (2 : L) = 1 := by
    exact_mod_cast v546104 w573381 hvp (hcop 2 Nat.prime_two (by omega))
  have h3 : v (3 : L) = 1 := by
    exact_mod_cast v546104 w573381 hvp (hcop 3 Nat.prime_three (by omega))
  have hunit : ∀ a b : ℕ, v ((2 : L) ^ a * 3 ^ b) = 1 := fun a b => by
    rw [map_mul, map_pow, map_pow, h2, h3, one_pow, one_pow, one_mul]
  have h4 : v (4 : L) = 1 := by
    rw [show (4 : L) = 2 ^ 2 * 3 ^ 0 by norm_num]; exact hunit 2 0
  have w353514 : v (27 : L) = 1 := by
    rw [show (27 : L) = 2 ^ 0 * 3 ^ 3 by norm_num]; exact hunit 0 3
  have w666177 : v (54 : L) = 1 := by
    rw [show (54 : L) = 2 ^ 1 * 3 ^ 3 by norm_num]; exact hunit 1 3
  have w314711 : v (11664 : L) = 1 := by
    rw [show (11664 : L) = 2 ^ 4 * 3 ^ 6 by norm_num]; exact hunit 4 6
  have w619423 : v (136048896 : L) = 1 := by
    rw [show (136048896 : L) = 2 ^ 8 * 3 ^ 12 by norm_num]; exact hunit 8 12
  have w576830 : 0 < v δ := v.pos w522544
  have w684780 : v W.Δ = v δ ^ 12 := by rw [← hδ, map_pow]
  have w148024 : v W.c₄ ≤ v δ ^ 4 := by
    have h' : v W.c₄ ^ 3 ≤ (v δ ^ 4) ^ 3 := by rw [← pow_mul, ← w684780]; exact hj
    exact (pow_le_pow_iff_left₀ (v.nonneg _) (by positivity) (by norm_num)).1 h'
  have w833170 : v W.c₆ ≤ v δ ^ 6 := by
    have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    have h1728 : v (1728 : L) ≤ 1 := by
      exact_mod_cast w573381.apply_natCast_le_one (n := 1728) (by simp) (by simp)
    have h' : v W.c₆ ^ 2 ≤ (v δ ^ 6) ^ 2 := by
      rw [← map_pow, hrel, ← pow_mul]
      refine w844810 w573381 ?_ (w099342 _ h1728 w684780.le)
      rw [map_pow, show 6 * 2 = 4 * 3 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (v.nonneg _) w148024 3
    exact (pow_le_pow_iff_left₀ (v.nonneg _) (by positivity) (by norm_num)).1 h'
  obtain ⟨A, w948971⟩ : ∃ A : L, A = -27 * W.c₄ / δ ^ 4 := ⟨_, rfl⟩
  obtain ⟨B, w332491⟩ : ∃ B : L, B = -54 * W.c₆ / δ ^ 6 := ⟨_, rfl⟩
  have hA : v A ≤ 1 := by
    rw [w948971, map_div₀, map_mul, map_neg_eq_map, w353514, one_mul, map_pow,
      div_le_one (pow_pos w576830 4)]
    exact w148024
  have hB : v B ≤ 1 := by
    rw [w332491, map_div₀, map_mul, map_neg_eq_map, w666177, one_mul, map_pow,
      div_le_one (pow_pos w576830 6)]
    exact w833170
  have hD : v (4 * A ^ 3 + 27 * B ^ 2) = 1 := by
    have he : 4 * A ^ 3 + 27 * B ^ 2 = -136048896 := by
      rw [w948971, w332491]
      field_simp
      linear_combination 78732 * W.c_relation + 136048896 * hδ
    rw [he, map_neg_eq_map, w619423]
  have w713276 : ∀ m ∈ Finset.Ico 1 p, m • T ≠ 0 := by
    intro m hm h0
    rw [Finset.mem_Ico] at hm
    have := Nat.le_of_dvd (by omega) (hT ▸ addOrderOf_dvd_of_nsmul_eq_zero h0)
    omega
  have hrw : ∀ k : ℕ, k • T + k • T = ((2 * k) % p) • T := fun k => by
    rw [← two_nsmul, smul_smul, ← hT, mod_addOrderOf_nsmul]
  have hne2 : ∀ k ∈ Finset.Ico 1 p, k • T + k • T ≠ 0 := by
    intro k hk
    rw [hrw]
    apply w713276
    rw [Finset.mem_Ico] at hk ⊢
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ hp.pos⟩
    rcases (Nat.Prime.dvd_mul hp).1 (Nat.dvd_of_mod_eq_zero h0) with h | h
    · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have w537133 : (11664 : L) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at w314711
    exact zero_ne_one w314711
  have hψ : ∀ P : W.toAffine.Point, v (w526547 W (P.xRep 0)) =
      v δ ^ 6 * v (w615849 W δ P ^ 3 + A * w615849 W δ P + B) := by
    intro P
    have hs := congrArg v (w344538 W δ w522544 (P.xRep 0))
    rw [map_mul, w314711, one_mul, map_mul, map_pow] at hs
    rw [hs, w948971, w332491]
    rfl
  have w036682 : ∀ P : W.toAffine.Point, P ≠ 0 → P + P ≠ 0 →
      v (w615849 W δ P ^ 3 + A * w615849 W δ P + B) *
          max 1 (v (w615849 W δ (P + P))) = max 1 (v (w615849 W δ P)) ^ 4 := by
    intro P hP hP2
    obtain ⟨hd, hg0⟩ := w266188 W δ w522544 w537133 P hP hP2
    rw [← w948971, ← w332491] at hd hg0
    have hm := w040624 w573381 hA hB h4 hD (X := w615849 W δ P)
    rw [← hd, map_mul, map_mul, map_mul, h4, one_mul] at hm
    have w173606 : 0 < v (w615849 W δ P ^ 3 + A * w615849 W δ P + B) := v.pos hg0
    rw [← hm, mul_max_of_nonneg _ _ w173606.le, mul_one]
  set M : ℕ → ℝ := fun k => max 1 (v (w615849 W δ (k • T))) with w357003
  set g : ℕ → ℝ := fun k =>
    v (w615849 W δ (k • T) ^ 3 + A * w615849 W δ (k • T) + B) with w799495
  have w728137 : (∏ k ∈ Finset.Ico 1 p, g k) * ∏ k ∈ Finset.Ico 1 p, M k =
      (∏ k ∈ Finset.Ico 1 p, M k) ^ 4 := by
    have w063764 := w434275 (fun P => max 1 (v (w615849 W δ P))) hp
      (by omega) hT
    calc (∏ k ∈ Finset.Ico 1 p, g k) * ∏ k ∈ Finset.Ico 1 p, M k =
        (∏ k ∈ Finset.Ico 1 p, g k) *
          ∏ k ∈ Finset.Ico 1 p, max 1 (v (w615849 W δ (k • T + k • T))) :=
          congrArg _ w063764.symm
      _ = ∏ k ∈ Finset.Ico 1 p, M k ^ 4 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun k hk => w036682 _ (w713276 k hk) (hne2 k hk)
      _ = _ := Finset.prod_pow _ _ _
  have w931902 : 0 < ∏ k ∈ Finset.Ico 1 p, M k :=
    Finset.prod_pos fun k _ => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hg3 : ∏ k ∈ Finset.Ico 1 p, g k = (∏ k ∈ Finset.Ico 1 p, M k) ^ 3 := by
    apply mul_right_cancel₀ w931902.ne'
    rw [w728137]
    ring
  have w502249 : v (w546650 W p T) = (∏ k ∈ Finset.Ico 1 p, g k) ^ 2 := by
    rw [w546650, map_div₀, map_pow, map_pow, map_prod, w684780]
    rw [Finset.prod_congr rfl fun k _ => hψ (k • T), Finset.prod_mul_distrib,
      Finset.prod_const, Nat.card_Ico]
    have w462571 : ((v δ ^ 6) ^ (p - 1)) ^ 2 = (v δ ^ 12) ^ (p - 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      ring_nf
    rw [mul_pow, w462571, mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ w576830.ne'))]
  rw [w502249, hg3, ← pow_mul, Finset.prod_pow]

end w387988
