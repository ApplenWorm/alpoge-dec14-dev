import P.M83913

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208

open HahnSeries (single)

variable {R : Type} [CommRing R]

private def w027258 (N : ℕ) (y : R⸨X⸩) : Prop := ∀ k : ℕ, N ≤ k → y.coeff (-(k : ℤ)) = 0

private theorem w027258.mono {N N' : ℕ} {y : R⸨X⸩} (h : w027258 N y) (hN : N ≤ N') :
    w027258 N' y := fun k hk => h k (hN.trans hk)

private theorem w027258.v821012 {N : ℕ} {y : R⸨X⸩} (h : w027258 N y) (m : ℤ)
    (hm : m + N < 1) : y.coeff m = 0 := by
  have := h (-m).toNat (by omega)
  rwa [show (-(((-m).toNat : ℕ) : ℤ)) = m by omega] at this

private theorem w635328 (y : R⸨X⸩) : ∃ N, w027258 N y := by
  refine ⟨(-y.order).toNat + 1, fun k hk => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  omega

private theorem w258193 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : w575226 μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : w027258 N y) : w027258 N (Φ y) := fun k hk =>
  (hΦ (1 - N) y fun m hm => hy.v821012 m (by omega)).1 _ (by omega)

private theorem w846433 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : w575226 μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : w027258 N (Φ y)) : w027258 N y := by
  intro k hk
  by_contra w713276
  have hy0 : y ≠ 0 := fun h => w713276 (by simp [h])
  have hle := HahnSeries.order_le_of_coeff_ne_zero w713276
  have h1 := (hΦ y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
  have h2 := hy.v821012 y.order (by omega)
  rw [h2, eq_comm, Units.mul_right_eq_zero, HahnSeries.coeff_order_eq_zero] at h1
  exact hy0 h1

private theorem w081679 {g : ℕ} {G : Finset ℕ} (hG : w147810 g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

private theorem w316464 (G : Finset ℕ) : (Set.ofPred (· ∉ G)).Infinite :=
  G.finite_toSet.infinite_compl

private theorem w846289 (G : Finset ℕ) (n : ℕ) : Nat.nth (· ∉ G) n ∉ G :=
  Nat.nth_mem_of_infinite (w316464 G) n

private theorem w984659 {g : ℕ} {G : Finset ℕ} (hG : w147810 g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [w081679 hG]; exact a.2)

private theorem w559376 {g : ℕ} (G : Finset ℕ) {a b : Fin g} :
    Nat.nth (· ∉ G) a = Nat.nth (· ∉ G) b ↔ a = b :=
  (Nat.nth_injective (w316464 G)).eq_iff.trans Fin.val_inj

private theorem w453325 {g : ℕ} {G : Finset ℕ} (hG : w147810 g G) {k : ℕ} (hk : k ∉ G)
    (w053627 : k < 2 * g) : ∃ a : Fin g, Nat.nth (· ∉ G) a = k :=
  ⟨⟨Nat.count (· ∉ G) k, w081679 hG ▸ Nat.count_strict_mono hk w053627⟩, Nat.nth_count hk⟩

variable {g : ℕ}

private theorem w986911 {C : w569116 R g} (hC : C.v225906) : w147810 g C.w658876 :=
  ⟨hC.card, hC.range⟩

private theorem w084280 (C : w569116 R g) (l : ℕ) : C.f l ∈ C.ring :=
  Algebra.subset_adjoin (Set.mem_range_self l)

private theorem w316966 {C : w569116 R g} (hC : C.v225906) {j : ℕ} (hj : j ∉ C.w658876) :
    (C.f j).coeff (-(j : ℤ)) = 1 := by
  simp [hC.w730648 j hj j hj]

private theorem w590731 {C : w569116 R g} (hC : C.v225906) {j N : ℕ} (hj : j ∉ C.w658876)
    (w525050 : j < N) (hN : 2 * g ≤ N) : w027258 N (C.f j) := by
  intro k hk
  have hk' : k ∉ C.w658876 := fun h => by have := (hC.range k h).2; omega
  have hjk : k ≠ j := by omega
  simp [hC.w730648 j hj k hk', hjk]

private theorem w477593 {C : w569116 R g} (hB : w589792) (hC : C.v225906) {y : R⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ k ∉ C.w658876, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  rw [((hB R g C hC).1 y).1 hy]
  have : (fun l : ℕ => y.coeff (-(l : ℤ)) • C.f l) = fun _ => 0 := by
    funext l
    by_cases hl : l ∈ C.w658876
    · rw [hC.zero l hl, smul_zero]
    · rw [h l hl, zero_smul]
  rw [this, finsum_zero]

private theorem w739673 {C : w569116 R g} (hB : w589792) (hC : C.v225906) {x : R⸨X⸩}
    (hx : x ∈ C.ring) (hxl : w027258 (2 * g) x) :
    x = ∑ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.w658876) a : ℤ)) • C.f (Nat.nth (· ∉ C.w658876) a) := by
  rw [← sub_eq_zero]
  refine w477593 hB hC (sub_mem hx (sum_mem fun a _ =>
    w541206.w806388 _ _ (w084280 C _))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases w053627 : k < 2 * g
  · obtain ⟨b, rfl⟩ := w453325 (w986911 hC) hk w053627
    rw [Finset.sum_eq_single b, w316966 hC (w846289 _ _), mul_one, sub_self]
    · intro a _ hab
      rw [hC.w730648 _ (w846289 _ _) _ (w846289 _ _), ite_eq_right, mul_zero]
      exact fun h => hab ((w559376 _).1 h).symm
    · exact fun h => absurd (Finset.mem_univ b) h
  · rw [not_lt] at w053627
    rw [hxl k w053627, Finset.sum_eq_zero, sub_zero]
    intro a _
    rw [w590731 hC (w846289 _ _) (w984659 (w986911 hC) a) le_rfl k w053627, mul_zero]

section w618230

variable {C : w569116 R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} {S : Finset ℕ}

private def w170243 (C : w569116 R g) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.w658876) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))

private theorem w933303 : C.w635591 Φ S = (w170243 C Φ S).det := rfl

private theorem w531292 (hB : w589792) (hC : C.v225906) {x : R⸨X⸩} (hx : x ∈ C.ring)
    (hxl : w027258 (2 * g) x) (b : Fin g) :
    (Φ x).coeff (-(Nat.nth (· ∉ S) b : ℤ)) =
      ∑ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.w658876) a : ℤ)) * w170243 C Φ S a b := by
  conv_lhs => rw [w739673 hB hC hx hxl]
  rw [map_sum, HahnSeries.coeff_sum]
  simp only [w541206.w825002, HahnSeries.coeff_smul, smul_eq_mul, w170243, Matrix.of_apply]

private theorem v003604 {y : R⸨X⸩} :
    y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) ↔ ∃ x ∈ C.ring, Φ x = y := by
  simp [Subalgebra.mem_map]

private theorem w430480 (hB : w589792) (hC : C.v225906) (hΦ : w575226 μ Φ)
    (hS : w147810 g S) (w557112 : IsUnit (w170243 C Φ S).det) {y : R⸨X⸩}
    (hy : y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩)) (h : ∀ k ∉ S, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  obtain ⟨x, hx, rfl⟩ := v003604.1 hy
  have w352298 : w027258 (2 * g) (Φ x) := fun k hk =>
    h k fun w302204 => by have := (hS.2 k w302204).2; omega
  have hxl := w846433 hΦ w352298
  set c : Fin g → R := fun a => x.coeff (-(Nat.nth (· ∉ C.w658876) a : ℤ)) with hc
  have hcM : Matrix.vecMul c (w170243 C Φ S) = 0 := by
    funext b
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, hc]
    rw [← w531292 hB hC hx hxl b]
    exact h _ (w846289 _ _)
  have hc0 : c = 0 := by
    have := congrArg (fun v => Matrix.vecMul v (w170243 C Φ S)⁻¹) hcM
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ w557112] using this
  have hca : ∀ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.w658876) a : ℤ)) = 0 := fun a => congrFun hc0 a
  rw [w739673 hB hC hx hxl]
  simp [hca]

private theorem v890866 (hC : C.v225906) (hΦ : w575226 μ Φ)
    (hS : w147810 g S) (w557112 : IsUnit (w170243 C Φ S).det) (z : R⸨X⸩) :
    ∃ y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩), ∀ k ∉ S, y.coeff (-(k : ℤ)) = z.coeff (-(k : ℤ)) := by
  suffices key : ∀ d : ℕ, ∀ z : R⸨X⸩, w027258 (2 * g + d) z →
      ∃ y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩), ∀ k ∉ S, y.coeff (-(k : ℤ)) = z.coeff (-(k : ℤ)) by
    obtain ⟨N, hN⟩ := w635328 z
    exact key N z (hN.mono (by omega))
  intro d
  induction d with
  | zero =>
    intro z hz
    set M := w170243 C Φ S
    set c : Fin g → R := Matrix.vecMul (fun b : Fin g => z.coeff (-(Nat.nth (· ∉ S) b : ℤ))) M⁻¹ with hc
    refine ⟨∑ a, c a • Φ (C.f (Nat.nth (· ∉ C.w658876) a)), sum_mem fun a _ =>
      w541206.w806388 _ _ (v003604.2 ⟨_, w084280 C _, rfl⟩), fun k hk => ?_⟩
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases w053627 : k < 2 * g
    · obtain ⟨b, rfl⟩ := w453325 hS hk w053627
      have := congrFun (Matrix.vecMul_vecMul (fun b : Fin g => z.coeff (-(Nat.nth (· ∉ S) b : ℤ))) M⁻¹ M) b
      rw [Matrix.nonsing_inv_mul _ w557112, Matrix.vecMul_one] at this
      rw [← this, ← hc]
      rfl
    · rw [not_lt] at w053627
      rw [hz k (by omega), Finset.sum_eq_zero]
      intro a _
      rw [w258193 hΦ (w590731 hC (w846289 _ _) (w984659 (w986911 hC) a) le_rfl) k w053627,
        mul_zero]
  | succ d ih =>
    intro z hz
    set j := 2 * g + d with w882727
    have hj : j ∉ C.w658876 := fun h => by have := (hC.range j h).2; omega
    have w316654 := w590731 hC hj (Nat.lt_succ_self j) (by omega)
    have hlead : (Φ (C.f j)).coeff (-(j : ℤ)) = ((μ ^ (-(j : ℤ)) : Rˣ) : R) := by
      rw [(hΦ (-(j : ℤ)) (C.f j) fun m hm => w316654.v821012 m (by push_cast; omega)).2,
        w316966 hC hj, mul_one]
    set u := (z.coeff (-(j : ℤ)) * ((μ ^ (j : ℤ) : Rˣ) : R)) • Φ (C.f j) with hu
    have hw : w027258 (2 * g + d) (z - u) := by
      intro k hk
      rw [HahnSeries.coeff_sub, hu, HahnSeries.coeff_smul, smul_eq_mul]
      rcases hk.eq_or_lt with h | h
      · rw [← h, hlead, mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Units.val_one, mul_one, sub_self]
      · rw [hz k (by omega), w258193 hΦ w316654 k (by omega), mul_zero, sub_zero]
    obtain ⟨y, hy, hyz⟩ := ih (z - u) hw
    refine ⟨y + u, add_mem hy (w541206.w806388 _ _
      (v003604.2 ⟨_, w084280 C _, rfl⟩)), fun k hk => ?_⟩
    rw [HahnSeries.coeff_add, hyz k hk, HahnSeries.coeff_sub, sub_add_cancel]

private theorem w443257 (hB : w589792) (hC : C.v225906) (hΦ : w575226 μ Φ)
    (hS : w147810 g S) (w557112 : IsUnit (w170243 C Φ S).det) :
    ∃ C' : w569116 R g, C'.v225906 ∧ C'.w658876 = S ∧ C.v463352 C' μ Φ := by
  set B := C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) with w332491
  have hex := v890866 hC hΦ hS w557112
  have w579418 : ∀ y ∈ B, (∀ k ∉ S, y.coeff (-(k : ℤ)) = 0) → y = 0 :=
    fun y hy h => w430480 hB hC hΦ hS w557112 hy h
  set f' : ℕ → R⸨X⸩ := fun l => if l ∈ S then 0 else Classical.choose (hex (single (-(l : ℤ)) 1))
    with hf'
  have hmem : ∀ l, f' l ∈ B := by
    intro l
    simp only [hf']
    split_ifs
    · exact zero_mem _
    · exact (Classical.choose_spec (hex (single (-(l : ℤ)) 1))).1
  have hS0 : ∀ l ∈ S, f' l = 0 := fun l hl => by simp [hf', hl]
  have hcoeff : ∀ l ∉ S, ∀ k ∉ S, (f' l).coeff (-(k : ℤ)) = if k = l then 1 else 0 := by
    intro l hl k hk
    simp only [hf', ite_eq_right hl]
    rw [(Classical.choose_spec (hex (single (-(l : ℤ)) 1))).2 k hk, HahnSeries.coeff_single]
    by_cases w794563 : k = l
    · subst w794563; simp
    · rw [ite_eq_right w794563, ite_eq_right (by omega)]
  have w788733 : ∀ y ∈ B, ∀ N, w027258 N y →
      y = ∑ k ∈ Finset.range N, y.coeff (-(k : ℤ)) • f' k := by
    intro y hy N hN
    rw [← sub_eq_zero]
    refine w579418 _ (sub_mem hy (sum_mem fun k _ => w541206.w806388 _ _ (hmem k)))
      fun k hk => ?_
    have w220495 : ∀ l : ℕ, y.coeff (-(l : ℤ)) * (f' l).coeff (-(k : ℤ)) =
        if k = l then y.coeff (-(k : ℤ)) else 0 := by
      intro l
      by_cases hl : l ∈ S
      · rw [hS0 l hl, HahnSeries.coeff_zero, mul_zero, ite_eq_right]
        rintro rfl
        exact hk hl
      · rw [hcoeff l hl k hk]
        split_ifs with h
        · rw [h, mul_one]
        · rw [mul_zero]
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul, w220495, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · exact sub_self _
    · rw [hN k (by omega), sub_zero]
  have w633072 : B = Algebra.adjoin R (Set.range f') := by
    refine le_antisymm (fun y hy => ?_) (Algebra.adjoin_le (Set.range_subset_iff.2 hmem))
    obtain ⟨N, hN⟩ := w635328 y
    rw [w788733 y hy N hN]
    exact sum_mem fun k _ => w541206.w806388 _ _ (Algebra.subset_adjoin (Set.mem_range_self k))
  have h0 : (0 : ℕ) ∉ S := fun h => by have := (hS.2 0 h).1; omega
  refine ⟨⟨S, f'⟩, ⟨hS.1, hS.2, ?_, hS0, hcoeff, fun i j => ?_⟩, rfl, hΦ, w633072⟩
  · rw [← sub_eq_zero]
    refine w579418 _ (sub_mem (hmem 0) (one_mem _)) fun k hk => ?_
    rw [HahnSeries.coeff_sub, hcoeff 0 h0 k hk, HahnSeries.coeff_one]
    by_cases w532320 : k = 0
    · subst w532320; simp
    · rw [ite_eq_right w532320, ite_eq_right (by omega), sub_zero]
  · obtain ⟨N, hN⟩ := w635328 (f' i * f' j)
    rw [w788733 _ (mul_mem (hmem i) (hmem j)) N hN]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self k))

private theorem w240931 (hB : w589792) (hC : C.v225906) (hΦ : w575226 μ Φ)
    (hS : w147810 g S) {C' : w569116 R g} (hC' : C'.v225906) (w473837 : C'.w658876 = S)
    (hiso : C.v463352 C' μ Φ) : IsUnit (w170243 C Φ S).det := by
  have hex : ∀ b : Fin g, ∃ x ∈ C.ring, Φ x = C'.f (Nat.nth (· ∉ S) b) := fun b =>
    v003604.1 (hiso.2 ▸ w084280 C' _)
  choose x hx w651784 using hex
  have hnot : ∀ b : Fin g, Nat.nth (· ∉ S) b ∉ C'.w658876 := fun b => w473837 ▸ w846289 S b
  have hxl : ∀ b, w027258 (2 * g) (x b) := fun b => w846433 hΦ
    (w651784 b ▸ w590731 hC' (hnot b) (w984659 hS b) le_rfl)
  refine Matrix.isUnit_det_of_left_inverse
    (B := Matrix.of fun b a => (x b).coeff (-(Nat.nth (· ∉ C.w658876) a : ℤ))) ?_
  ext b b'
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [← w531292 hB hC (hx b) (hxl b) b', w651784 b, hC'.w730648 _ (hnot b) _ (hnot b'),
    Matrix.one_apply]
  by_cases w917417 : b = b'
  · subst w917417
    simp
  · have w713276 : Nat.nth (· ∉ S) b' ≠ Nat.nth (· ∉ S) b := fun h => w917417 ((w559376 S).1 h).symm
    simp [w917417, w713276]

end w618230

theorem w142975 : w190637 := by
  intro _ hB R _ g C μ Φ S hC hΦ hS
  rw [w933303]
  exact ⟨w443257 hB hC hΦ hS, fun ⟨C', hC', w473837, hiso⟩ =>
    w240931 hB hC hΦ hS hC' w473837 hiso⟩

end w439130.w705092.w541206.v476208
