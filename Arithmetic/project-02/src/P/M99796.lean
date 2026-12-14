import P.M15797

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379

open v476208
open HahnSeries (single)

section Exponential

private theorem w767945 (y : ℕ) : (y + 2) ^ 2 ≤ ex y :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem w266940 (y : ℕ) : 8 * y ≤ ex y := by
  have := w767945 y
  zify at this ⊢
  nlinarith [sq_nonneg ((y : ℤ) - 2)]

private theorem w485003 : Monotone ex := fun x y h =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem w336789 (s : ℕ) {m n : ℕ} (h : m ≤ n) : ex^[m] s ≤ ex^[n] s := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    have := w266940 (ex^[n] s)
    omega

end Exponential

variable {R : Type} [CommRing R] {g : ℕ}

section w071360

private def w027258 (N : ℕ) (y : R⸨X⸩) : Prop := ∀ k : ℕ, N ≤ k → y.coeff (-(k : ℤ)) = 0

private theorem w027258.v821012 {N : ℕ} {y : R⸨X⸩} (h : w027258 N y) (m : ℤ)
    (hm : m + N < 1) : y.coeff m = 0 := by
  have := h (-m).toNat (by omega)
  rwa [show (-(((-m).toNat : ℕ) : ℤ)) = m by omega] at this

private theorem w258193 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : w575226 μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : w027258 N y) : w027258 N (Φ y) := fun k hk =>
  (hΦ (1 - N) y fun m hm => hy.v821012 m (by omega)).1 _ (by omega)

private theorem w081679 {G : Finset ℕ} (hG : w147810 g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

private theorem w846289 (G : Finset ℕ) (n : ℕ) : Nat.nth (· ∉ G) n ∉ G :=
  Nat.nth_mem_of_infinite G.finite_toSet.infinite_compl n

private theorem w984659 {G : Finset ℕ} (hG : w147810 g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [w081679 hG]; exact a.2)

private theorem w559376 (G : Finset ℕ) {a b : Fin g} :
    Nat.nth (· ∉ G) a = Nat.nth (· ∉ G) b ↔ a = b :=
  (Nat.nth_injective G.finite_toSet.infinite_compl).eq_iff.trans Fin.val_inj

private theorem w453325 {G : Finset ℕ} (hG : w147810 g G) {k : ℕ} (hk : k ∉ G)
    (w053627 : k < 2 * g) : ∃ a : Fin g, Nat.nth (· ∉ G) a = k :=
  ⟨⟨Nat.count (· ∉ G) k, w081679 hG ▸ Nat.count_strict_mono hk w053627⟩, Nat.nth_count hk⟩

private theorem w986911 {C : w569116 R g} (hC : C.v225906) : w147810 g C.w658876 :=
  ⟨hC.card, hC.range⟩

private theorem w084280 (C : w569116 R g) (l : ℕ) : C.f l ∈ C.ring :=
  Algebra.subset_adjoin (Set.mem_range_self l)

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

private theorem w367028 {C : w569116 R g} (hC : C.v225906) (l : ℕ) {k : ℕ} (hk : k ∉ C.w658876) :
    (C.f l).coeff (-(k : ℤ)) = if k = l then 1 else 0 := by
  by_cases hl : l ∈ C.w658876
  · rw [hC.zero l hl, HahnSeries.coeff_zero]
    split_ifs with h
    · subst h
      exact absurd hl hk
    · rfl
  · exact hC.w730648 l hl k hk

end w071360

section w930170

private theorem w934934 {x y : R⸨X⸩} {a b : ℤ} (hx : ∀ n < a, x.coeff n = 0)
    (hy : ∀ n < b, y.coeff n = 0) : ∀ n < a + b, (x * y).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun w842588 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : w842588.1 < a
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by omega), mul_zero]

private theorem w916418 {y : R⸨X⸩} {a : ℤ} (hy : ∀ n < a, y.coeff n = 0) :
    ∀ n < a - 1, (LaurentSeries.derivative R y).coeff n = 0 := by
  intro n hn
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hy _ (by push_cast; omega), smul_zero]

end w930170

section Identities

variable {C C' : w569116 R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}

private def w170243 (C : w569116 R g) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.w658876) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))

private theorem w070278 {μ : Rˣ} (hiso : C.v463352 C' μ Φ) (l : ℕ) : Φ (C.f l) ∈ C'.ring := by
  rw [← hiso.2]
  exact Subalgebra.mem_map.2 ⟨_, w084280 C l, rfl⟩

private theorem w842593 (hB : w589792) (hC : C.v225906) (hC' : C'.v225906) (hiso : C.v463352 C' 1 Φ)
    {t : R} (ht : C.w635591 Φ C'.w658876 * t = 1) (b : Fin g) :
    C'.f (Nat.nth (· ∉ C'.w658876) b) = ∑ a : Fin g,
      (t * (w170243 C Φ C'.w658876).adjugate b a) • Φ (C.f (Nat.nth (· ∉ C.w658876) a)) := by
  rw [← sub_eq_zero]
  refine w477593 hB hC' (sub_mem (w084280 C' _) (sum_mem fun a _ =>
    w541206.w806388 _ _ (w070278 hiso _))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases w053627 : k < 2 * g
  · obtain ⟨b', rfl⟩ := w453325 (w986911 hC') hk w053627
    have hM : ∑ a : Fin g, t * (w170243 C Φ C'.w658876).adjugate b a *
        (Φ (C.f (Nat.nth (· ∉ C.w658876) a))).coeff (-(Nat.nth (· ∉ C'.w658876) b' : ℤ)) =
        t * ((w170243 C Φ C'.w658876).adjugate * w170243 C Φ C'.w658876) b b' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp only [w170243, Matrix.of_apply, mul_assoc]
    rw [hM, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← mul_assoc,
      mul_comm t, show (w170243 C Φ C'.w658876).det = C.w635591 Φ C'.w658876 from rfl, ht, one_mul,
      w367028 hC' _ (w846289 _ _), sub_eq_zero]
    exact if_congr ((w559376 _).trans eq_comm) rfl rfl
  · rw [not_lt] at w053627
    rw [w590731 hC' (w846289 _ _) (w984659 (w986911 hC') b) le_rfl k w053627,
      Finset.sum_eq_zero, sub_zero]
    intro a _
    rw [w258193 hiso.1 (w590731 hC (w846289 _ _)
      (w984659 (w986911 hC) a) le_rfl) k w053627, mul_zero]

private theorem w377574 (hB : w589792) (hC : C.v225906) (hC' : C'.v225906) (hiso : C.v463352 C' 1 Φ)
    {j : ℕ} (hj : 2 * g ≤ j) :
    C'.f j = Φ (C.f j) - ∑ l ∈ Finset.range j, (Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l := by
  have w346052 : j ∉ C.w658876 := fun h => by have := (hC.range j h).2; omega
  have w780934 : j ∉ C'.w658876 := fun h => by have := (hC'.range j h).2; omega
  have w316654 := w590731 hC w346052 (Nat.lt_succ_self j) (by omega)
  have hlead : (Φ (C.f j)).coeff (-(j : ℤ)) = 1 := by
    rw [(hiso.1 (-(j : ℤ)) (C.f j) fun m hm => w316654.v821012 m (by push_cast; omega)).2,
      w367028 hC j w346052]
    simp
  rw [← sub_eq_zero]
  refine w477593 hB hC' (sub_mem (w084280 C' _) (sub_mem (w070278 hiso _)
    (sum_mem fun l _ => w541206.w806388 _ _ (w084280 C' _)))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, w367028 hC' _ hk, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  rcases lt_trichotomy k j with h | rfl | h
  · simp [h, h.ne]
  · simp [hlead]
  · simp [h.ne', show ¬k < j by omega, w258193 hiso.1 w316654 k h]

end Identities

section Bounds

variable {ν : RingSeminorm R} {C C' : w569116 R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} {s : ℕ} {t : R}

private theorem w810422 (ν : RingSeminorm R) (s : ℕ) : w488775 ν s 0 :=
  ⟨fun _ _ => HahnSeries.coeff_zero, fun w => by rw [HahnSeries.coeff_zero, map_zero]; positivity⟩

private theorem w039982 {n m : ℕ} (h : n ≤ m) : n ≤ 2 ^ m :=
  h.trans (Nat.lt_two_pow_self).le

private theorem w059864 (hB : w589792) (hL : w899759) (w563615 : ν 1 ≤ 1) (hs : 4 * g + 2 ≤ s)
    (hC : C.v225906) (hC' : C'.v225906) (hiso : C.v463352 C' 1 Φ) (ht : C.w635591 Φ C'.w658876 * t = 1)
    (w068953 : ν t ≤ 2 ^ s) (hΦ : ∀ j ≤ 4 * g + 1, w488775 ν s (Φ (C.f j))) (b : Fin g) :
    w488775 ν (ex^[3] s) (C'.f (Nat.nth (· ∉ C'.w658876) b)) := by
  obtain ⟨-, hy, hsum, -, w557112⟩ := hL R ν w563615
  set σ := 2 * ex (ex s) with hσ
  have hs1 : s ≤ ex s := by have := w266940 s; omega
  have w344415 : ex s ≤ ex (ex s) := by have := w266940 (ex s); omega
  have w009612 : ∀ a : Fin g, w488775 ν s (Φ (C.f (Nat.nth (· ∉ C.w658876) a))) := fun a =>
    hΦ _ (by have := w984659 (w986911 hC) a; omega)
  have hM : ∀ a b', ν (w170243 C Φ C'.w658876 a b') ≤ 2 ^ ex s := fun a b' =>
    (hy s _ (w009612 a)).2.2.2.2.2 _ (by omega)
  have hadj := (w557112 (Fin g) (w170243 C Φ C'.w658876) (ex s) (by simp; omega) hM).2
  have w639332 : ∀ a, ν (t * (w170243 C Φ C'.w658876).adjugate b a) ≤ 2 ^ σ := fun a => by
    calc ν (t * _) ≤ ν t * ν _ := map_mul_le_mul ν _ _
      _ ≤ 2 ^ s * 2 ^ ex (ex s) := mul_le_mul w068953 (hadj b a) (apply_nonneg ν _) (by positivity)
      _ = 2 ^ (s + ex (ex s)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ σ := pow_le_pow_right₀ one_le_two (by omega)
  rw [w842593 hB hC hC' hiso ht b]
  have h4 := hsum (Fin g) Finset.univ _ (2 * σ)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact w039982 (by omega)) fun a _ =>
    (hy σ _ ((hy s _ (w009612 a)).1 σ (by omega))).2.2.2.1 _ (w639332 a)
  refine (hy _ _ h4).1 _ ?_
  show 2 * (2 * σ) ≤ ex (ex (ex s))
  have := w266940 (ex (ex s))
  omega

private theorem w931259 (hB : w589792) (hL : w899759) (w563615 : ν 1 ≤ 1) (hs : 4 * g + 2 ≤ s)
    (hC : C.v225906) (hC' : C'.v225906) (hiso : C.v463352 C' 1 Φ) (ht : C.w635591 Φ C'.w658876 * t = 1)
    (w068953 : ν t ≤ 2 ^ s) (hΦ : ∀ j ≤ 4 * g + 1, w488775 ν s (Φ (C.f j))) :
    ∀ j ≤ 4 * g + 1, w488775 ν (ex^[j + 3] s) (C'.f j) := by
  obtain ⟨-, hy, hsum, -, -⟩ := hL R ν w563615
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  by_cases w839087 : j ∈ C'.w658876
  · rw [hC'.zero j w839087]
    exact w810422 ν _
  by_cases hj2 : j < 2 * g
  · obtain ⟨b, rfl⟩ := w453325 (w986911 hC') w839087 hj2
    exact (hy _ _ (w059864 hB hL w563615 hs hC hC' hiso ht w068953 hΦ b)).1 _
      (w336789 s (by omega))
  rw [not_lt] at hj2
  set σ := ex^[j + 2] s with hσ
  have w564338 : s ≤ σ := w336789 s (m := 0) (by omega)
  have w569061 : ex s ≤ σ := w336789 s (m := 1) (by omega)
  have w800715 : ∀ l ∈ Finset.range j, w488775 ν (2 * σ) ((Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l) := by
    intro l hl
    rw [Finset.mem_range] at hl
    exact (hy σ _ ((hy _ _ (ih l hl (by omega))).1 σ (w336789 s (by omega)))).2.2.2.1 _
      (((hy s _ (hΦ j hj)).2.2.2.2.2 _ (by omega)).trans (pow_le_pow_right₀ one_le_two w569061))
  have w807491 := hsum ℕ (Finset.range j) _ (2 * σ)
    (by rw [Finset.card_range]; exact w039982 (by omega)) w800715
  have w623877 : w488775 ν (2 * (2 * σ)) (Φ (C.f j)) := (hy s _ (hΦ j hj)).1 _ (by omega)
  have htwo := hsum (Fin 2) Finset.univ ![Φ (C.f j), -∑ l ∈ Finset.range j,
    (Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l] (2 * (2 * σ))
    (by rw [Finset.card_univ, Fintype.card_fin]; exact w039982 (by omega)) fun i _ => by
      fin_cases i
      · simpa using w623877
      · simpa using (hy _ _ w807491).2.1
  rw [Fin.sum_univ_two] at htwo
  rw [w377574 hB hC hC' hiso hj2, sub_eq_add_neg]
  refine (hy _ _ (by simpa using htwo)).1 _ ?_
  rw [show j + 3 = (j + 2) + 1 from rfl, Function.iterate_succ_apply', ← hσ]
  have := w266940 σ
  omega

private theorem w693682 (hL : w899759) (w563615 : ν 1 ≤ 1) (hC' : C'.v225906) {L : ℕ} (w859586 : 4 * g + 2 ≤ L)
    (hf : ∀ j ≤ 4 * g + 1, w488775 ν L (C'.f j)) : ν C'.v511422 ≤ 2 ^ ex (3 * ex (4 * L + 3)) := by
  obtain ⟨w240005, hy, -, -, w557112⟩ := hL R ν w563615
  set E := ex (4 * L + 3) with hE
  have w257914 : L ≤ ex L := by have := w266940 L; omega
  have hLE : ex L ≤ E := w485003 (by omega)
  unfold w569116.v511422
  refine (w557112 _ _ (3 * E) ((Fintype.card_subtype_le _).trans (by simp; omega)) ?_).1
  intro h h'
  rw [Matrix.of_apply]
  have hg : 2 * g ≠ 0 := fun h0 => by have := h.1.2; omega
  have htop : C'.top < 2 * g :=
    (Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)).2 fun i hi => (hC'.range i hi).2
  have w220255 : C'.top + 2 * g - (h.1 : ℕ) < 4 * g := by omega
  set m := C'.top + 2 * g - (h.1 : ℕ) with hm
  set y := single (2 * g + 1 : ℤ) (1 : R) * C'.f (h'.1 : ℕ) * LaurentSeries.derivative R (C'.f m) with w198322
  have w310462 : w488775 ν (4 * L + 3) y := by
    have h1 := w240005 L (2 * g + 1) 1 (by omega) (w563615.trans (one_le_pow₀ one_le_two))
    have h2 := (hy _ _ h1).2.2.2.2.1 _ (hf (h'.1 : ℕ) (by omega))
    have h3 := (hy _ _ h2).2.2.2.2.1 _ ((hy _ _ (hf m (by omega))).2.2.1)
    exact (hy _ _ h3).1 _ (by omega)
  have w307406 : ∀ l : ℕ, 4 * g ≤ l → y.coeff (-(l : ℤ)) = 0 := by
    intro l hl
    have hA : ∀ n < (2 * g + 1 : ℤ), (single (2 * g + 1 : ℤ) (1 : R)).coeff n = 0 := fun n hn => by
      rw [HahnSeries.coeff_single_of_ne (by omega)]
    have hB : ∀ n < (1 - 2 * g : ℤ), (C'.f (h'.1 : ℕ)).coeff n = 0 := fun n hn =>
      (w590731 hC' h'.2 h'.1.2 le_rfl).v821012 n (by omega)
    have hD : ∀ n < (1 - 4 * g : ℤ), (C'.f m).coeff n = 0 := by
      by_cases w351207 : m ∈ C'.w658876
      · intro n _
        rw [hC'.zero m w351207, HahnSeries.coeff_zero]
      · exact fun n hn => (w590731 hC' w351207 w220255 (by omega)).v821012 n (by push_cast; omega)
    exact w934934 (w934934 hA hB) (w916418 hD) _ (by omega)
  have w286148 : C'.v137121 C'.top y = y.coeff (-(C'.top : ℤ)) -
      ∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ)) := by
    unfold w569116.v137121
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (4 * g)) ?_]
    intro l hl
    rw [Function.mem_support] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hl'
    exact hl (by rw [w307406 l (by omega), zero_mul])
  rw [w286148]
  have w924030 : ∀ n ≤ ((4 * L + 3 : ℕ) : ℤ), ν (y.coeff n) ≤ 2 ^ E := (hy _ _ w310462).2.2.2.2.2
  have hcf : ∀ l ∈ Finset.range (4 * g), ν ((C'.f l).coeff (-(C'.top : ℤ))) ≤ 2 ^ E := fun l hl =>
    ((hy _ _ (hf l (by rw [Finset.mem_range] at hl; omega))).2.2.2.2.2 _ (by omega)).trans
      (pow_le_pow_right₀ one_le_two hLE)
  have hB1 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  have w090448 : ((4 * g + 1 : ℕ) : ℝ) ≤ 2 ^ E := by exact_mod_cast w039982 (by omega)
  push_cast at w090448
  calc ν (y.coeff (-(C'.top : ℤ)) - ∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ)))
      ≤ ν (y.coeff (-(C'.top : ℤ))) + ν (∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ))) :=
        map_sub_le_add ν _ _
    _ ≤ 2 ^ E + ∑ l ∈ Finset.range (4 * g), 2 ^ E * 2 ^ E :=
        add_le_add (w924030 _ (by omega)) ((Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans (Finset.sum_le_sum fun l hl =>
          (map_mul_le_mul ν _ _).trans (mul_le_mul (w924030 _ (by omega)) (hcf l hl) (apply_nonneg ν _) (by positivity))))
    _ = 2 ^ E + (4 * g : ℕ) * (2 ^ E * 2 ^ E) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 ^ (3 * E) := by
        rw [pow_mul', show (2 : ℝ) ^ E * 2 ^ E = (2 ^ E) ^ 2 by ring]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right w090448 (sq_nonneg ((2 : ℝ) ^ E)), hB1]

end Bounds

theorem w272345 : w276523 := by
  intro hS hL R _ ν g s t C C' Φ w563615 hs hC hC' hiso ht w068953 hΦ
  have hf := w931259 hS.w814691 hL w563615 hs hC hC' hiso ht w068953 hΦ
  have hmono := (hL R ν w563615).2.1
  have w524057 : ∀ j ≤ 4 * g + 1, w488775 ν (ex^[4 * g + 4] s) (C'.f j) := fun j hj =>
    (hmono _ _ (hf j hj)).1 _ (w336789 s (by omega))
  refine ⟨fun j hj => (hmono _ _ (w524057 j hj)).1 _ (w336789 s (by omega)), ?_⟩
  refine (w693682 hL w563615 hC' ((w336789 s (m := 0) (by omega)).trans' hs) w524057).trans
    (pow_le_pow_right₀ one_le_two ?_)
  set L := ex^[4 * g + 4] s with w842274
  have h1 : 4 * L + 3 ≤ ex L := by
    have := w767945 L
    nlinarith
  have h3 : 3 * ex (ex L) ≤ ex (ex (ex L)) := by
    have := w266940 (ex (ex L))
    omega
  have h4 : ex (3 * ex (4 * L + 3)) ≤ ex (ex (ex (ex L))) :=
    w485003 ((Nat.mul_le_mul_left 3 (w485003 h1)).trans h3)
  calc ex (3 * ex (4 * L + 3)) ≤ ex (ex (ex (ex L))) := h4
    _ = ex^[4 + (4 * g + 4)] s := by rw [Function.iterate_add_apply, w842274]; rfl
    _ ≤ ex^[9 * (g + 2)] s := w336789 s (by omega)

end w439130.w705092.w541206.v228379
