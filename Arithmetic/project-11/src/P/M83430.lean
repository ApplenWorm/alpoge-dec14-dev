import P.M24842

noncomputable section

namespace w403962.w487073.v801307

open NumberField Module _root_.w351061

section Substitution

variable {γ α R : Type} [CommRing R]

private lemma w540975 (c : γ → R) (k : ℤ) :
    specialize c (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = MvPolynomial.C (k : R) := by
  simp [specialize]

private lemma w790639 (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p + q) = specialize c p + specialize c q := by
  simp [specialize]

private lemma w005718 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (g : γ) :
    specialize c (p * MvPolynomial.X (.inl g)) = specialize c p * MvPolynomial.C (c g) := by
  simp [specialize]

private lemma w199405 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (l : α) :
    specialize c (p * MvPolynomial.X (.inr l)) = specialize c p * MvPolynomial.X l := by
  simp [specialize]

private lemma w208885 (l : α) :
    (MvPolynomial.X l : MvPolynomial α R).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_monomial_le (Finsupp.single l 1) (1 : R)).trans (by simp)

end Substitution

section w474616

variable {F : Type} [Field F] [NumberField F]

private lemma w690860 (k : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    w439130.v896959.w168457 (k : 𝓞 F) ≤ (⌈w439130.v023688 k⌉₊ : ℝ) * L := by
  rw [w525494.w337652]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)

private lemma w121775 {A B : 𝓞 F} {N₁ N₂ : ℕ} {L : ℝ} (h₁ : w439130.v896959.w168457 A ≤ N₁ * L)
    (h₂ : w439130.v896959.w168457 B ≤ N₂ * L) (hL : 1 ≤ L) :
    w439130.v896959.w168457 (A + B) ≤ ((N₁ + N₂ + 1 : ℕ) : ℝ) * L := by
  have h₁' : 0 ≤ (N₁ : ℝ) * L := by positivity
  have h₂' : 0 ≤ (N₂ : ℝ) * L := by positivity
  refine (w525494.w608365 A B).trans ?_
  push_cast
  linarith [max_le_add_of_nonneg h₁' h₂', max_le_max h₁ h₂]

private lemma w073378 {A B : 𝓞 F} {N : ℕ} {L : ℝ} (h₁ : w439130.v896959.w168457 A ≤ N * L)
    (h₂ : w439130.v896959.w168457 B ≤ L) :
    w439130.v896959.w168457 (A * B) ≤ ((N + 1 : ℕ) : ℝ) * L := by
  refine (w525494.w137327 A B).trans ?_
  push_cast
  linarith

end w474616

theorem w396418 : w911012 := by
  intro F _ _ I hI t ht
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have w110546 : 1 ≤ d := Nat.one_le_cast.mpr Module.finrank_pos
  have w098827 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hN1 : 1 ≤ Ideal.absNorm I :=
    Nat.one_le_iff_ne_zero.mpr fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have w128625 : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast hN1
  set D := ∑ w : InfinitePlace F, (w.mult : ℝ) * t w - Real.log (Ideal.absNorm I) with hD
  set s := D / d with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hds : d * s = D := by rw [hs]; field_simp
  have w728137 : (Ideal.absNorm I : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (t w - s) ^ w.mult := by
    have e : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - s) = Real.log (Ideal.absNorm I) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w098827, hds, hD]
      ring
    simp only [← Real.exp_nat_mul, ← Real.exp_sum, e, Real.exp_log w128625, le_refl]
  obtain ⟨u, w560246, hu0, w108786⟩ := w312348 I hI _ (fun w => Real.exp_pos _) w728137
  have w075072 : ∀ w : InfinitePlace F, 0 < w (u : F) :=
    fun w => InfinitePlace.pos_iff.mpr (by exact_mod_cast hu0)
  have w974735 : ∀ w : InfinitePlace F, Real.log (w (u : F)) ≤ w439130.v896959.w627752 F + (t w - s) :=
      fun w => by
    simpa [Real.log_mul, Real.log_exp] using Real.log_le_log (w075072 w) (w108786 w)
  have hnorm :
      Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * Real.log (w (u : F)) := by
    rw [← w561220 u hu0, ← w154764 hN1]
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).2 w560246)
    rw [Ideal.absNorm_span_singleton] at hdvd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hu0)) hdvd
    refine w089074 ?_
    rw [Int.cast_natCast, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hle
  set X : ℕ := ⌈Real.exp s⌉₊ with hX
  have hy1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
  have w035229 : Real.exp s ≤ X := Nat.le_ceil _
  have w437185 : (0 : ℝ) < X := by linarith
  have w375126 : s ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos _) w035229
  have w665745 : Real.log X ≤ s + Real.log 2 := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos s).le
    have := Real.log_le_log w437185 (show (X : ℝ) ≤ 2 * Real.exp s by linarith)
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm] at this
  have w595197 : ∀ w : InfinitePlace F,
      Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) = Real.log X + Real.log (w (u : F)) := fun w => by
    rw [show (((X : 𝓞 F) * u : 𝓞 F) : F) = (X : F) * u by push_cast; ring, map_mul,
      InfinitePlace.map_natCast, Real.log_mul w437185.ne' (w075072 w).ne']
  set e : InfinitePlace F → ℝ := fun w => Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) - t w with he
  set A := w439130.v896959.w627752 F + Real.log 2
  have hA : A ≤ 2 * w439130.v896959.w627752 F := by linarith [Real.log_two_lt_d9, w421693 (F := F)]
  have w671926 : 0 ≤ A := by linarith [Real.log_nonneg one_le_two, w421693 (F := F)]
  have w703266 : ∀ w, e w ≤ A := fun w => by
    simp only [he, w595197]
    linarith [w974735 w]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * e w := by
    simp only [he, w595197, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, w098827]
    nlinarith [mul_le_mul_of_nonneg_left w375126 (by linarith : (0 : ℝ) ≤ d)]
  have w800715 : ∀ w, -(d * A) ≤ e w := by
    intro w
    have h1 := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => (v.mult : ℝ) * e v)
      (Finset.mem_univ w)
    have h2 : ∑ v ∈ Finset.univ.erase w, (v.mult : ℝ) * e v ≤ ∑ v : InfinitePlace F, v.mult * A :=
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (w703266 v) (Nat.cast_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun v _ _ => mul_nonneg (Nat.cast_nonneg _) w671926)
    rw [← Finset.sum_mul, w098827] at h2
    have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    rcases le_or_gt 0 (e w) with w865760 | w865760
    · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) w671926]
    · nlinarith
  refine ⟨(X : 𝓞 F) * u, Ideal.mul_mem_left I _ w560246, mul_ne_zero ?_ hu0, fun w => ?_⟩
  · exact_mod_cast w437185.ne'
  rw [abs_le]
  constructor <;> nlinarith [w800715 w, w703266 w]

theorem w936051 (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) :
    ∃ N : ℕ, (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L →
        (∀ g, w439130.v896959.w168457 (c g) ≤ L) →
        (∀ a, w439130.v896959.w168457 ((specialize c f).coeff a) ≤ N * L) ∧
          ∀ x : α → 𝓞 F, (∀ l, w439130.v896959.w168457 (x l) ≤ L) →
            w439130.v896959.w168457 (w002467 c x f) ≤ N * L := by
  classical
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨⌈w439130.v023688 k⌉₊, fun R _ c => ?_, fun F _ _ c L hL _ => ⟨fun a => ?_, ?_⟩⟩
    · rw [w540975, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · rw [w540975, MvPolynomial.coeff_C]
      split_ifs
      · exact w690860 k hL
      · rw [w214858]
        positivity
    · simpa [w002467] using fun _ _ => w690860 (F := F) k hL
  | add p q hp hq =>
    obtain ⟨N₁, hd₁, hs₁⟩ := hp
    obtain ⟨N₂, hd₂, hs₂⟩ := hq
    refine ⟨N₁ + N₂ + 1, fun R _ c => ?_, fun F _ _ c L hL hc => ⟨fun a => ?_, fun x hx => ?_⟩⟩
    · rw [w790639]
      have := hd₁ R c
      have := hd₂ R c
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · rw [w790639, AddMonoidAlgebra.coeff_add]
      exact w121775 ((hs₁ F c L hL hc).1 a) ((hs₂ F c L hL hc).1 a) hL
    · rw [map_add]
      exact w121775 ((hs₁ F c L hL hc).2 x hx) ((hs₂ F c L hL hc).2 x hx) hL
  | mul_X p i hp =>
    obtain ⟨N, hd, hs⟩ := hp
    refine ⟨N + 1, fun R _ c => ?_, fun F _ _ c L hL hc => ⟨fun a => ?_, fun x hx => ?_⟩⟩
    · rcases i with g | l
      · rw [w005718]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C]
        exact Nat.le_succ_of_le (hd R c)
      · rw [w199405]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add (hd R c) (w208885 l))
    · rcases i with g | l
      · rw [w005718, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
        exact w073378 ((hs F c L hL hc).1 a) (hc g)
      · rw [w199405, MvPolynomial.coeff_mul_X']
        split_ifs
        · refine ((hs F c L hL hc).1 _).trans ?_
          push_cast
          linarith
        · rw [w214858]
          positivity
    · rw [map_mul]
      rcases i with g | l
      · simpa [w002467] using w073378 ((hs F c L hL hc).2 x hx) (hc g)
      · simpa [w002467] using w073378 ((hs F c L hL hc).2 x hx) (hx l)

theorem w579926 : w960397 := by
  intro F ι _ _ _ x
  classical
  choose n hn hy w463900 hw using fun i => w074125 (x i)
  choose y₀ hy₀ using hy
  set H := ∑ i, ht (x i)
  have w774704 : ∀ i, 0 ≤ ht (x i) :=
    fun i => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hH : ∀ i, ht (x i) ≤ H :=
    fun i => Finset.single_le_sum (fun j _ => w774704 j) (Finset.mem_univ i)
  have w128625 : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  have w587115 : Real.log ((∏ i, n i : ℕ) : ℝ) ≤ finrank ℚ F * H := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => w463900 i
  have hyx : ∀ i, ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
      ((∏ j, n j : ℕ) : F) * x i := fun i => by
    have e : ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
        ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : F) * (y₀ i : F) := by
      change algebraMap (𝓞 F) F _ = _
      rw [map_mul, map_natCast]
    rw [e, hy₀ i, ← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨∏ i, n i, fun i => ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i, w128625, w587115,
    fun i => ⟨hyx i, ?_⟩⟩
  have w702439 : 0 ≤ 2 * finrank ℚ F * H := by
    have : 0 ≤ H := Finset.sum_nonneg fun j _ => w774704 j
    positivity
  rw [w763320 _ w702439]
  intro w
  rw [hyx i, map_mul, InfinitePlace.map_natCast]
  have w425738 : ((∏ j, n j : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * H) :=
    (Real.log_le_iff_le_exp (by exact_mod_cast w128625)).1 w587115
  have hwx : w (x i) ≤ Real.exp (finrank ℚ F * H) := by
    have h := (hw i w).trans (mul_le_mul_of_nonneg_left (hH i) (Nat.cast_nonneg _))
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  calc ((∏ j, n j : ℕ) : ℝ) * w (x i)
      ≤ Real.exp (finrank ℚ F * H) * Real.exp (finrank ℚ F * H) :=
        mul_le_mul w425738 hwx (apply_nonneg w _) (Real.exp_pos _).le
    _ = Real.exp (2 * finrank ℚ F * H) := by rw [← Real.exp_add]; ring_nf

end w403962.w487073.v801307
