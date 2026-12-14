module
public import P.M27428

@[expose] public section

noncomputable section
namespace w439130.V.v801307
open NumberField Module w351061
open w439130.v896959 (w168457 w627752)

section Laws
variable {F : Type} [Field F] [NumberField F]

private lemma w137327 (w727006 : w291650) (x y : 𝓞 F) : w168457 (x * y) ≤ w168457 x + w168457 y := ((w727006 F).2 x y).1

private lemma w608365 (w727006 : w291650) (x y : 𝓞 F) : w168457 (x + y) ≤ max (w168457 x) (w168457 y) + 1 :=
  ((w727006 F).2 x y).2.1

private lemma w500956 (w727006 : w291650) (x : 𝓞 F) (hx : x ≠ 0) :
    v023688 (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((w727006 F).2 x x).2.2.2.2.2.2.2.1 hx

private lemma w763320 (w727006 : w291650) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    w168457 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((w727006 F).2 x x).2.2.2.2.2.2.2.2.1 L hL

private lemma w337652 (w727006 : w291650) (n : ℤ) : w168457 (n : 𝓞 F) = v023688 n := ((w727006 F).2 0 0).2.2.2.2.2.2.2.2.2 n

private lemma w214858 (w727006 : w291650) : w168457 (0 : 𝓞 F) = 0 := by
  have h := w337652 w727006 (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  norm_num [v023688]

private lemma w690860 (w727006 : w291650) (k : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    w168457 (k : 𝓞 F) ≤ (⌈v023688 k⌉₊ : ℝ) * L := by
  rw [w337652 w727006]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)

private lemma w121775 (w727006 : w291650) {A B : 𝓞 F} {N₁ N₂ : ℕ} {L : ℝ} (h₁ : w168457 A ≤ N₁ * L)
    (h₂ : w168457 B ≤ N₂ * L) (hL : 1 ≤ L) : w168457 (A + B) ≤ ((N₁ + N₂ + 1 : ℕ) : ℝ) * L := by
  refine (w608365 w727006 A B).trans ?_
  have w610809 : 0 ≤ (N₁ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w312446 : 0 ≤ (N₂ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hm : max (w168457 A) (w168457 B) ≤ (N₁ : ℝ) * L + N₂ * L := max_le (by linarith) (by linarith)
  push_cast
  linarith

private lemma w073378 (w727006 : w291650) {A B : 𝓞 F} {N : ℕ} {L : ℝ} (h₁ : w168457 A ≤ N * L) (h₂ : w168457 B ≤ L) :
    w168457 (A * B) ≤ ((N + 1 : ℕ) : ℝ) * L := by
  refine (w137327 w727006 A B).trans ?_
  push_cast
  linarith

end Laws

section Substitution
variable {γ α R : Type} [CommRing R]

private lemma w540975 (c : γ → R) (k : ℤ) :
    specialize c (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = MvPolynomial.C (k : R) := by
  unfold w439130.V.v801307.specialize
  simp

private lemma w790639 (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p + q) = specialize c p + specialize c q := by
  unfold w439130.V.v801307.specialize
  simp

private lemma w005718 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (g : γ) :
    specialize c (p * MvPolynomial.X (.inl g)) = specialize c p * MvPolynomial.C (c g) := by
  unfold w439130.V.v801307.specialize
  simp

private lemma w199405 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (l : α) :
    specialize c (p * MvPolynomial.X (.inr l)) = specialize c p * MvPolynomial.X l := by
  unfold w439130.V.v801307.specialize
  simp

private lemma w208885 (l : α) : (MvPolynomial.X l : MvPolynomial α R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_monomial_le (Finsupp.single l 1) (1 : R)).trans ?_
  simp

private lemma w435152 (c : γ → R) (x : α → R) (k : ℤ) :
    w021680 c x (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = k := by
  simp [w439130.V.w021680]

private lemma w351897 (c : γ → R) (x : α → R) (g : γ) :
    w021680 c x (MvPolynomial.X (.inl g) : MvPolynomial (γ ⊕ α) ℤ) = c g := by
  simp [w439130.V.w021680]

private lemma w979899 (c : γ → R) (x : α → R) (l : α) :
    w021680 c x (MvPolynomial.X (.inr l) : MvPolynomial (γ ⊕ α) ℤ) = x l := by
  simp [w439130.V.w021680]

end Substitution

theorem w875375 (w727006 : w291650) : w798085 := by
  intro γ α f
  classical
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨⌈v023688 k⌉₊, ?_, ?_⟩
    · intro R _ c
      rw [w540975, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · intro F _ _ c L hL _
      refine ⟨fun a => ?_, fun x _ => ?_⟩
      · rw [w540975, MvPolynomial.coeff_C]
        split_ifs
        · exact w690860 w727006 k hL
        · rw [w214858 w727006]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      · rw [w435152]
        exact w690860 w727006 k hL
  | add p q hp hq =>
    obtain ⟨N₁, hd₁, hs₁⟩ := hp
    obtain ⟨N₂, hd₂, hs₂⟩ := hq
    refine ⟨N₁ + N₂ + 1, ?_, ?_⟩
    · intro R _ c
      rw [w790639]
      have h₁ := hd₁ R c
      have h₂ := hd₂ R c
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · intro F _ _ c L hL hc
      refine ⟨fun a => ?_, fun x hx => ?_⟩
      · rw [w790639, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact w121775 w727006 ((hs₁ F c L hL hc).1 a) ((hs₂ F c L hL hc).1 a) hL
      · rw [map_add]
        exact w121775 w727006 ((hs₁ F c L hL hc).2 x hx) ((hs₂ F c L hL hc).2 x hx) hL
  | mul_X p i hp =>
    obtain ⟨N, hd, hs⟩ := hp
    rcases i with g | l
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [w005718]
        have h := hd R c
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C]
        omega
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [w005718, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
          exact w073378 w727006 ((hs F c L hL hc).1 a) (hc g)
        · rw [map_mul, w351897]
          exact w073378 w727006 ((hs F c L hL hc).2 x hx) (hc g)
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [w199405]
        exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hd R c) (w208885 l))
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [w199405, MvPolynomial.coeff_mul_X']
          split_ifs
          · refine ((hs F c L hL hc).1 _).trans ?_
            push_cast
            linarith
          · rw [w214858 w727006]
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
        · rw [map_mul, w979899]
          exact w073378 w727006 ((hs F c L hL hc).2 x hx) (hx l)

theorem w392772 (w727006 : w291650) (w226454 : w802908) : w041269 := by
  intro F _ _ I hI t ht
  classical
  have w579870 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have w970660 : 1 ≤ w627752 F := (w727006 F).1
  have w098827 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have w595136 : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have w128625 : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast Nat.pos_of_ne_zero w595136
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ w : InfinitePlace F, (w.mult : ℝ) * t w - Real.log (Ideal.absNorm I) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have w811978 : (finrank ℚ F : ℝ) * (D / finrank ℚ F) = D := by field_simp
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈Real.exp (D / finrank ℚ F)⌉₊ := ⟨_, rfl⟩
  have hy1 : 1 ≤ Real.exp (D / finrank ℚ F) := Real.one_le_exp (div_nonneg hD0 w579870.le)
  have w035229 : Real.exp (D / finrank ℚ F) ≤ X := hX ▸ Nat.le_ceil _
  have w437185 : (0 : ℝ) < X := by linarith
  have w948457 : (X : ℝ) ≤ 2 * Real.exp (D / finrank ℚ F) := by
    have := hX ▸ Nat.ceil_lt_add_one (Real.exp_pos (D / finrank ℚ F)).le
    linarith
  have w375126 : D / finrank ℚ F ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) w035229
    rwa [Real.log_exp] at this
  have w665745 : Real.log X ≤ D / finrank ℚ F + Real.log 2 := by
    have := Real.log_le_log w437185 w948457
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm] at this
  have w728137 : ∏ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult = (Ideal.absNorm I : ℝ) := by
    have e1 : ∀ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult =
        Real.exp (w.mult * (t w - D / finrank ℚ F)) := fun w => (Real.exp_nat_mul _ _).symm
    have e2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) = Real.log (Ideal.absNorm I) := by
      have w694113 : ∀ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) =
          (w.mult : ℝ) * t w - (w.mult : ℝ) * (D / finrank ℚ F) := fun w => mul_sub _ _ _
      rw [Finset.sum_congr rfl (fun w _ => w694113 w), Finset.sum_sub_distrib, ← Finset.sum_mul, w098827, w811978, hD]
      ring
    rw [Finset.prod_congr rfl (fun w _ => e1 w), ← Real.exp_sum, e2, Real.exp_log w128625]
  obtain ⟨u, w560246, hu0, w108786⟩ :=
    w226454 F I hI (fun w => Real.exp (t w - D / finrank ℚ F)) (fun w => Real.exp_pos _) w728137.ge
  have w494513 : (u : F) ≠ 0 := by exact_mod_cast hu0
  have w075072 : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => InfinitePlace.pos_iff.mpr w494513
  have w974735 : ∀ w : InfinitePlace F, Real.log (w (u : F)) ≤ w627752 F + (t w - D / finrank ℚ F) := by
    intro w
    have := Real.log_le_log (w075072 w) (w108786 w)
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at this
  have hnorm : Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (u : F)) := by
    rw [← w500956 w727006 u hu0]
    have hdvd : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span {u}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).2 w560246)
    rw [Ideal.absNorm_span_singleton] at hdvd
    have w713276 : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hu0)
    have hle : (Ideal.absNorm I : ℝ) ≤ |((Algebra.norm ℤ u : ℤ) : ℝ)| := by
      have h := Nat.le_of_dvd (Nat.pos_of_ne_zero w713276) hdvd
      have h' : ((Ideal.absNorm I : ℕ) : ℝ) ≤ (((Algebra.norm ℤ u).natAbs : ℕ) : ℝ) := by exact_mod_cast h
      rwa [Nat.cast_natAbs, Int.cast_abs] at h'
    unfold v023688
    exact Real.log_le_log w128625 (hle.trans (le_max_right _ _))
  have w822548 : X ≠ 0 := by exact_mod_cast w437185.ne'
  have w966046 : (X : 𝓞 F) ≠ 0 := by
    intro h
    have h' := congrArg (fun z : 𝓞 F => (z : F)) h
    simp only [map_natCast, map_zero] at h'
    exact w822548 (by exact_mod_cast h')
  have hw : ∀ w : InfinitePlace F, w (((X : 𝓞 F) * u : 𝓞 F) : F) = X * w (u : F) := by
    intro w
    have e : (((X : 𝓞 F) * u : 𝓞 F) : F) = (X : F) * (u : F) := by push_cast; ring
    rw [e, map_mul, InfinitePlace.map_natCast]
  have w595197 : ∀ w : InfinitePlace F,
      Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) = Real.log X + Real.log (w (u : F)) := by
    intro w
    rw [hw w, Real.log_mul w437185.ne' (w075072 w).ne']
  obtain ⟨e, he⟩ : ∃ e : InfinitePlace F → ℝ,
      ∀ w, e w = Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) - t w := ⟨_, fun _ => rfl⟩
  have w671926 : 0 ≤ w627752 F + Real.log 2 := by linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]
  have w703266 : ∀ w, e w ≤ w627752 F + Real.log 2 := by
    intro w
    rw [he, w595197]
    linarith [w974735 w]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * e w := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * e w =
        (w.mult : ℝ) * Real.log X + ((w.mult : ℝ) * Real.log (w (u : F)) - (w.mult : ℝ) * t w) := by
      intro w
      rw [he, w595197]
      ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      w098827]
    have h1 : D ≤ (finrank ℚ F : ℝ) * Real.log X := by
      have := mul_le_mul_of_nonneg_left w375126 w579870.le
      rwa [w811978] at this
    rw [hD] at h1
    linarith
  have w800715 : ∀ w, -((finrank ℚ F : ℝ) * (w627752 F + Real.log 2)) ≤ e w := by
    intro w
    have h1 := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => (v.mult : ℝ) * e v) (Finset.mem_univ w)
    have h2 : ∑ v ∈ Finset.univ.erase w, (v.mult : ℝ) * e v ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (w627752 F + Real.log 2) :=
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (w703266 v) (Nat.cast_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun v _ _ => mul_nonneg (Nat.cast_nonneg _) w671926)
    rw [← Finset.sum_mul, w098827] at h2
    have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h3 : -((finrank ℚ F : ℝ) * (w627752 F + Real.log 2)) ≤ (w.mult : ℝ) * e w := by
      linarith
    by_cases w865760 : 0 ≤ e w
    · linarith [mul_nonneg w579870.le w671926]
    · have w042932 := not_le.mp w865760
      nlinarith
  have w203211 : Real.log 2 ≤ w627752 F := by linarith [Real.log_two_lt_d9]
  refine ⟨(X : 𝓞 F) * u, Ideal.mul_mem_left I _ w560246, mul_ne_zero w966046 hu0, fun w => ?_⟩
  rw [← he, abs_le]
  constructor
  · have := w800715 w
    nlinarith
  · have := w703266 w
    nlinarith

theorem w053685 (w727006 : w291650) : w452771 := by
  intro F ι _ _ _ x
  classical
  choose n hn hy w463900 hw using fun i => w074125 (x i)
  choose y₀ hy₀ using hy
  have w774704 : ∀ i, 0 ≤ ht (x i) := fun i => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hH : ∀ i, ht (x i) ≤ ∑ j, ht (x j) := fun i => Finset.single_le_sum (fun j _ => w774704 j) (Finset.mem_univ i)
  have w579870 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have w128625 : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  have w587115 : Real.log ((∏ i, n i : ℕ) : ℝ) ≤ finrank ℚ F * ∑ i, ht (x i) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => w463900 i
  have hyx : ∀ i, ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
      ((∏ j, n j : ℕ) : F) * x i := by
    intro i
    have e : ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
        ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : F) * (y₀ i : F) := by
      change algebraMap (𝓞 F) F _ = _
      rw [map_mul, map_natCast]
    rw [e, hy₀ i, ← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨∏ i, n i, fun i => ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i, w128625, w587115,
    fun i => ⟨hyx i, ?_⟩⟩
  have hL : 0 ≤ 2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j) :=
    mul_nonneg (mul_nonneg zero_le_two w579870) (Finset.sum_nonneg fun j _ => w774704 j)
  rw [w763320 w727006 _ _ hL]
  intro w
  rw [hyx i, map_mul, InfinitePlace.map_natCast]
  have w425738 : ((∏ j, n j : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have hpos : (0 : ℝ) < ((∏ j, n j : ℕ) : ℝ) := by exact_mod_cast w128625
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr w587115
  have hwx : w (x i) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have h1 := hw i w
    have h2 : Real.log (max 1 (w (x i))) ≤ finrank ℚ F * ∑ j, ht (x j) :=
      h1.trans (mul_le_mul_of_nonneg_left (hH i) w579870)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h2
    exact (le_max_right _ _).trans h2
  calc ((∏ j, n j : ℕ) : ℝ) * w (x i)
      ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) * Real.exp (finrank ℚ F * ∑ j, ht (x j)) :=
        mul_le_mul w425738 hwx (apply_nonneg w _) (Real.exp_pos _).le
    _ = Real.exp (2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j)) := by rw [← Real.exp_add]; ring_nf

theorem w162168 : w145351 := fun w727006 => ⟨w392772 w727006, w875375 w727006, w053685 w727006⟩

end w439130.V.v801307
