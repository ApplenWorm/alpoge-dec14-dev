module
public import P.M15303
public import P.M65979
public import P.M64771

@[expose] public section

noncomputable section
namespace w387988.w530595
open Polynomial Real Height w439130.V.w618655

namespace w290334

theorem w245586 {S S' : Type} [CommRing S] [CommRing S'] [Algebra ℚ S] [Algebra ℚ S'] (f : S →ₐ[ℚ] S')
    (x y : S) (P : ℚ[X][X]) : f (aevalAeval x y P) = aevalAeval (f x) (f y) P := by
  have h : f.comp (aevalAeval x y) = aevalAeval (f x) (f y) :=
    (aevalAevalEquiv ℚ S').symm.injective (by simp [aevalAevalEquiv_symm_apply])
  exact DFunLike.congr_fun h P


theorem w265057 {F : Type} [Field F] [Algebra ℚ F] (u : F[X]) (c : ℚ[X]) :
    aeval u c = (c.map (algebraMap ℚ F)).comp u := by
  rw [comp_eq_aeval, aeval_map_algebraMap]

theorem w624438 {F : Type} [Field F] [Algebra ℚ F] (u v : F[X]) {P : ℚ[X][X]} {n : ℕ}
    (hP : w387988.w897473.w027929 P n) : (aevalAeval u v P).natDegree ≤ n * u.natDegree + n * v.natDegree := by
  rw [P.as_sum_range_C_mul_X_pow, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  have hk' : k ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hP.1
  refine natDegree_mul_le.trans (add_le_add ?_ ?_)
  · rw [w265057]
    refine natDegree_comp_le.trans (Nat.mul_le_mul_right _ ?_)
    exact (natDegree_map_le).trans (hP.2 k)
  · exact natDegree_pow_le.trans (Nat.mul_le_mul_right _ hk')

theorem w350738 {F : Type} [Field F] [CharZero F] {P A : ℚ[X][X]} {B p q : ℚ[X]}
    (w270241 : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω), aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y)
    (hp : 0 < p.natDegree) {u v : F[X]} (hu : u.natDegree ≤ p.natDegree) (hP : aevalAeval u v P = 0)
    (hB : aeval u B ≠ 0) :
    ∃ t : F[X], t.natDegree ≤ 1 ∧ aeval t p = u ∧ aeval t q = v ∧ t * aeval u B = aevalAeval u v A := by
  classical
  let ι : F[X] →ₐ[ℚ] RatFunc F := IsScalarTower.toAlgHom ℚ F[X] (RatFunc F)
  have hι : ∀ w, ι w = algebraMap F[X] (RatFunc F) w := fun _ => rfl
  have hinj : Function.Injective (algebraMap F[X] (RatFunc F)) := IsFractionRing.injective F[X] (RatFunc F)
  set x := algebraMap F[X] (RatFunc F) u with hx
  set y := algebraMap F[X] (RatFunc F) v with hy
  have hPx : aevalAeval x y P = 0 := by
    rw [hx, hy, ← hι, ← hι, ← w245586, hP, map_zero]
  have w434634 : aeval x B = algebraMap F[X] (RatFunc F) (aeval u B) := aeval_algebraMap_apply _ u B
  have w452276 : aeval x B ≠ 0 := by
    rw [w434634]; exact (map_ne_zero_iff _ hinj).mpr hB
  obtain ⟨h1, h2⟩ := w270241 (RatFunc F) x y hPx w452276
  set τ := aevalAeval x y A / aeval x B with hτ
  set g : F[X][X] := p.map (algebraMap ℚ F[X]) - C u with hg
  have w226542 : (p.map (algebraMap ℚ F[X])).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℚ F[X]).injective _
  have hlead : g.leadingCoeff = algebraMap ℚ F[X] p.leadingCoeff := by
    rw [hg, leadingCoeff_sub_of_degree_lt, leadingCoeff_map_of_injective (algebraMap ℚ F[X]).injective]
    exact lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp (w226542 ▸ hp))
  have w741465 : aeval τ g = 0 := by
    rw [hg, map_sub, aeval_map_algebraMap, h1, aeval_C]
    simp [hx]
  have hint : IsIntegral F[X] τ := by
    have h := isIntegral_leadingCoeff_smul g τ w741465
    rw [hlead] at h
    have h' := h.smul (C (algebraMap ℚ F p.leadingCoeff)⁻¹)
    have hc : algebraMap ℚ F p.leadingCoeff ≠ 0 := by
      simpa using (Polynomial.ne_zero_of_natDegree_gt hp)
    rwa [smul_smul, Polynomial.algebraMap_apply, ← C_mul, inv_mul_cancel₀ hc, C_1, one_smul] at h'
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have htp : aeval t p = u := hinj (by rw [← aeval_algebraMap_apply, ht, h1])
  have w710418 : aeval t q = v := hinj (by rw [← aeval_algebraMap_apply, ht, h2])
  refine ⟨t, ?_, htp, w710418, hinj ?_⟩
  · have h := congrArg natDegree htp
    rw [w265057, natDegree_comp, natDegree_map] at h
    by_contra hc
    have : p.natDegree * 2 ≤ p.natDegree * t.natDegree := Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [map_mul, ht, ← w434634, hτ, div_mul_cancel₀ _ w452276, hx, hy, ← hι, ← hι, ← w245586, hι]


theorem w765862 {F : Type} [Field F] [NumberField F] (r : ℚ) :
    logHeight₁ r ≤ logHeight₁ (algebraMap ℚ F r) := by
  have h3 := w439130.w584307.w262868.w637834 (algebraMap ℚ F r)
  rw [w387988.w428660] at h3
  have h1 : w351061.ht r = logHeight₁ r := by simp [w351061.ht, Module.finrank_self]
  have h2 : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [← h3, h1]
  nlinarith [zero_le_logHeight₁ r]

theorem w107626 {r : ℚ} {H : ℝ} (h : logHeight₁ r ≤ H) : (|r.num| : ℝ) ≤ exp H ∧ (r.den : ℝ) ≤ exp H := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < (max r.num.natAbs r.den : ℕ) := by
    exact_mod_cast lt_of_lt_of_le r.den_pos (le_max_right _ _)
  have hle : ((max r.num.natAbs r.den : ℕ) : ℝ) ≤ exp H := by
    rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr h
  have habs : (|r.num| : ℝ) = (r.num.natAbs : ℝ) := by simp
  constructor
  · rw [habs]; exact le_trans (by exact_mod_cast le_max_left _ _) hle
  · exact le_trans (by exact_mod_cast le_max_right _ _) hle

private theorem w728745 (r : ℚ) : |(r : ℝ)| ≤ |(r.num : ℝ)| := by
  rw [Rat.cast_def, abs_div, Nat.abs_cast]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast r.den_pos)

private theorem w063182 {r : ℚ} (hr : r ≠ 0) : 1 ≤ (r.den : ℝ) * |(r : ℝ)| := by
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have h : (r.den : ℝ) * |(r : ℝ)| = |(r.num : ℝ)| := by
    rw [Rat.cast_def, abs_div, Nat.abs_cast]; field_simp
  rw [h]
  have : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  exact_mod_cast Int.one_le_abs this

private theorem w616806 (f : ℚ[X]) (hd : 0 < f.natDegree) {σ x : ℝ}
    (h : ∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j : ℝ) * σ ^ j = x) (hσ : 1 < |σ|) :
    |(f.coeff f.natDegree : ℝ)| * |σ| ≤ |x| + ∑ j ∈ Finset.range f.natDegree, |(f.coeff j : ℝ)| := by
  set d := f.natDegree
  rw [Finset.sum_range_succ] at h
  have hlead : (f.coeff d : ℝ) * σ ^ d = x - ∑ j ∈ Finset.range d, (f.coeff j : ℝ) * σ ^ j := by linarith
  have hy1 : 1 ≤ |σ| := hσ.le
  have w462571 : ∀ j ∈ Finset.range d, |σ| ^ j ≤ |σ| ^ (d - 1) := fun j hj =>
    pow_le_pow_right₀ hy1 (by simp at hj; omega)
  have key : |(f.coeff d : ℝ)| * |σ| ^ d ≤
      (|x| + ∑ j ∈ Finset.range d, |(f.coeff j : ℝ)|) * |σ| ^ (d - 1) := by
    calc |(f.coeff d : ℝ)| * |σ| ^ d = |x - ∑ j ∈ Finset.range d, (f.coeff j : ℝ) * σ ^ j| := by
          rw [← hlead, abs_mul, abs_pow]
      _ ≤ |x| + ∑ j ∈ Finset.range d, |(f.coeff j : ℝ)| * |σ| ^ j := by
          refine (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
          exact le_of_eq (Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_pow])
      _ ≤ |x| * |σ| ^ (d - 1) + ∑ j ∈ Finset.range d, |(f.coeff j : ℝ)| * |σ| ^ (d - 1) := by
          exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hy1))
            (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (w462571 j hj) (abs_nonneg _))
      _ = _ := by rw [← Finset.sum_mul, add_mul]
  have hd' : |σ| ^ d = |σ| * |σ| ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
  rw [hd', ← mul_assoc] at key
  have hp : 0 < |σ| ^ (d - 1) := by positivity
  exact le_of_mul_le_mul_right key hp

theorem w377852 (f : ℚ[X]) (hd : 0 < f.natDegree) {H : ℝ} (w152520 : 0 ≤ H)
    (hH : ∀ j, logHeight₁ (f.coeff j) ≤ H) : ∃ a : ℤ, a ≠ 0 ∧ ∀ (σ : ℚ) (x : ℤ), f.eval σ = x →
      ∃ k : ℤ, (k : ℚ) = a * σ ∧ |(k : ℝ)| ≤ exp ((f.natDegree + 4) * H) * (f.natDegree + 1 + |(x : ℝ)|) := by
  set d := f.natDegree with w223204
  set D : ℕ := ∏ j ∈ Finset.range (d + 1), (f.coeff j).den with hD
  have w348293 : 0 < D := Finset.prod_pos fun j _ => (f.coeff j).den_pos
  have hdvd : ∀ j ∈ Finset.range (d + 1), (f.coeff j).den ∣ D := fun j hj => Finset.dvd_prod_of_mem _ hj
  set w180953 : ℤ[X] := ∑ j ∈ Finset.range (d + 1),
    monomial j ((f.coeff j).num * ((D / (f.coeff j).den : ℕ) : ℤ)) with w455624
  have hcoeff : ∀ j, ((w180953.coeff j : ℤ) : ℚ) = D * f.coeff j := by
    intro j
    simp only [w180953, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hj
    · have hden : ((f.coeff j).den : ℚ) ≠ 0 := by exact_mod_cast (f.coeff j).den_ne_zero
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hdvd j (Finset.mem_range.mpr hj)) hden]
      conv_rhs => rw [← Rat.num_div_den (f.coeff j)]
      field_simp
    · rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < j by omega)]
      simp
  have w428092 : w180953.map (Int.castRingHom ℚ) = C (D : ℚ) * f := by
    ext j; simp [coeff_map, hcoeff]
  have hfne : f ≠ 0 := fun h0 => by simp [h0] at w223204; omega
  have w727681 : f.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hfne
  have w192123 : w180953.natDegree = d := by
    have h1 := congrArg natDegree w428092
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_C_mul (by exact_mod_cast w348293.ne')]
      at h1
    exact h1
  set a : ℤ := w180953.coeff d with ha
  have haq : (a : ℚ) = D * f.coeff d := hcoeff d
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0] at haq; push_cast at haq
    exact w727681 (by have : (D : ℚ) ≠ 0 := by exact_mod_cast w348293.ne'
                      exact (mul_eq_zero.mp haq.symm).resolve_left this)
  have w524358 : ∀ j, |((f.coeff j : ℚ) : ℝ)| ≤ exp H := fun j =>
    (w728745 _).trans (by exact_mod_cast (w107626 (hH j)).1)
  have w348618 : (D : ℝ) ≤ exp ((d + 1) * H) := by
    rw [hD, Nat.cast_prod]
    calc ∏ j ∈ Finset.range (d + 1), ((f.coeff j).den : ℝ) ≤ ∏ _j ∈ Finset.range (d + 1), exp H :=
          Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => (w107626 (hH j)).2)
      _ = exp ((d + 1) * H) := by
          rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]; push_cast; ring_nf
  have w350021 : |(a : ℝ)| ≤ exp ((d + 2) * H) := by
    have : (a : ℝ) = D * ((f.coeff d : ℚ) : ℝ) := by exact_mod_cast haq
    rw [this, abs_mul, Nat.abs_cast]
    calc (D : ℝ) * |((f.coeff d : ℚ) : ℝ)| ≤ exp ((d + 1) * H) * exp H :=
          mul_le_mul w348618 (w524358 d) (abs_nonneg _) (by positivity)
      _ = exp ((d + 2) * H) := by rw [← Real.exp_add]; ring_nf
  refine ⟨a, ha0, fun σ x hx => ?_⟩
  set Q : ℤ[X] := w180953 - C (D * x) with hQ
  have hgne : w180953 ≠ 0 := by intro h0; rw [h0, natDegree_zero] at w192123; omega
  have w453817 : 0 < w180953.degree := by rw [degree_eq_natDegree hgne, w192123]; exact_mod_cast hd
  have w653855 : Q.leadingCoeff = a := by
    rw [hQ, leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt w453817), leadingCoeff, w192123]
  have w759951 : Q ≠ 0 := by intro h0; rw [h0, leadingCoeff_zero] at w653855; exact ha0 w653855.symm
  have w432456 : aeval σ Q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, hQ, Polynomial.map_sub, w428092, Polynomial.map_C]
    simp [hx]
  have hint := isInteger_of_is_root_of_monic (monic_integralNormalization w759951)
    (integralNormalization_aeval_eq_zero w432456 fun y hy => by simpa using hy)
  obtain ⟨k, hk⟩ := hint
  rw [w653855] at hk
  have w649193 : (k : ℚ) = a * σ := by simpa using hk
  refine ⟨k, w649193, ?_⟩
  have w942730 : (k : ℝ) = (a : ℝ) * (σ : ℝ) := by exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) w649193
  have hsum : ∑ j ∈ Finset.range (d + 1), ((f.coeff j : ℚ) : ℝ) * (σ : ℝ) ^ j = (x : ℝ) := by
    have := congrArg (Rat.cast : ℚ → ℝ) hx
    rw [eval_eq_sum_range] at this
    push_cast at this
    exact this
  have heH : 1 ≤ exp H := Real.one_le_exp w152520
  have hx0 : 0 ≤ |(x : ℝ)| := abs_nonneg _
  have hσ : |(σ : ℝ)| ≤ exp (2 * H) * (d + 1 + |(x : ℝ)|) := by
    have e2 : exp (2 * H) = exp H * exp H := by rw [← Real.exp_add]; ring_nf
    rcases le_or_gt |(σ : ℝ)| 1 with h1 | h1
    · rw [e2]; nlinarith
    · have hc := w616806 f hd hsum h1
      have hS : ∑ j ∈ Finset.range d, |((f.coeff j : ℚ) : ℝ)| ≤ d * exp H := by
        calc _ ≤ ∑ _j ∈ Finset.range d, exp H := Finset.sum_le_sum fun j _ => w524358 j
          _ = d * exp H := by simp
      have w800715 := w063182 w727681
      have hden := (w107626 (hH d)).2
      have w130709 : 1 ≤ exp H * |((f.coeff d : ℚ) : ℝ)| :=
        w800715.trans (mul_le_mul_of_nonneg_right hden (abs_nonneg _))
      have w732630 : 0 ≤ |(σ : ℝ)| := abs_nonneg _
      have h5 : exp H * |(x : ℝ)| ≤ exp H * exp H * |(x : ℝ)| := by
        nlinarith [mul_nonneg (exp_pos H).le hx0]
      have w911673 : 0 ≤ exp H * exp H := by positivity
      rw [e2]
      calc |(σ : ℝ)| ≤ (exp H * |((f.coeff d : ℚ) : ℝ)|) * |(σ : ℝ)| := le_mul_of_one_le_left w732630 w130709
        _ = exp H * (|((f.coeff d : ℚ) : ℝ)| * |(σ : ℝ)|) := by ring
        _ ≤ exp H * (|(x : ℝ)| + d * exp H) :=
            mul_le_mul_of_nonneg_left (hc.trans (by linarith)) (by positivity)
        _ ≤ exp H * exp H * (d + 1 + |(x : ℝ)|) := by nlinarith
  rw [w942730, abs_mul]
  calc |(a : ℝ)| * |(σ : ℝ)| ≤ exp ((d + 2) * H) * (exp (2 * H) * (d + 1 + |(x : ℝ)|)) :=
        mul_le_mul w350021 hσ (abs_nonneg _) (by positivity)
    _ = exp ((d + 4) * H) * (d + 1 + |(x : ℝ)|) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf

theorem v133787 {P : ℚ[X][X]} {B : ℚ[X]} {n : ℕ} (w022361 : P.Monic) (w773064 : P.natDegree ≤ n) (hB : B ≠ 0)
    (w109975 : B.natDegree ≤ n) (T : Finset (Fin 2 → ℤ)) (hT : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) :
    (T.filter fun z => B.eval (z 0 : ℚ) = 0).card ≤ n * n := by
  classical
  set S := T.filter fun z => B.eval (z 0 : ℚ) = 0
  have himage : (S.image fun z => z 0).card ≤ n := by
    calc (S.image fun z => z 0).card ≤ B.roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun a : ℤ => (a : ℚ)) (fun a ha => ?_)
            (fun a _ b _ hab => Int.cast_injective hab)
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
          have hz' := (Finset.mem_filter.mp hz).2
          simp [Multiset.mem_toFinset, mem_roots hB, IsRoot, hz']
      _ ≤ B.roots.card := Multiset.toFinset_card_le _
      _ ≤ B.natDegree := card_roots' B
      _ ≤ n := w109975
  have w555879 : ∀ a ∈ S.image fun z => z 0, (S.filter fun z => z 0 = a).card ≤ n := by
    intro a _
    set Q := P.map (evalRingHom (a : ℚ))
    have w544475 : Q.Monic := w022361.map _
    calc (S.filter fun z => z 0 = a).card ≤ Q.roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun z => (z 1 : ℚ)) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
          · have w922698 := Finset.mem_filter.mp hz
            have w650175 := (Finset.mem_filter.mp w922698.1).1
            simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots w544475.ne_zero, IsRoot, Q, eval_map,
              eval₂_evalRingHom]
            rw [← w922698.2]
            exact hT z w650175
          · have h1 := (Finset.mem_filter.mp hz).2
            have h2 := (Finset.mem_filter.mp hz').2
            funext i
            fin_cases i
            · simp [h1, h2]
            · show z 1 = z' 1
              have h' : ((z 1 : ℤ) : ℚ) = z' 1 := h
              exact_mod_cast h'
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := card_roots' Q
      _ = P.natDegree := w022361.natDegree_map _
      _ ≤ n := w773064
  calc S.card ≤ n * (S.image fun z => z 0).card := Finset.card_le_mul_card_image S n w555879
    _ ≤ n * n := Nat.mul_le_mul_left n himage

abbrev w937576 (d d' N : ℕ) : Type := Fin (d + 1) ⊕ Fin (d' + 1) ⊕ Fin N

def w215121 (d d' N : ℕ) (w : Fin N → Fin 2 → ℤ) (i₀ i₁ : Fin N) : Set (MvPolynomial (w937576 d d' N) ℤ) :=
  Set.range (fun i => ∑ j : Fin (d + 1), MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr (Sum.inr i)) ^ (j : ℕ)
      - MvPolynomial.C (w i 0)) ∪
    Set.range (fun i => ∑ j : Fin (d' + 1), MvPolynomial.X (Sum.inr (Sum.inl j)) *
      MvPolynomial.X (Sum.inr (Sum.inr i)) ^ (j : ℕ) - MvPolynomial.C (w i 1)) ∪
    {MvPolynomial.X (Sum.inr (Sum.inr i₀)), MvPolynomial.X (Sum.inr (Sum.inr i₁)) - 1}

theorem w834731 {Ω : Type} [CommRing Ω] {d d' N : ℕ} {w : Fin N → Fin 2 → ℤ} {i₀ i₁ : Fin N}
    (u : w937576 d d' N → Ω) : v915932 (w215121 d d' N w i₀ i₁) u ↔
      (∀ i, ∑ j : Fin (d + 1), u (Sum.inl j) * u (Sum.inr (Sum.inr i)) ^ (j : ℕ) = w i 0) ∧
      (∀ i, ∑ j : Fin (d' + 1), u (Sum.inr (Sum.inl j)) * u (Sum.inr (Sum.inr i)) ^ (j : ℕ) = w i 1) ∧
      u (Sum.inr (Sum.inr i₀)) = 0 ∧ u (Sum.inr (Sum.inr i₁)) = 1 := by
  simp only [v915932, w215121, Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
    · simpa [sub_eq_zero] using h _ (Or.inl (Or.inl ⟨i, rfl⟩))
    · simpa [sub_eq_zero] using h _ (Or.inl (Or.inr ⟨i, rfl⟩))
    · simpa using h _ (Or.inr (Or.inl rfl))
    · simpa [sub_eq_zero] using h _ (Or.inr (Or.inr rfl))
  · rintro ⟨h1, h2, h3, h4⟩ f ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl)
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · simp [h4]

private def w681076 {σ : Type} (f : MvPolynomial σ ℤ) : ℝ := ∑ a ∈ f.support, |(f.coeff a : ℝ)|

private theorem w379076 {σ : Type} (f g : MvPolynomial σ ℤ) : w681076 (f + g) ≤ w681076 f + w681076 g := by
  classical
  unfold w681076
  calc ∑ a ∈ (f + g).support, |((f + g).coeff a : ℝ)| ≤ ∑ a ∈ f.support ∪ g.support, |((f + g).coeff a : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg MvPolynomial.support_add fun _ _ _ => abs_nonneg _
    _ ≤ ∑ a ∈ f.support ∪ g.support, (|(f.coeff a : ℝ)| + |(g.coeff a : ℝ)|) :=
        Finset.sum_le_sum fun a _ => by
          have hc : (f + g).coeff a = f.coeff a + g.coeff a := by simp
          rw [hc, Int.cast_add]; exact abs_add_le _ _
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun a _ ha => by
            simp [MvPolynomial.notMem_support_iff.mp ha]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun a _ ha => by
            simp [MvPolynomial.notMem_support_iff.mp ha]).symm

private theorem w923966 {σ : Type} (f g : MvPolynomial σ ℤ) : w681076 (f - g) ≤ w681076 f + w681076 g := by
  have h : w681076 (-g) = w681076 g := by simp [w681076, MvPolynomial.support_neg]
  rw [sub_eq_add_neg, ← h]
  exact w379076 _ _

private theorem w117407 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w681076 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w681076 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w681076]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (w379076 _ _).trans (add_le_add le_rfl ih)

private theorem w668258 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    w681076 (MvPolynomial.monomial m c) ≤ |(c : ℝ)| := by
  classical
  unfold w681076
  rw [MvPolynomial.support_monomial]
  split_ifs with hc
  · simp
  · simp [MvPolynomial.coeff_monomial]

theorem w527934 {d d' N g : ℕ} {h : ℝ} {w : Fin N → Fin 2 → ℤ} {i₀ i₁ : Fin N} (hg : max d d' + 1 ≤ g)
    (hh : ∀ i k, (max d d' + 1 : ℝ) + |(w i k : ℝ)| ≤ exp h) (h2 : 2 ≤ exp h) :
    ∀ f ∈ w215121 d d' N w i₀ i₁, v686540 g h f := by
  classical
  have hmono : ∀ (a b : w937576 d d' N) (j : ℕ),
      w681076 (MvPolynomial.X a * MvPolynomial.X b ^ j : MvPolynomial (w937576 d d' N) ℤ) ≤ 1 := by
    intro a b j
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    simpa using w668258 (Finsupp.single a 1 + Finsupp.single b j) (1 : ℤ)
  have hC : ∀ c : ℤ, w681076 (MvPolynomial.C c : MvPolynomial (w937576 d d' N) ℤ) ≤ |(c : ℝ)| := fun c => by
    rw [MvPolynomial.C_apply]; exact w668258 _ _
  have hX : ∀ a : w937576 d d' N, w681076 (MvPolynomial.X a : MvPolynomial (w937576 d d' N) ℤ) ≤ 1 := by
    intro a
    change w681076 (MvPolynomial.monomial (Finsupp.single a 1) (1 : ℤ)) ≤ 1
    simpa using w668258 (Finsupp.single a 1) (1 : ℤ)
  have w795580 : ∀ (e : ℕ) (a : Fin (e + 1) → w937576 d d' N) (b : w937576 d d' N) (c : ℤ), e ≤ max d d' →
      (∑ j : Fin (e + 1), MvPolynomial.X (a j) * MvPolynomial.X b ^ (j : ℕ) - MvPolynomial.C c).totalDegree ≤ g := by
    intro e a b c he
    refine (MvPolynomial.totalDegree_sub_C_le _ _).trans ((MvPolynomial.totalDegree_finsetSum _ _).trans ?_)
    refine Finset.sup_le fun j _ => (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow]
    have := j.isLt
    omega
  have hsum : ∀ (e : ℕ) (a : Fin (e + 1) → w937576 d d' N) (b : w937576 d d' N) (c : ℤ), e ≤ max d d' →
      w681076 (∑ j : Fin (e + 1), MvPolynomial.X (a j) * MvPolynomial.X b ^ (j : ℕ) - MvPolynomial.C c) ≤
        (max d d' + 1 : ℝ) + |(c : ℝ)| := by
    intro e a b c he
    refine (w923966 _ _).trans (add_le_add ((w117407 _ _).trans ?_) (hC c))
    calc ∑ j : Fin (e + 1), w681076 (MvPolynomial.X (a j) * MvPolynomial.X b ^ (j : ℕ)) ≤ ∑ _j : Fin (e + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => hmono _ _ _
      _ = e + 1 := by simp
      _ ≤ max d d' + 1 := by exact_mod_cast Nat.add_le_add_right he 1
  simp only [w215121, Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro f ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl)
  · exact ⟨w795580 d _ _ _ (le_max_left _ _), (hsum d _ _ _ (le_max_left _ _)).trans (hh i 0)⟩
  · exact ⟨w795580 d' _ _ _ (le_max_right _ _), (hsum d' _ _ _ (le_max_right _ _)).trans (hh i 1)⟩
  · refine ⟨by rw [MvPolynomial.totalDegree_X]; omega, ?_⟩
    exact (hX _).trans (by linarith)
  · refine ⟨(MvPolynomial.totalDegree_sub _ _).trans ?_, ?_⟩
    · rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_one]; omega
    · have h3 := hC 1
      rw [MvPolynomial.C_1] at h3
      calc _ ≤ w681076 (MvPolynomial.X (Sum.inr (Sum.inr i₁)) : MvPolynomial (w937576 d d' N) ℤ) + w681076 1 :=
            w923966 _ _
        _ ≤ 1 + 1 := add_le_add (hX _) (by simpa using h3)
        _ ≤ exp h := by linarith

private theorem v190449 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) := by
    calc b < b + 2 := by omega
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact (h1.trans_le (hG.2 b)).le

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) (b k j : ℕ) : G^[k] b ≤ G^[k + j] b := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (v190449 hG _)

theorem v159485 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : 1 ≤ G (2 * n ^ 2 + 2 * n + 3) ∧
    (n + 5) ^ 2 * G (2 * n ^ 2 + 2 * n + 3) ≤ G' n := by
  obtain ⟨w926297, w453135⟩ := hG
  have hmono := w926297.1
  have hpos : 1 ≤ G (2 * n ^ 2 + 2 * n + 3) := by
    have := w926297.2 (2 * n ^ 2 + 2 * n + 3)
    exact le_trans (Nat.one_le_pow _ _ (by omega)) this
  refine ⟨hpos, ?_⟩
  have hn : 2 * n ^ 2 + 2 * n + 3 ≤ G n := by
    refine le_trans ?_ (w926297.2 n)
    have h1 : n + 1 ≤ (n + 2) ^ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simp
      · exact (by omega : n + 1 ≤ n + 2).trans (Nat.le_self_pow (by omega) _)
    calc 2 * n ^ 2 + 2 * n + 3 ≤ (n + 2) ^ 2 * (n + 1) := by nlinarith
      _ ≤ (n + 2) ^ 2 * (n + 2) ^ n := Nat.mul_le_mul_left _ h1
      _ = (n + 2) ^ (n + 2) := by ring
  set M := G (G n) with hM
  have w998494 : G (2 * n ^ 2 + 2 * n + 3) ≤ M := hmono hn
  have hn3 : n + 3 ≤ G n := by
    refine le_trans ?_ (w926297.2 n)
    calc n + 3 ≤ (n + 2) ^ 2 := by nlinarith
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hM3 : n + 3 ≤ M := hn3.trans (v190449 w926297 _)
  have w624089 : M ≤ (M + 2) ^ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · omega
    · exact (Nat.lt_pow_self (by omega : 1 < M + 2)).le
  have w424931 : (n + 5) ^ 2 * M ≤ G M := by
    refine le_trans ?_ (w926297.2 M)
    calc (n + 5) ^ 2 * M ≤ (M + 2) ^ 2 * (M + 2) ^ M :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) w624089
      _ = (M + 2) ^ (M + 2) := by ring
  have h3 : G M = G^[3] n := by simp [hM, Function.iterate_succ_apply']
  calc (n + 5) ^ 2 * G (2 * n ^ 2 + 2 * n + 3) ≤ (n + 5) ^ 2 * M := Nat.mul_le_mul_left _ w998494
    _ ≤ G^[3] n := h3 ▸ w424931
    _ ≤ G^[3 + 96] n := w496146 w926297 n 3 96
    _ ≤ G' n := w453135 n

theorem w988879 {n : ℕ} {d J Γ G' : ℝ} (w513829 : 1 ≤ J) (hd : d ≤ n) (hΓ : 1 ≤ Γ) (hG : (n + 5) ^ 2 * Γ ≤ G') :
    (d + 4) * (Γ * (1 + (J + log (n + 2)))) + (J + log (n + 2)) ≤ G' * J := by
  have w262360 : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
  have hL : log ((n : ℝ) + 2) ≤ n + 1 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < n + 2 by positivity)
    linarith
  have hn : (0 : ℝ) ≤ n := by positivity
  have e1 : 1 + (J + log (n + 2)) ≤ (n + 3) * J := by nlinarith
  have w694113 : (d + 4) * (Γ * (1 + (J + log (n + 2)))) ≤ (n + 4) * (Γ * ((n + 3) * J)) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left e1 (by positivity)) (by positivity) (by positivity)
  have w033666 : J + log (n + 2) ≤ (n + 2) * J := by nlinarith
  have w574061 : (n + 4) * (Γ * ((n + 3) * J)) + (n + 2) * J ≤ ((n + 5) ^ 2 * Γ) * J := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hΓ) (by positivity : (0 : ℝ) ≤ 2 * n + 13))
      (by linarith : (0 : ℝ) ≤ J), mul_nonneg (by positivity : (0 : ℝ) ≤ n + 11) (by linarith : (0 : ℝ) ≤ J)]
  have w727708 : ((n + 5) ^ 2 * Γ) * J ≤ G' * J := mul_le_mul_of_nonneg_right hG (by linarith)
  linarith


def v901826 (A : ℚ[X][X]) (B : ℚ[X]) (z : Fin 2 → ℤ) : ℚ := A.evalEval (z 0 : ℚ) (z 1 : ℚ) / B.eval (z 0 : ℚ)

theorem w768506 {P A : ℚ[X][X]} {B p q : ℚ[X]}
    (w270241 : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω), aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y)
    {z : Fin 2 → ℤ} (hz : P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0) (hB : B.eval (z 0 : ℚ) ≠ 0) :
    p.eval (v901826 A B z) = z 0 ∧ q.eval (v901826 A B z) = z 1 := by
  have h := w270241 ℚ (z 0 : ℚ) (z 1 : ℚ) (by rwa [coe_aevalAeval_eq_evalEval])
    (by rwa [coe_aeval_eq_eval])
  simp only [coe_aevalAeval_eq_evalEval, coe_aeval_eq_eval] at h
  exact h

end w290334

end w387988.w530595
