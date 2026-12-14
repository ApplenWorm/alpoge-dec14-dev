import Mathlib
import P.M49818
import P.M73073
import P.M27004
import P.M52964
import P.M24679
import P.M10048

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w453161

open MvPolynomial w733392.G w733392.E

theorem w958226 (d z : ℕ) (hd : 1024 ≤ d) (hz : z ≤ 10) :
    2 ^ ((d ^ 43 + 1) ^ 11) * ((w957363 d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
      w198710 z d (3 * d ^ 28 + 1) (d ^ 31))) ≤ 2 ^ (d ^ 892) := by
  have w469865 : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have w477685 : 1 ≤ d := by omega
  have hk : w957363 d ≤ d ^ 14 := by
    unfold w957363 w687699
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have w972647 : w957363 d * (3 * d ^ 28 + 1) + 1 ≤ d ^ 42 := by
    unfold w957363 w687699
    have h4 : 4 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    have w809874 : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1 ≤ 4 * 11 ^ 10 * d ^ 38 := by
      have w754179 : 1 ≤ 11 ^ 10 * d ^ 10 := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h2 : 2 ≤ d ^ 28 := le_trans (by omega) (Nat.le_self_pow (by norm_num) d)
      calc 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1
          ≤ 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 11 ^ 10 * d ^ 10 := by omega
        _ = 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 2) := by ring
        _ ≤ 11 ^ 10 * d ^ 10 * (4 * d ^ 28) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 11 ^ 10 * d ^ 38 := by ring
    calc _ ≤ 4 * 11 ^ 10 * d ^ 38 := this
      _ ≤ d ^ 4 * d ^ 38 := Nat.mul_le_mul_right _ h4
      _ = d ^ 42 := by ring
  have w646079 : d ^ 14 * (3 * d ^ 28 + 1) + 1 ≤ 4 * d ^ 42 := by
    have : d ^ 14 < d ^ 42 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    rw [show d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 by ring]
    omega
  have w070485 : w802810 z d (3 * d ^ 28 + 1) ≤ d ^ 435 := by
    unfold w802810
    have h1 : (w957363 d * (3 * d ^ 28 + 1) + 1) ^ z ≤ d ^ 420 := by
      calc _ ≤ (d ^ 42) ^ z := Nat.pow_le_pow_left w972647 z
        _ ≤ (d ^ 42) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = d ^ 420 := by ring
    have h2 : w957363 d + 1 ≤ d ^ 14 := by
      unfold w957363 w687699
      have : 11 ^ 10 * d ^ 10 + 1 ≤ 2 * 11 ^ 10 * d ^ 10 := by
        have : 1 ≤ d ^ 10 := Nat.one_le_pow _ _ (by omega); nlinarith
      have h4 : 2 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
      calc _ ≤ 2 * 11 ^ 10 * d ^ 10 := this
        _ ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ h4
        _ = d ^ 14 := by ring
    have h3 : 10 * (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ d ^ 423 := by
      have h5 : 10 * 4 ^ 10 ≤ d ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 3)
      calc _ ≤ 10 * (4 * d ^ 42) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w646079 10)
        _ = 10 * 4 ^ 10 * d ^ 420 := by ring
        _ ≤ d ^ 3 * d ^ 420 := Nat.mul_le_mul_right _ h5
        _ = d ^ 423 := by ring
    have w911673 : d ^ 423 ≤ d ^ 434 := Nat.pow_le_pow_right w477685 (by norm_num)
    have e : d ^ 435 = d * d ^ 434 := by ring
    calc _ ≤ d ^ 420 * d ^ 14 + d ^ 423 := Nat.add_le_add (Nat.mul_le_mul h1 h2) h3
      _ = d ^ 434 + d ^ 423 := by ring
      _ ≤ d ^ 435 := by
        have : 2 * d ^ 434 ≤ d * d ^ 434 := Nat.mul_le_mul_right _ (by omega)
        rw [e]; omega
  have hB : w198710 z d (3 * d ^ 28 + 1) (d ^ 31) ≤ 2 ^ (d ^ 871) := by
    unfold w198710
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 : 2 * (d ^ 31 * w957363 d) ≤ d ^ 46 := by
      calc _ ≤ 2 * (d ^ 31 * d ^ 14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
        _ = 2 * d ^ 45 := by ring
        _ ≤ d * d ^ 45 := Nat.mul_le_mul_right _ (by omega)
        _ = d ^ 46 := by ring
    have h2 : d ^ 46 ≤ d ^ 435 := Nat.pow_le_pow_right w477685 (by norm_num)
    have e : d ^ 436 = d * d ^ 435 := by ring
    calc _ ≤ d ^ 435 * (d ^ 46 + d ^ 435) := Nat.mul_le_mul w070485 (Nat.add_le_add h1 w070485)
      _ ≤ d ^ 435 * d ^ 436 := Nat.mul_le_mul_left _ (by rw [e]; nlinarith)
      _ = d ^ 871 := by ring
  have hc1 : (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ 2 ^ (d ^ 2) := by
    have : 4 * d ^ 42 ≤ 2 ^ (d * 43) := by
      have h := w320324 w469865 43
      have e : d ^ 43 = d * d ^ 42 := by ring
      have : 4 * d ^ 42 ≤ d ^ 43 := by rw [e]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    refine (w320324 (w646079.trans this) 10).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    nlinarith
  have w009678 : w957363 d + 1 ≤ 2 ^ (d ^ 2) := by
    have h := w320324 w469865 14
    have : w957363 d + 1 ≤ 2 ^ (d * 14) := by
      have w147580 : d ^ 14 ≤ 2 ^ (d * 14) := h
      have : w957363 d < d ^ 14 := by
        unfold w957363 w687699
        have : 11 ^ 10 < d ^ 4 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hd 4)
        calc 11 ^ 10 * d ^ 10 < d ^ 4 * d ^ 10 :=
              Nat.mul_lt_mul_of_pos_right this (pow_pos (by omega) _)
          _ = d ^ 14 := by ring
      omega
    exact w703770 this (by nlinarith)
  have hG : (d ^ 43 + 1) ^ 11 ≤ d ^ 484 := by
    have : d ^ 43 + 1 ≤ d ^ 44 := by
      have e : d ^ 44 = d * d ^ 43 := by ring
      have : 1 ≤ d ^ 43 := Nat.one_le_pow _ _ (by omega)
      rw [e]; nlinarith
    calc _ ≤ (d ^ 44) ^ 11 := Nat.pow_le_pow_left this 11
      _ = d ^ 484 := by ring
  calc 2 ^ ((d ^ 43 + 1) ^ 11) * ((w957363 d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
        w198710 z d (3 * d ^ 28 + 1) (d ^ 31)))
      ≤ 2 ^ (d ^ 484) * (2 ^ (d ^ 2) * (2 ^ (d ^ 2) * 2 ^ (d ^ 871))) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hG)
        exact Nat.mul_le_mul w009678 (Nat.mul_le_mul hc1 hB)
    _ = 2 ^ (d ^ 484 + d ^ 2 + d ^ 2 + d ^ 871) := by rw [pow_add, pow_add, pow_add]; ring
    _ ≤ 2 ^ (d ^ 892) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h1 : d ^ 2 ≤ d ^ 871 := Nat.pow_le_pow_right w477685 (by norm_num)
        have h2 : d ^ 484 ≤ d ^ 871 := Nat.pow_le_pow_right w477685 (by norm_num)
        have h3 : d ^ 871 ≤ d ^ 891 := Nat.pow_le_pow_right w477685 (by norm_num)
        have e : d ^ 892 = d * d ^ 891 := by ring
        rw [e]; nlinarith

theorem w017423 (d : ℕ) (hd : 1024 ≤ d) : d ^ 14 * (3 * d ^ 28 + 1) + w957363 d ≤ d ^ 43 := by
  have hk : w957363 d ≤ d ^ 14 := by
    unfold w957363 w687699
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have h1 : d ^ 14 ≤ d ^ 42 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 := by ring
  have e2 : d ^ 43 = d * d ^ 42 := by ring
  rw [e, e2]; nlinarith


theorem w479380 {w871030 : Type} [Field w871030] (lam : Fin 10 → w028937) (η : Fin 10 → w871030) :
    aeval η (bind₁ lam w085355) = w312948 lam η := by
  rw [aeval_bind₁]
  simp [w085355, w827330, w171756, w312948, w656543, w140923]

theorem w633505 {w871030 : Type} [Field w871030] (v : AddValuation w871030 (WithTop ℤ)) (a b : w871030)
    (hb : b ≠ 0) (hab : v b ≤ v a) : 0 ≤ v (a / b) := by
  by_contra h
  rw [not_le] at h
  obtain ⟨w091031, w777486⟩ := w733392.G.w530636.v013988 v hb
  have w713276 : a / b ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero] at h; exact absurd h (not_lt.2 le_top)
  obtain ⟨m, hm⟩ := w733392.G.w530636.v013988 v w713276
  have ha : v a = ((m + w091031 : ℤ) : WithTop ℤ) := by
    rw [show a = a / b * b by field_simp, AddValuation.map_mul, hm, w777486]; rfl
  rw [hm] at h
  rw [w777486, ha] at hab
  have h1 : w091031 ≤ m + w091031 := WithTop.coe_le_coe.1 hab
  have h2 : m < 0 := by exact_mod_cast h
  omega

theorem w591524 {M w871030 : Type} [CommRing M] [IsDomain M] [UniqueFactorizationMonoid M]
    [Field w871030] (E : M →+* w871030) (x : M) (hx : x ≠ 0) (w169809 : E x = 0) :
    ∃ p : M, Irreducible p ∧ p ∣ x ∧ E p = 0 := by
  revert hx w169809
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hE
    exact absurd hE ((hx.map E).ne_zero)
  | h₃ a p ha hp ih =>
    intro _ hE
    rw [map_mul] at hE
    rcases mul_eq_zero.1 hE with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨r, hr, hra, w939143⟩ := ih ha h
      exact ⟨r, hr, dvd_mul_of_dvd_right hra p, w939143⟩

theorem w739992 {w871030 : Type} [Field w871030] (a u v : w871030) (w573381 : v ≠ 0) (n K : ℕ) (hn : n ≤ K) :
    v ^ K * (a * (u / v) ^ n) = a * u ^ n * v ^ (K - n) := by
  rw [show v ^ K = v ^ n * v ^ (K - n) by rw [← pow_add, Nat.add_sub_cancel' hn], div_pow]
  field_simp

end w733392.X.w453161

namespace w733392.X

open MvPolynomial w733392.G w733392.E w733392.X.w453161

theorem w331135 : w733392.X.w468464 := by
  intro F _ _ y q z δ ξ lam mu m hδ hS w871030 _ _ η hG w hw w314287 w687556 w991508 c hc ht w573381 w107972
  classical
  obtain ⟨hz, hLP, -, w075152, -⟩ := hS
  obtain ⟨-, hAI, -, w212918, hfin, -, -⟩ := hG
  have hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ w061632 (lam i) ≤ 2 ^ (δ ^ 2) := fun i =>
    ⟨(hLP.1 i).1.totalDegree_le, (hLP.1 i).2⟩
  obtain ⟨hud, w916552, w624778, w865778⟩ := w999253 δ c hδ hc lam hl
  obtain ⟨b, w156631, hb, A, -, hrel⟩ := w733392.E.w248832 z δ (3 * δ ^ 28 + 1) (δ ^ 31) m
    (bind₁ lam (w085355 ^ w543874 δ)) (bind₁ lam (w543063 (w543874 δ) c)) hz hδ (by omega)
    (Nat.one_le_pow _ _ (by omega)) w075152 hud w624778 w916552 w865778
  have w793937 : ∑ i : Fin (w957363 δ + 1), aeval η (b i) * (w312948 lam η ^ w543874 δ) ^ (w957363 δ - i.val) *
      (aeval η (bind₁ lam (w543063 (w543874 δ) c))) ^ i.val = 0 := by
    have h1 := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, w479380] at h1
    rw [h1]
    apply Finset.sum_eq_zero
    intro j hj
    rw [w212918 j (Finset.mem_filter.1 hj).2, mul_zero]
  have w418262 : ∀ i, ∃ b' : MvPolynomial (w734571 z) ℤ, rename Subtype.val b' = b i := fun i =>
    exists_rename_eq_of_vars_subset_range (b i) Subtype.val Subtype.val_injective (by
      intro j hj
      have := (hb i).1 hj
      simp only [w515026, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨j, this⟩, rfl⟩)
  choose b' hb' using w418262
  set w916375 := w312948 lam η ^ w543874 δ with w391890
  set w340883 := aeval η (bind₁ lam (w543063 (w543874 δ) c)) with w920957
  have w416241 : ∀ i, (w250660 z η).toRingHom (b' i) = aeval η (b i) := fun i => by
    rw [← hb' i, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w250660, aeval_rename]; rfl
  let B' : ℕ → MvPolynomial (w734571 z) ℤ := fun n =>
    if h : n ≤ w957363 δ then b' ⟨w957363 δ - n, by omega⟩ else 0
  let χ : Polynomial (MvPolynomial (w734571 z) ℤ) :=
    ∑ n ∈ Finset.range (w957363 δ + 1), Polynomial.C (B' n) * Polynomial.X ^ n
  have w414291 : ∀ n, χ.coeff n = B' n := by
    intro n
    simp only [χ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single n (fun i _ hi => if_neg (Ne.symm hi)) (fun hn => ?_), if_pos rfl]
    rw [if_pos rfl]
    simp only [B']
    rw [dif_neg (by simp at hn; omega)]
  have w132923 : ∀ i : Fin (w957363 δ + 1), B' (w957363 δ - i.val) = b' i := by
    intro i
    simp only [B']
    rw [dif_pos (Nat.sub_le _ _)]
    exact congrArg b' (Fin.ext (by simp only; have := i.2; omega))
  have w549795 : χ ≠ 0 := by
    obtain ⟨i, hi⟩ := w156631
    intro h
    have h1 := w414291 (w957363 δ - i.val)
    rw [h, Polynomial.coeff_zero, w132923] at h1
    apply hi
    rw [← hb' i, ← h1, map_zero]
  have w703883 : w340883 ^ w957363 δ * (χ.map (w250660 z η).toRingHom).eval (w916375 / w340883) =
      ∑ n ∈ Finset.range (w957363 δ + 1), (w250660 z η).toRingHom (B' n) * w916375 ^ n * w340883 ^ (w957363 δ - n) := by
    rw [Polynomial.eval_map]
    simp only [χ, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    exact w739992 _ w916375 w340883 w573381 n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have w182475 : ∑ n ∈ Finset.range (w957363 δ + 1),
      (w250660 z η).toRingHom (B' n) * w916375 ^ n * w340883 ^ (w957363 δ - n) =
      ∑ i : Fin (w957363 δ + 1), aeval η (b i) * w916375 ^ (w957363 δ - i.val) * w340883 ^ i.val := by
    rw [← Finset.sum_range_reflect, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [show w957363 δ + 1 - 1 - i.val = w957363 δ - i.val by omega, w132923, w416241,
      show w957363 δ - (w957363 δ - i.val) = i.val by have := i.2; omega]
  have hχφ : (χ.map (w250660 z η).toRingHom).eval (w916375 / w340883) = 0 := by
    have h := w703883.trans (w182475.trans w793937)
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ w573381)
  obtain ⟨P, hPirr, w980019, w498314⟩ := w591524
    ((Polynomial.evalRingHom (w916375 / w340883)).comp (Polynomial.mapRingHom (w250660 z η).toRingHom)) χ w549795
    (by simpa using hχφ)
  have w610328 : (P.map (w250660 z η).toRingHom).eval (w916375 / w340883) = 0 := by simpa using w498314
  have w359320 := w719470 z η hAI
  have w686147 : 1 ≤ P.natDegree := by
    by_contra h0
    have h1 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.map_C, Polynomial.eval_C] at w610328
    have h2 : P.coeff 0 = 0 := w359320 (by rw [map_zero (w250660 z η)]; exact w610328)
    exact hPirr.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero h1, h2, map_zero])
  let w101655 : MvPolynomial (w734571 z) ℤ →+* w028937 := (rename (Subtype.val : w734571 z → Fin 10)).toRingHom
  have w461186 : Function.Injective w101655 := rename_injective _ Subtype.val_injective
  have hρ : ∀ p, w101655 p = rename Subtype.val p := fun p => rfl
  set w728383 := P.map w101655 with w317391
  have w257325 : ∀ n, w728383.coeff n = rename Subtype.val (P.coeff n) := fun n => by
    rw [w317391, Polynomial.coeff_map]; rfl
  have w209033 : w728383.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective w461186 P
  set f := (finSuccEquiv ℤ 10).symm w728383 with w388461
  set w661563 := (finSuccEquiv ℤ 10).symm (χ.map w101655) with w635348
  have hff : finSuccEquiv ℤ 10 f = w728383 := AlgEquiv.apply_symm_apply _ _
  have w502108 : finSuccEquiv ℤ 10 w661563 = χ.map w101655 := AlgEquiv.apply_symm_apply _ _
  have hdvd : f ∣ w661563 := map_dvd (finSuccEquiv ℤ 10).symm (Polynomial.map_dvd w101655 w980019)
  have w045800 : w661563 ≠ 0 := by
    intro h
    apply w549795
    apply Polynomial.map_injective w101655 w461186
    rw [Polynomial.map_zero, ← w502108, h, map_zero]
  have w282492 : ∀ n, (χ.map w101655).coeff n =
      if h : n ≤ w957363 δ then b ⟨w957363 δ - n, by omega⟩ else 0 := by
    intro n
    rw [Polynomial.coeff_map, w414291]
    simp only [B']
    split_ifs with h
    · rw [hρ, hb']
    · exact map_zero w101655
  have w990400 : w661563.totalDegree ≤ δ ^ 43 := by
    apply w616130 w661563
    intro i hi
    rw [w502108, w282492] at hi ⊢
    split_ifs at hi ⊢ with h
    · have := (hb ⟨w957363 δ - i, by omega⟩).2.1
      have := w017423 δ hδ
      omega
    · exact absurd rfl hi
  have w816346 := w733392.G.w128278 (δ ^ 43) f w661563 w045800 hdvd w990400
  have w682721 : ∀ n, w061632 ((χ.map w101655).coeff n) ≤
      (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * w198710 z δ (3 * δ ^ 28 + 1) (δ ^ 31) := by
    intro n
    rw [w282492]
    split_ifs with h
    · refine (w688772 _ _ (hb _).2.2).trans (Nat.mul_le_mul_right _ ?_)
      exact w797177 _ _ (hb _).2.1
    · simp [w061632]
  have w672815 : (χ.map w101655).natDegree ≤ w957363 δ := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [w282492, dif_neg (by omega)]
  have w340395 : w061632 w661563 ≤ (w957363 δ + 1) *
      ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * w198710 z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
    rw [w108365 w661563, w502108]
    calc _ ≤ ∑ _n ∈ Finset.range ((χ.map w101655).natDegree + 1),
          (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * w198710 z δ (3 * δ ^ 28 + 1) (δ ^ 31) :=
          Finset.sum_le_sum fun n _ => w682721 n
      _ = ((χ.map w101655).natDegree + 1) *
          ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * w198710 z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have w029106 : f ≠ 0 := fun h => w045800 (by obtain ⟨g, hg⟩ := hdvd; rw [hg, h, zero_mul])
  have w167460 : f.totalDegree ≤ δ ^ 43 := by
    obtain ⟨g, hg⟩ := hdvd
    have hg0 : g ≠ 0 := fun h => w045800 (by rw [hg, h, mul_zero])
    have := totalDegree_mul_of_isDomain w029106 hg0
    rw [← hg] at this
    omega
  obtain ⟨w018519, w812651⟩ := exists_rename_eq_of_vars_subset_range w314287 (Subtype.val : w734571 z → Fin 10)
    Subtype.val_injective (by
      intro j hj
      have h1 := w687556.1.1 hj
      simp only [v746011, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact ⟨⟨j, by have : j.val ≤ w.val := h1; omega⟩, rfl⟩)
  have hN' : ∀ (v : AddValuation w871030 (WithTop ℤ)) (π : w871030),
      w733392.G.w932045 (κ := w943568 z η) (η w) v π → 0 < v (w250660 z η w018519) → 0 ≤ v (w916375 / w340883) := by
    intro v π hvp hpos
    have e : w250660 z η w018519 = aeval η w314287 := by rw [← w812651, w250660, aeval_rename]; rfl
    rw [e] at hpos
    exact w633505 v w916375 w340883 w573381 (w107972 v π hvp hpos)
  have hcop := w830424 z η w hw hAI hfin P hPirr w686147 (w916375 / w340883) w610328 w018519 hN'
  refine ⟨w728383, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i hi
    rw [w257325] at hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hi)
    simp [w515026, j.2]
  · intro n hn
    by_cases hc0 : w728383.coeff n = 0
    · rw [hc0, totalDegree_zero, zero_add]
      have h1 : w728383.natDegree ≤ f.totalDegree := by
        rw [← hff, natDegree_finSuccEquiv]; exact degreeOf_le_totalDegree f 0
      omega
    · have := totalDegree_coeff_finSuccEquiv_add_le f n (by rw [hff]; exact hc0)
      rw [hff] at this
      omega
  · rw [← hff, ← w108365 f]
    refine w816346.trans ((Nat.mul_le_mul_left _ w340395).trans (w958226 δ z hδ hz))
  · unfold w853463
    rw [w209033]
    have h1 : w340883 ^ P.natDegree * (P.map (w250660 z η).toRingHom).eval (w916375 / w340883) =
        ∑ n ∈ Finset.range (P.natDegree + 1),
          ev η (w728383.coeff n) * w916375 ^ n * w340883 ^ (P.natDegree - n) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [w739992 _ w916375 w340883 w573381 n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)), w257325]
      congr 2
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w250660, aeval_rename]
      rfl
    rw [← h1, w610328, mul_zero]
  · rw [← w812651, w317391, Polynomial.leadingCoeff_map_of_injective w461186]
    exact hcop

end w733392.X
