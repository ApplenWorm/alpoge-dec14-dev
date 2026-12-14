module
public import P.M37235
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

noncomputable section
namespace w387988.w430892

open Polynomial IntermediateField w439130.V.w618655
open scoped Matrix Nat

namespace w463636

variable {E : Type} [Field E]

theorem w532257 [CharZero E] {h : E[X]} (hh : h ≠ 0) {i : ℕ} (hi : i ≠ 0) {x : E}
    (hx : x ≠ 0) : rootMultiplicity x (h.comp (X ^ i)) ≤ rootMultiplicity (x ^ i) h := by
  obtain ⟨r, hr, w392499⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h hh (x ^ i)
  set a := rootMultiplicity (x ^ i) h
  have w432456 : ¬ (r.comp (X ^ i)).IsRoot x := by
    rw [IsRoot, eval_comp, eval_pow, eval_X]
    exact fun h0 => w392499 (dvd_iff_isRoot.2 h0)
  have hp0 : (X ^ i - C (x ^ i) : E[X]) ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hi) _
  have hsep : Separable (X ^ i - C (x ^ i) : E[X]) :=
    separable_X_pow_sub_C _ (by exact_mod_cast hi) (pow_ne_zero _ hx)
  have hr0 : r.comp (X ^ i) ≠ 0 := fun h0 => w432456 (by rw [h0]; simp)
  have hcomp : h.comp (X ^ i) = (X ^ i - C (x ^ i)) ^ a * r.comp (X ^ i) := by
    conv_lhs => rw [hr]
    rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp]
  have key : ∀ b : ℕ, rootMultiplicity x ((X ^ i - C (x ^ i)) ^ b) ≤ b := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp0) hp0)]
      have := rootMultiplicity_le_one_of_separable hsep x
      omega
  rw [hcomp, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp0) hr0), rootMultiplicity_eq_zero w432456, add_zero]
  exact key a

theorem w741680 [IsAlgClosed E] [CharZero E] {m : E[X]} (hm : m.Monic) {i : ℕ}
    (hi : i ≠ 0) (h0 : ∀ x ∈ m.roots, x ≠ 0)
    (hinj : ∀ x ∈ m.roots, ∀ y ∈ m.roots, x ^ i = y ^ i → x = y) :
    ∃ p : E[X], m ∣ p.comp (X ^ i) - X := by
  classical
  let pb := AdjoinRoot.powerBasis' hm
  have : Module.Finite E (AdjoinRoot m) := pb.finite
  set y : AdjoinRoot m := AdjoinRoot.root m ^ i
  have hy : IsIntegral E y := IsIntegral.of_finite E y
  set h := minpoly E y
  have hh : h ≠ 0 := minpoly.ne_zero hy
  have hdvd : m ∣ h.comp (X ^ i) := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_comp, map_pow, aeval_X]
    exact minpoly.aeval E y
  have hc : h.comp (X ^ i) ≠ 0 := by
    rw [Ne, comp_eq_zero_iff]
    rintro (h1 | ⟨-, h2⟩)
    · exact hh h1
    · have := congrArg natDegree h2
      rw [natDegree_X_pow, natDegree_C] at this
      exact hi this
  have w795580 : m.natDegree ≤ h.natDegree := by
    rw [← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.card_map (· ^ i)]
    refine le_trans (Multiset.card_le_card ?_) (card_roots' h)
    rw [Multiset.le_iff_count]
    intro ν
    by_cases hν : ∃ x ∈ m.roots, x ^ i = ν
    · obtain ⟨x, hx, rfl⟩ := hν
      rw [Multiset.count_map_eq_count _ _ (fun a ha b hb hab => hinj a ha b hb hab) x hx, count_roots, count_roots]
      have h1 := Multiset.le_iff_count.1 (roots.le_of_dvd hc hdvd) x
      rw [count_roots, count_roots] at h1
      exact h1.trans (w532257 hh hi (h0 x hx))
    · rw [Multiset.count_eq_zero.2]
      · exact Nat.zero_le _
      · intro hmem
        obtain ⟨x, hx, hx'⟩ := Multiset.mem_map.1 hmem
        exact hν ⟨x, hx, hx'⟩
  have htop : Algebra.adjoin E {y} = ⊤ := by
    let w750639 := Algebra.adjoin.powerBasis hy
    apply Subalgebra.toSubmodule_injective
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    have e1 : Module.finrank E (Algebra.adjoin E {y}) = h.natDegree := w750639.finrank
    have e2 : Module.finrank E (AdjoinRoot m) = m.natDegree := pb.finrank
    rw [Subalgebra.finrank_toSubmodule, e1, e2]
    exact w795580
  have hr : AdjoinRoot.root m ∈ Algebra.adjoin E {y} := htop ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
  obtain ⟨p, hp⟩ := hr
  refine ⟨p, ?_⟩
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, map_sub, aeval_comp, map_pow, aeval_X, sub_eq_zero]
  exact hp

theorem w444208 {R : Type} [Ring R] [Algebra E R] [FiniteDimensional E R] {a : R}
    (ha : IsUnit a) {x : E} (hx : (minpoly E a).IsRoot x) : x ≠ 0 := by
  rintro rfl
  have hint : IsIntegral E a := IsIntegral.of_finite E a
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hx
  have h1 : aeval a q = 0 := by
    have := minpoly.aeval E a
    rw [hq, map_mul, map_sub, aeval_X, aeval_C, map_zero, sub_zero] at this
    exact ha.mul_right_eq_zero.1 this
  have w190203 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact minpoly.ne_zero hint hq
  have := natDegree_le_of_dvd (minpoly.dvd E a h1) w190203
  rw [hq, natDegree_mul (X_sub_C_ne_zero 0) w190203, natDegree_X_sub_C] at this
  omega

theorem w643104 {k M : ℕ} (hk : k ≠ 0) (hM : 2 * φ k ≤ M) : k ∣ M ! := by
  rw [← Nat.factorization_le_iff_dvd hk (Nat.factorial_ne_zero M)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨b, hb⟩ | hb : (∃ b, k.factorization p = b + 1) ∨ k.factorization p = 0 := by
    rcases Nat.eq_zero_or_pos (k.factorization p) with h | h
    · exact Or.inr h
    · exact Or.inl ⟨k.factorization p - 1, by omega⟩
  swap
  · rw [hb]; exact Nat.zero_le _
  rw [hb, ← hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero M)]
  refine Nat.dvd_factorial (pow_pos hp.pos _) ?_
  have h1 : φ (p ^ (b + 1)) ∣ φ k := Nat.totient_dvd_of_dvd (hb ▸ Nat.ordProj_dvd k p)
  have h2 : φ (p ^ (b + 1)) ≤ φ k := Nat.le_of_dvd (Nat.totient_pos.2 (Nat.pos_of_ne_zero hk)) h1
  rw [Nat.totient_prime_pow_succ hp] at h2
  have h3 : p ^ (b + 1) ≤ 2 * (p ^ b * (p - 1)) := by
    have hp2 := hp.two_le
    have hle : p ≤ 2 * (p - 1) := by omega
    calc p ^ (b + 1) = p ^ b * p := pow_succ p b
      _ ≤ p ^ b * (2 * (p - 1)) := Nat.mul_le_mul_left _ hle
      _ = 2 * (p ^ b * (p - 1)) := by ring
  omega

variable {n : Type} [Fintype n] [DecidableEq n]

theorem w156279 [CharZero E] {A : Matrix n n ℚ} {x : E}
    (hx : x ∈ (minpoly E (A.map (algebraMap ℚ E))).roots) :
    IsIntegral ℚ x ∧ (minpoly ℚ x).natDegree ≤ Fintype.card n := by
  have hint : IsIntegral E (A.map (algebraMap ℚ E)) := IsIntegral.of_finite E _
  have w432456 := (mem_roots (minpoly.ne_zero hint)).1 hx
  have hd : minpoly E (A.map (algebraMap ℚ E)) ∣ A.charpoly.map (algebraMap ℚ E) := by
    rw [← Matrix.charpoly_map]
    exact Matrix.minpoly_dvd_charpoly _
  obtain ⟨c, hc⟩ := hd
  have h0 : aeval x A.charpoly = 0 := by
    rw [aeval_def, ← eval_map, hc, eval_mul, w432456.eq_zero, zero_mul]
  have hi : IsIntegral ℚ x := ⟨A.charpoly, A.charpoly_monic, h0⟩
  refine ⟨hi, ?_⟩
  calc (minpoly ℚ x).natDegree ≤ A.charpoly.natDegree :=
        natDegree_le_of_dvd (minpoly.dvd ℚ x h0) A.charpoly_monic.ne_zero
    _ = Fintype.card n := A.charpoly_natDegree_eq_dim

theorem w619970 [CharZero E] {x y : E} {N : ℕ} (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y)
    (w254376 : (minpoly ℚ x).natDegree ≤ N) (w328037 : (minpoly ℚ y).natDegree ≤ N) :
    (minpoly ℚ (x / y)).natDegree ≤ N * N := by
  have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
  have : FiniteDimensional ℚ ℚ⟮y⟯ := adjoin.finiteDimensional hy
  have hmem : x / y ∈ ℚ⟮x⟯ ⊔ ℚ⟮y⟯ :=
    div_mem (le_sup_left (a := ℚ⟮x⟯) (mem_adjoin_simple_self ℚ x))
      (le_sup_right (b := ℚ⟮y⟯) (mem_adjoin_simple_self ℚ y))
  have h1 := minpoly.natDegree_le (A := ℚ) (⟨x / y, hmem⟩ : ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯))
  rw [IntermediateField.minpoly_eq] at h1
  calc _ ≤ _ := h1
    _ ≤ Module.finrank ℚ ℚ⟮x⟯ * Module.finrank ℚ ℚ⟮y⟯ := finrank_sup_le _ _
    _ ≤ N * N := by
      rw [adjoin.finrank hx, adjoin.finrank hy]
      exact Nat.mul_le_mul w254376 w328037

theorem w070634 [CharZero E] {A : Matrix n n ℚ} {M : ℕ}
    (hM : 2 * (Fintype.card n * Fintype.card n) ≤ M) {x y : E}
    (hx : x ∈ (minpoly E (A.map (algebraMap ℚ E))).roots) (hy : y ∈ (minpoly E (A.map (algebraMap ℚ E))).roots)
    {k : ℕ} (hk : k ≠ 0) (h : (x / y) ^ k = 1) : (x / y) ^ M ! = 1 := by
  obtain ⟨hxi, w254376⟩ := w156279 hx
  obtain ⟨hyi, w328037⟩ := w156279 hy
  have hD := w619970 hxi hyi w254376 w328037
  have hfin : IsOfFinOrder (x / y) := isOfFinOrder_iff_pow_eq_one.2 ⟨k, Nat.pos_of_ne_zero hk, h⟩
  have hpos := hfin.orderOf_pos
  have w446516 : φ (orderOf (x / y)) ≤ Fintype.card n * Fintype.card n := by
    rw [← natDegree_cyclotomic (orderOf (x / y)) ℚ, cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf _) hpos]
    exact hD
  exact orderOf_dvd_iff_pow_eq_one.1 (w643104 hpos.ne' (by omega))

theorem w452077 (B : Matrix n n E) (T : Submodule E (n → E)) (hT : ∀ v ∈ T, B *ᵥ v ∈ T) (k : ℕ) :
    ∀ v ∈ T, (B ^ k) *ᵥ v ∈ T := by
  induction k with
  | zero => intro v w573381; rwa [pow_zero, Matrix.one_mulVec]
  | succ k ih => intro v w573381; rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hT _ (ih v w573381)

theorem w882901 (B : Matrix n n E) (T : Submodule E (n → E)) (hT : ∀ v ∈ T, B *ᵥ v ∈ T)
    (p : E[X]) : ∀ v ∈ T, (aeval B p) *ᵥ v ∈ T := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => intro v w573381; rw [map_add, Matrix.add_mulVec]; exact T.add_mem (hp v w573381) (hq v w573381)
  | monomial k a =>
    intro v w573381
    rw [aeval_monomial, ← Algebra.smul_def, Matrix.smul_mulVec]
    exact T.smul_mem _ (w452077 B T hT k v w573381)

omit [DecidableEq n] in
theorem w079188 (s : E ≃+* E) (N : Matrix n n ℚ) [CharZero E] (x : n → E) :
    (fun p => s ((N.map (algebraMap ℚ E) *ᵥ x) p)) = N.map (algebraMap ℚ E) *ᵥ fun p => s (x p) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
  have hs : ∀ c : ℚ, s (algebraMap ℚ E c) = algebraMap ℚ E c := fun c =>
    RingHom.congr_fun (RingHom.ext_rat ((s : E →+* E).comp (algebraMap ℚ E)) (algebraMap ℚ E)) c
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hs]

theorem w100389 (s : E ≃+* E) {a : E} (ha : s a = a) (c : ℕ) : (s ^ c) a = a := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [pow_succ']
    change s ((s ^ c) a) = a
    rw [ih, ha]

theorem w859962 [CharZero E] (s : E ≃+* E) (A : Matrix n n ℚ) (T : Submodule E (n → E))
    (hT : ∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)) *ᵥ u) (t : ℕ) :
    ∀ v ∈ T, ∃ u ∈ T, (fun i => (s ^ t) (v i)) = A.map (algebraMap ℚ E) ^ t *ᵥ u := by
  induction t with
  | zero => intro v w573381; exact ⟨v, w573381, by rw [pow_zero, pow_zero, Matrix.one_mulVec]; rfl⟩
  | succ t ih =>
    intro v w573381
    obtain ⟨u, hu, hvu⟩ := ih v w573381
    obtain ⟨u', hu', w905690⟩ := hT u hu
    refine ⟨u', hu', ?_⟩
    have w552858 : A.map (algebraMap ℚ E) ^ t = (A ^ t).map (algebraMap ℚ E) :=
      (map_pow (algebraMap ℚ E).mapMatrix A t).symm
    have e : (fun i => (s ^ (t + 1)) (v i)) = fun i => s ((A.map (algebraMap ℚ E) ^ t *ᵥ u) i) := by
      funext i
      rw [pow_succ']
      change s ((s ^ t) (v i)) = s ((A.map (algebraMap ℚ E) ^ t *ᵥ u) i)
      rw [← congrFun hvu i]
    rw [e, w552858, w079188 s (A ^ t) u, w905690, ← w552858, Matrix.mulVec_mulVec, ← pow_succ]

theorem w963991 [CharZero E] (s : E ≃+* E) (hs : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a)
    (A : Matrix n n ℚ) (T : Submodule E (n → E))
    (hT : ∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)) *ᵥ u) :
    ∃ r : ℕ, r ≠ 0 ∧ ∀ v ∈ T, (A.map (algebraMap ℚ E)) ^ r *ᵥ v ∈ T := by
  classical
  set A' := A.map (algebraMap ℚ E)
  obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional T).2 inferInstance
  let w443008 : E → ℕ := fun a => Classical.choose (hs a)
  have hper : ∀ a, w443008 a ≠ 0 ∧ (s ^ w443008 a) a = a := fun a => Classical.choose_spec (hs a)
  set r := ∏ v ∈ S, ∏ i, w443008 (v i)
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 fun i _ => (hper _).1
  have hfix : ∀ v ∈ S, ∀ i, (s ^ r) (v i) = v i := by
    intro v w573381 i
    obtain ⟨c, hc⟩ : w443008 (v i) ∣ r :=
      (Finset.dvd_prod_of_mem (fun i => w443008 (v i)) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun v : n → E => ∏ i, w443008 (v i)) w573381)
    rw [hc, pow_mul]
    exact w100389 _ (hper _).2 c
  refine ⟨r, hr, ?_⟩
  have hle : T ≤ T.map (Matrix.mulVecLin (A' ^ r)) := by
    rw [← hS, Submodule.span_le]
    intro v w573381
    have w674706 : v ∈ T := hS ▸ Submodule.subset_span w573381
    obtain ⟨u, hu, hvu⟩ := w859962 s A T hT r v w674706
    refine ⟨u, hS ▸ hu, ?_⟩
    rw [Matrix.mulVecLin_apply, ← hvu]
    funext i
    exact hfix v w573381 i
  have heq := Submodule.eq_of_le_of_finrank_le hle (Submodule.finrank_map_le _ _)
  intro v w573381
  rw [heq]
  exact ⟨v, w573381, rfl⟩

theorem w443443 [IsAlgClosed E] [CharZero E] (s : E ≃+* E)
    (hs : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) (A : Matrix n n ℚ) (hA : IsUnit A) {j : ℕ} (hj : j ≠ 0)
    (w432456 : ∀ x ∈ (minpoly E (A.map (algebraMap ℚ E))).roots, ∀ y ∈ (minpoly E (A.map (algebraMap ℚ E))).roots,
      ∀ k : ℕ, k ≠ 0 → (x / y) ^ k = 1 → (x / y) ^ j = 1)
    (T : Submodule E (n → E)) (hT : ∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)) *ᵥ u) :
    ∀ v ∈ T, A.map (algebraMap ℚ E) ^ j *ᵥ v ∈ T := by
  classical
  set A' := A.map (algebraMap ℚ E)
  have hA' : IsUnit A' := hA.map (algebraMap ℚ E).mapMatrix
  set M := (minpoly E A').roots
  have w646646 : ∀ x ∈ M, x ≠ 0 := fun x hx =>
    w444208 hA' ((mem_roots (minpoly.ne_zero (IsIntegral.of_finite E A'))).1 hx)
  obtain ⟨r, hr, w351038⟩ := w963991 s hs A T hT
  set m : E[X] := ((M.map (· ^ j)).map fun a => X - C a).prod
  have w295639 : m.Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hroots : m.roots = M.map (· ^ j) := roots_multiset_prod_X_sub_C _
  have w629422 : aeval (A' ^ j) m = 0 := by
    have hsplit : (M.map fun a => X - C a).prod = minpoly E A' :=
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq (minpoly.monic (IsIntegral.of_finite E A'))
        IsAlgClosed.card_roots_eq_natDegree
    have hdvd : minpoly E A' ∣ m.comp (X ^ j) := by
      rw [← hsplit, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
      refine Multiset.prod_dvd_prod_of_dvd _ _ fun a _ => ?_
      simp only [Function.comp_apply, sub_comp, X_comp, C_comp]
      rw [C_pow]
      exact sub_dvd_pow_sub_pow X (C a) j
    obtain ⟨c, hc⟩ := hdvd
    rw [show A' ^ j = aeval A' (X ^ j : E[X]) by rw [map_pow, aeval_X], ← aeval_comp, hc, map_mul,
      minpoly.aeval, zero_mul]
  have h0 : ∀ x ∈ m.roots, x ≠ 0 := by
    intro x hx
    rw [hroots] at hx
    obtain ⟨w253539, hy0, rfl⟩ := Multiset.mem_map.1 hx
    exact pow_ne_zero _ (w646646 w253539 hy0)
  have hinj : ∀ x ∈ m.roots, ∀ y ∈ m.roots, x ^ r = y ^ r → x = y := by
    intro x hx y hy hxy
    rw [hroots] at hx hy
    obtain ⟨x0, hx0, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨w253539, hy0, rfl⟩ := Multiset.mem_map.1 hy
    have w694920 := w646646 w253539 hy0
    have hk : (x0 / w253539) ^ (j * r) = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ w694920), pow_mul, pow_mul]
      exact hxy
    have := w432456 x0 hx0 w253539 hy0 (j * r) (mul_ne_zero hj hr) hk
    rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ w694920)] at this
  obtain ⟨p, hp⟩ := w741680 w295639 hr h0 hinj
  have w386718 : aeval ((A' ^ j) ^ r) p = A' ^ j := by
    obtain ⟨c, hc⟩ := hp
    have := congrArg (aeval (A' ^ j)) hc
    rw [map_mul, w629422, zero_mul, map_sub, aeval_comp, map_pow, aeval_X, sub_eq_zero] at this
    exact this
  have w703352 : ∀ v ∈ T, (A' ^ j) ^ r *ᵥ v ∈ T := by
    intro v w573381
    rw [← pow_mul, mul_comm, pow_mul]
    exact w452077 _ T w351038 j v w573381
  intro v w573381
  rw [← w386718]
  exact w882901 _ T w703352 p v w573381

theorem w220867 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (N : ℕ) : 2 * (N * N) ≤ G' N := by
  have w759487 : ∀ m x, x ≤ G^[m] x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact (ih x).trans ((Nat.le_self_pow (by omega) _).trans (w513829.1.2 _) |>.trans' (by omega))
  have hpos : 1 ≤ G^[99] N := by
    rw [Function.iterate_succ_apply']
    exact (Nat.one_le_pow _ _ (by omega)).trans (w513829.1.2 _)
  obtain ⟨m, hm⟩ : ∃ m, G^[99] N = m + 1 := ⟨G^[99] N - 1, by omega⟩
  have w723954 : G N ≤ G' N := by
    have h := w513829.2 N
    rw [Function.iterate_one, w126701, hm, Function.iterate_succ_apply] at h
    exact (w759487 m (G N)).trans h
  have hsq : 2 * (N * N) ≤ (N + 2) ^ (N + 2) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact Nat.zero_le _
    · calc 2 * (N * N) ≤ (N + 2) ^ 3 := by nlinarith
        _ ≤ (N + 2) ^ (N + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact hsq.trans ((w513829.1.2 N).trans w723954)

end w463636

open w463636 in
theorem w353194 : w463636 := by
  intro G G' w513829 E _ _ _ s hs n _ _ A hA T hT v w573381
  obtain ⟨u, hu, hvu⟩ := w859962 s A T hT (G' (Fintype.card n))! v w573381
  rw [hvu]
  refine w443443 s hs A hA (Nat.factorial_ne_zero _) (fun x hx y hy k hk h => ?_) T hT u hu
  exact w070634 (w220867 w513829 _) hx hy hk h

end w387988.w430892
