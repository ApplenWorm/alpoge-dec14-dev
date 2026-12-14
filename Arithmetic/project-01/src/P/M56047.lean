module
public import P.M43270

@[expose] public section

noncomputable section
namespace w439130.w966260.w451509
open w439130.w966260.Core w439130.w966260.w930355 Polynomial IntermediateField Module

namespace w121249

theorem w496787 (k b : ℕ) : w247342 (k + 1) b = 2 ^ w247342 k b := by
  rw [w247342, w247342, Function.iterate_succ_apply']

theorem w101752 (b : ℕ) : w247342 0 b = b + 1 := rfl

theorem w932405 (k : ℕ) : Monotone (w247342 k) := fun a c h =>
  (Monotone.iterate (fun x y hxy => Nat.pow_le_pow_right (by norm_num) hxy) k) (Nat.succ_le_succ h)

theorem w099196 (b : ℕ) : 4 * (b + 1) ^ 2 ≤ w247342 2 b := by
  have h1 : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have h2 : 2 * (b + 1) ≤ 2 ^ (b + 1) := by rw [pow_succ]; omega
  have h3 : 2 ^ (2 * (b + 1)) ≤ w247342 2 b := by
    rw [w496787, w496787, w101752]; exact Nat.pow_le_pow_right (by norm_num) h2
  have h4 : 2 ^ (2 * (b + 1)) = 4 * (2 ^ b) ^ 2 := by ring
  rw [h4] at h3
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)).trans h3

theorem w668989 (b : ℕ) : b ^ ((2 * b + 1) * (b + 1)) ≤ w247342 4 b := by
  set e := (2 * b + 1) * (b + 1)
  have h0 : b + e ≤ w247342 2 b := le_trans (by simp only [e]; nlinarith) (w099196 b)
  have h1 : b * e ≤ w247342 3 b := by
    rw [w496787]
    calc b * e ≤ 2 ^ b * 2 ^ e := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2 ^ (b + e) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h0
  rw [w496787]
  calc b ^ e ≤ (2 ^ b) ^ e := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (b * e) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h1

theorem w301175 {x b : ℕ} (h : x ≤ w247342 4 b) : x ≤ w247342 5 b - 1 := by
  have : w247342 4 b < w247342 5 b := by rw [w496787]; exact Nat.lt_two_pow_self
  omega

theorem w075373 (b : ℕ) : w315411 (w247342 5 b - 1) = w419404 b := by
  have : 0 < w247342 5 b := by rw [w496787]; positivity
  rw [w315411, w419404, show w247342 3 (w247342 5 b - 1) = (fun x => 2 ^ x)^[3] (w247342 5 b) by
    rw [w247342, Nat.sub_add_cancel this], w247342, w247342, ← Function.iterate_add_apply]

theorem w983409 {K L : Type*} [Field K] [Field L] [Algebra K L] (s : Finset L)
    (hs : ∀ x ∈ s, IsIntegral K x) :
    finrank K (adjoin K (s : Set L)) ≤ ∏ x ∈ s, (minpoly K x).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, adjoin_union, Finset.prod_insert ha]
    refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (adjoin.finrank (hs a (by simp))).le ?_)
    exact ih fun x hx => hs x (by simp [hx])

theorem w372673 {K L : Type*} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
    [FiniteDimensional K E] {x : L} {p : E[X]} (hp : p ≠ 0) (hx : aeval x p = 0) :
    (minpoly K x).natDegree ≤ finrank K E * p.natDegree := by
  by_cases hxK : IsIntegral K x
  swap
  · simp [minpoly.eq_zero hxK]
  have hxE : IsIntegral E x := IsAlgebraic.isIntegral ⟨p, hp, hx⟩
  have : FiniteDimensional E E⟮x⟯ := adjoin.finiteDimensional hxE
  have : FiniteDimensional K E⟮x⟯ := FiniteDimensional.trans K E E⟮x⟯
  have : FiniteDimensional K (E⟮x⟯.restrictScalars K) := ‹FiniteDimensional K E⟮x⟯›
  have : Module.Free E E⟮x⟯ := Module.Free.of_divisionRing _ _
  have hle : K⟮x⟯ ≤ E⟮x⟯.restrictScalars K := adjoin_simple_le_iff.2 (mem_adjoin_simple_self E x)
  rw [← adjoin.finrank hxK]
  calc finrank K K⟮x⟯ ≤ finrank K (E⟮x⟯.restrictScalars K) := finrank_le_of_le_right hle
    _ = finrank K E * finrank E E⟮x⟯ := (Module.finrank_mul_finrank K E E⟮x⟯).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [adjoin.finrank hxE]; exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E x hp hx))

theorem w271719 {F : Type} [Field F] [NumberField F] (x₀ : F) {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) :
    (Algebra.lmul ℚ F x₀).charpoly.map (algebraMap ℚ ℂ) = ∏ i, (X - C (σ i x₀)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun q : ℚ => (q : ℂ)) Rat.cast_injective
  intro q
  have hq : (q : ℂ) = algebraMap ℚ ℂ q := by simp
  have hl : algebraMap ℚ (Module.End ℚ F) q - Algebra.lmul ℚ F x₀ = Algebra.lmul ℚ F (algebraMap ℚ F q - x₀) := by
    rw [map_sub, AlgHom.commutes]
  show eval _ _ = eval _ _
  rw [eval_map, hq, eval₂_at_apply, LinearMap.eval_charpoly, hl, ← Algebra.norm_apply,
    Algebra.norm_eq_prod_embeddings ℚ ℂ, ← Equiv.prod_comp σ, eval_prod]
  simp

theorem w710711 (k x : ℕ) : x ≤ w247342 k x := by
  induction k with
  | zero => rw [w101752]; omega
  | succ k ih => rw [w496787]; exact ih.trans Nat.lt_two_pow_self.le

theorem w760070 {R : Type*} [Semiring R] (d : ℕ) (c : ℕ → R) (k : ℕ) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).coeff k = (if k = d then 1 else 0) + (if k < d then c k else 0) := by
  simp [coeff_X_pow]

theorem w330478 {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ) (c : ℕ → R) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).Monic := by
  apply monic_X_pow_add
  rw [← Fin.sum_univ_eq_sum_range (fun l => C (c l) * X ^ l)]
  exact degree_sum_fin_lt _

theorem w357377 {K : Type*} [Field K] [Infinite K] {d : ℕ} {g : K} (hg : g ≠ 0) (z : Fin d → K) (a : ℕ → K)
    (h : ∏ i, (X - C (z i)) = X ^ d + ∑ l ∈ Finset.range d, C (a l) * X ^ l) :
    ∏ i, (X - C (g * z i)) = X ^ d + ∑ l ∈ Finset.range d, C (g ^ (d - l) * a l) * X ^ l := by
  apply Polynomial.funext
  intro u
  have hu := congrArg (eval (u / g)) h
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_add, eval_pow, eval_finsetSum, eval_mul] at hu ⊢
  have e1 : ∏ i, (u - g * z i) = g ^ d * ∏ i, (u / g - z i) := by
    rw [show g ^ d = ∏ _i : Fin d, g by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp
  rw [e1, hu, mul_add, Finset.mul_sum, ← mul_pow, mul_div_cancel₀ _ hg]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [show g ^ d = g ^ (d - l) * g ^ l by rw [← pow_add, Nat.sub_add_cancel hl.le], div_pow]
  field_simp

section House
variable {X : ℕ} (w928473 : w287648) (hX : 2 ≤ X)
include w928473 hX

theorem w622312 {s a b : ℕ} {y : w658516 s} (h : v489348 X a y) (hab : a ≤ b) : v489348 X b y :=
  (w928473 s X a b y 0 hX).1 h hab

theorem w752378 {s a b : ℕ} {y y' : w658516 s} (h : v489348 X a y) (h' : v489348 X b y') :
    v489348 X (max a b + 1) (y + y') :=
  (w928473 s X a b y y' hX).2.2.1 h h'

theorem w266276 {s a b : ℕ} {y y' : w658516 s} (h : v489348 X a y) (h' : v489348 X b y') : v489348 X (a + b) (y * y') :=
  (w928473 s X a b y y' hX).2.2.2.1 h h'

theorem v555593 {s b : ℕ} (n : ℤ) (hn : n.natAbs ≤ X ^ b) : v489348 X b (n : w658516 s) := by
  have hS : v721114 X b (MvPolynomial.C n : w222586 s) := by
    classical
    refine ⟨(MvPolynomial.totalDegree_C n).le.trans (Nat.zero_le _), ?_⟩
    by_cases h0 : n = 0
    · simp [w526300, h0]
    · rw [w526300, MvPolynomial.support_C]
      simp only [h0, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_C]
      exact hn
  simpa using (w928473 s X 0 b 0 0 hX).2.2.2.2.1 _ hS

theorem w202569 {s : ℕ} (j : Fin s) : v489348 X 1 (v671116 (MvPolynomial.X j) : w658516 s) := by
  have hS : v721114 X 1 (MvPolynomial.X j : w222586 s) := by
    refine ⟨by simp, ?_⟩
    simp [w526300, MvPolynomial.support_X]
    omega
  exact (w928473 s X 0 1 0 0 hX).2.2.2.2.1 _ hS

theorem w785008 {s a : ℕ} {ι : Type*} (u : Finset ι) (f : ι → w658516 s) (h : ∀ k ∈ u, v489348 X a (f k)) :
    v489348 X (a + u.card) (∑ k ∈ u, f k) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using v555593 w928473 hX (s := s) (b := a) 0 (by simp)
  | insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine w622312 w928473 hX (w752378 w928473 hX (h i (by simp)) (ih fun k hk => h k (by simp [hk]))) ?_
    omega

end House

theorem w953751 (w333706 : w482196) {s : ℕ} (q : Polynomial (w658516 s)) (χ : w658516 s →+* ℂ) {c : ℂ}
    (hq : q.Monic) (hc : (q.map χ).IsRoot c) : ∃ y, q.IsRoot y ∧ χ y = c := by
  set l := ((q.map χ).roots).toList
  have hsplit : q.map χ = ∏ k : Fin l.length, (X - C l[k.1]) := by
    rw [Fin.prod_univ_fun_getElem l (fun z => X - C z), ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map χ) IsAlgClosed.card_roots_eq_natDegree).symm
  obtain ⟨y, hy, hyc⟩ := w333706 s l.length q χ (fun k => l[k.1]) hq hsplit
  have hmem : c ∈ l := by
    rw [Multiset.mem_toList, mem_roots (hq.map χ).ne_zero]; exact hc
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hmem
  refine ⟨y k, ?_, by rw [hyc]; exact hk⟩
  rw [hy, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

theorem w267231 (k j b : ℕ) : w247342 k b ≤ w247342 (k + j) b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (by rw [← add_assoc, w496787]; exact Nat.lt_two_pow_self.le)

theorem w469885 {s : ℕ} {n : ℤ} (hn : n ≠ 0) : (n : w384117 s) ≠ 0 := by
  have h : (n : w384117 s) = algebraMap (w932981 s) (w384117 s) (algebraMap (w222586 s) (w932981 s) (MvPolynomial.C n)) := by
    simp
  rw [h]
  refine (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective (w222586 s) (w932981 s))).2 ?_)
  exact (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin s) ℤ)).2 hn

theorem w812939 (b : ℕ) : b + 2 ≤ 4 * (b + 1) ^ 2 ∧ b * b + 3 * b + 3 ≤ 4 * (b + 1) ^ 2 :=
  ⟨by nlinarith, by nlinarith⟩

end w121249

open w121249

theorem w980606 : w547407 := by
  intro w095606 w928473 w921091 w333706 w895930 G _ w912953 N b s r d F _ _ x₀ S σ hfin hsr hd hX hdb
  classical
  have hb : 1 ≤ b := by omega
  set g₀ : ℤ := S.scale with hg₀
  have hg0 : g₀ ≠ 0 := S.w087159.1
  set w : Fin s ⊕ Fin r → ℚ := fun k => ∑ l, (S.left k l : ℚ) * w913974 d x₀ l with hw
  obtain ⟨χ, hχ⟩ := w095606 s (fun j => (S.v812463 j : ℂ))
  have w430986 : χ.comp v671116 = (algebraMap ℚ ℂ).comp (MvPolynomial.aeval S.v812463).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro j; simp [hχ]
  have hlift : ∀ i : Fin r, ∃ y : w658516 s, ((S.eqn i).map v671116).IsRoot y ∧
      χ y = algebraMap ℚ ℂ (g₀ * w (.inr i)) := by
    intro i
    refine w953751 w333706 _ χ ((S.w211844 i).1.map _) ?_
    have h0 := congrArg (algebraMap ℚ ℂ) (S.w211844 i).2.2
    rw [map_zero, hom_eval₂] at h0
    rw [Polynomial.map_map, w430986, IsRoot, eval_map]
    exact h0
  choose t' w954768 w371457 using hlift
  have w965979 : ∀ i, v489348 N (b + 1) (t' i) := fun i =>
    w921091 N b s _ _ hX ((S.w211844 i).1.map _)
      (fun k => by rw [coeff_map]; exact (w928473 s N 0 b 0 0 hX).2.2.2.2.1 _ ((S.w211844 i).2.1.2 k)) (w954768 i)
  set v : Fin s ⊕ Fin r → w658516 s := Sum.elim (fun j => (g₀ : w658516 s) * v671116 (MvPolynomial.X j)) t' with w573381
  have w094524 : ∀ k, χ (v k) = algebraMap ℚ ℂ (g₀ * w k) := by
    rintro (j | i)
    · simp [w573381, hχ, hw, v750023.v812463]
    · exact w371457 i
  have w323228 : ∀ k, v489348 N (b + 1) (v k) := by
    rintro (j | i)
    · simpa [w573381] using w266276 w928473 hX (v555593 w928473 hX (s := s) (b := b) g₀ S.w087159.2) (w202569 w928473 hX j)
    · exact w965979 i
  set A : Fin d → w658516 s := fun l => ∑ k, (S.right l k : w658516 s) * v k with hA
  have w436319 : ∀ l, χ (A l) = algebraMap ℚ ℂ (g₀ * w913974 d x₀ l) := by
    intro l
    have w615442 : ∀ m, ∑ k, (S.right l k : ℚ) * S.left k m = if l = m then 1 else 0 := by
      intro m
      have h := congrFun (congrFun S.inv.2.1 l) m
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have key : ∑ k, (S.right l k : ℚ) * (g₀ * w k) = g₀ * w913974 d x₀ l := by
      calc ∑ k, (S.right l k : ℚ) * (g₀ * w k) = ∑ k, ∑ m, (g₀ : ℚ) * ((S.right l k : ℚ) * S.left k m) * w913974 d x₀ m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [hw, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
        _ = ∑ m, (g₀ : ℚ) * (∑ k, (S.right l k : ℚ) * S.left k m) * w913974 d x₀ m := by
            rw [Finset.sum_comm]; simp only [Finset.mul_sum, Finset.sum_mul]
        _ = g₀ * w913974 d x₀ l := by simp [w615442]
    rw [← key]
    simp [hA, w094524]
  have w676316 : ∀ l, v489348 N (3 * b + 1) (A l) := by
    intro l
    have h := w785008 w928473 hX (a := b + (b + 1)) Finset.univ (fun k => (S.right l k : w658516 s) * v k) fun k _ =>
      w266276 w928473 hX (v555593 w928473 hX (s := s) (b := b) _ (S.inv.2.2.2 l k)) (w323228 k)
    refine w622312 w928473 hX h ?_
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  set cN : ℕ → w658516 s := fun l => if h : l < d then (g₀ : w658516 s) ^ (d - 1 - l) * A ⟨l, h⟩ else 0 with w133564
  set q : Polynomial (w658516 s) := X ^ d + ∑ l ∈ Finset.range d, C (cN l) * X ^ l with w603913
  have hq : q.Monic := w330478 d cN
  have w341933 : ∀ l, v489348 N (b * b + 3 * b + 1) (cN l) := by
    intro l
    by_cases hl : l < d
    · have w462571 : v489348 N (b * b) (((g₀ ^ (d - 1 - l) : ℤ)) : w658516 s) := by
        refine v555593 w928473 hX _ ?_
        rw [Int.natAbs_pow, pow_mul]
        exact (Nat.pow_le_pow_left S.w087159.2 _).trans
          (Nat.pow_le_pow_right (by positivity) (by omega))
      have h := w266276 w928473 hX w462571 (w676316 ⟨l, hl⟩)
      simp only [w133564, hl, ↓reduceDIte]
      push_cast at h
      exact w622312 w928473 hX h (by omega)
    · simp only [w133564, hl, ↓reduceDIte]
      simpa using v555593 w928473 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
  have w145081 : ∀ k, v489348 N (b * b + 3 * b + 2) (q.coeff k) := by
    intro k
    rw [w603913, w760070]
    have h1 : v489348 N (b * b + 3 * b + 1) (if k = d then (1 : w658516 s) else 0) := by
      split_ifs
      · simpa using v555593 w928473 hX (s := s) (b := b * b + 3 * b + 1) 1 (by simp; exact Nat.one_le_pow _ _ (by omega))
      · simpa using v555593 w928473 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    have h2 : v489348 N (b * b + 3 * b + 1) (if k < d then cN k else 0) := by
      split_ifs
      · exact w341933 k
      · simpa using v555593 w928473 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    simpa using w752378 w928473 hX h1 h2
  set P := (Algebra.lmul ℚ F x₀).charpoly with w481624
  have hPdeg : (P.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [(LinearMap.charpoly_monic _).natDegree_map, LinearMap.charpoly_natDegree, hfin]
  have w077374 : ∏ i, (X - C (σ i x₀)) = X ^ d + ∑ l ∈ Finset.range d, C (algebraMap ℚ ℂ (P.coeff l)) * X ^ l := by
    rw [← w271719 x₀ σ]
    conv_lhs => rw [((LinearMap.charpoly_monic _).map (algebraMap ℚ ℂ)).as_sum, hPdeg]
    simp only [coeff_map]
    rfl
  have w829437 : q.map χ = ∏ i, (X - C ((g₀ : ℂ) * σ i x₀)) := by
    rw [w357377 (Int.cast_ne_zero.2 hg0) _ _ w077374, w603913]
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul, map_C]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    congr 2
    simp only [w133564, hl, ↓reduceDIte, map_mul, map_pow, map_intCast, w436319]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    simp only [w913974, w481624]
    ring
  obtain ⟨y, w566506, w047063⟩ := w333706 s d q χ (fun i => (g₀ : ℂ) * σ i x₀) hq w829437
  have w378683 : ∀ i, q.IsRoot (y i) := fun i => by
    rw [w566506, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have w495122 : ∀ i, v489348 N (b * b + 3 * b + 3) (y i) := fun i => w921091 N _ s q (y i) hX hq w145081 (w378683 i)
  have hfac : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have hprim := Complex.isPrimitiveRoot_exp d.factorial hfac
  obtain ⟨ζ, w563269, w098454⟩ := w953751 w333706 (X ^ d.factorial - C (1 : w658516 s)) χ (monic_X_pow_sub_C _ hfac)
    (c := Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (by simp [hprim.pow_eq_one])
  have w527432 : ζ ^ d.factorial = 1 := by
    simpa [sub_eq_zero] using w563269
  have w051711 : v489348 N 2 ζ := by
    refine w921091 N 1 s _ ζ hX (monic_X_pow_sub_C _ hfac) (fun k => ?_) w563269
    rw [coeff_sub, sub_eq_add_neg]
    have h0 : ∀ p : Prop, [Decidable p] → v489348 N 0 (if p then (1 : w658516 s) else 0) := by
      intro p _
      split_ifs
      · simpa using v555593 w928473 hX (s := s) (b := 0) 1 (by simp)
      · simpa using v555593 w928473 hX (s := s) (b := 0) 0 (by simp)
    have h1 := w752378 w928473 hX (h0 (k = d.factorial)) ((w928473 s N 0 0 _ 0 hX).2.1 (h0 (k = 0)))
    rw [coeff_X_pow, coeff_C]
    simpa [eq_comm] using h1
  set K := w932981 s
  have hint : ∀ z : w658516 s, IsIntegral K (z : w384117 s) := fun z => z.2.tower_top
  set E := adjoin K ((Finset.univ.image fun i => (t' i : w384117 s) : Finset _) : Set (w384117 s)) with hE
  have hEfin : FiniteDimensional K E := finiteDimensional_adjoin fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact hint _
  have w194651 : ∀ i, (minpoly K (t' i : w384117 s)).natDegree ≤ b := by
    intro i
    have hm := (S.w211844 i).1.map (algebraMap (w222586 s) K)
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans
      (natDegree_map_le.trans (S.w211844 i).2.1.1)
    have h := w954768 i
    rw [IsRoot, eval_map_algebraMap] at h
    rw [aeval_map_algebraMap, show (t' i : w384117 s) = (w658516 s).val (t' i) from rfl, aeval_algHom_apply, h, map_zero]
  have w744559 : finrank K E ≤ b ^ b := by
    refine (w983409 _ fun x hx => ?_).trans ((Finset.prod_le_pow_card _ _ _ fun x hx => ?_).trans
      (Nat.pow_le_pow_right hb (Finset.card_image_le.trans (by simp; omega))))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact w194651 i
  set R : Subring (w658516 s) := E.toSubalgebra.toSubring.comap (w658516 s).val.toRingHom
  have w910205 : ∀ k, v k ∈ R := by
    rintro (j | i)
    · refine R.mul_mem (intCast_mem R _) ?_
      show ((v671116 (MvPolynomial.X j) : w658516 s) : w384117 s) ∈ E
      rw [show ((v671116 (MvPolynomial.X j) : w658516 s) : w384117 s) =
        algebraMap K (w384117 s) (algebraMap (w222586 s) K (MvPolynomial.X j)) from
        (IsScalarTower.algebraMap_apply (w222586 s) K (w384117 s) _)]
      exact E.algebraMap_mem _
    · show (t' i : w384117 s) ∈ E
      exact subset_adjoin K _ (by simp)
  have w497654 : ∀ l, cN l ∈ R := by
    intro l
    by_cases hl : l < d
    · simp only [w133564, hl, ↓reduceDIte, hA]
      exact R.mul_mem (R.pow_mem (intCast_mem R _) _) (R.sum_mem fun k _ => R.mul_mem (intCast_mem R _) (w910205 k))
    · simp only [w133564, hl, ↓reduceDIte]
      exact R.zero_mem
  have w079152 : ∀ i, (minpoly K (y i : w384117 s)).natDegree ≤ b ^ b * b := by
    intro i
    have hlifts : q.map (algebraMap (w658516 s) (w384117 s)) ∈ lifts (algebraMap E (w384117 s)) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map, w603913, w760070]
      have hmem : (if n = d then (1 : w658516 s) else 0) + (if n < d then cN n else 0) ∈ R := by
        refine R.add_mem ?_ ?_ <;> split_ifs
        exacts [R.one_mem, R.zero_mem, w497654 n, R.zero_mem]
      exact ⟨⟨_, hmem⟩, rfl⟩
    obtain ⟨p, w187270, hpdeg, w502760⟩ := lifts_and_natDegree_eq_and_monic hlifts (hq.map _)
    have w577688 : q.natDegree = d := by
      rw [w566506, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    have hpe : aeval (y i : w384117 s) p = 0 := by
      rw [aeval_def, ← eval_map, w187270, eval_map,
        show (y i : w384117 s) = algebraMap (w658516 s) (w384117 s) (y i) from rfl, eval₂_at_apply, (w378683 i).eq_zero,
        map_zero]
    refine (w372673 E w502760.ne_zero hpe).trans ?_
    rw [hpdeg, (hq.natDegree_map _), w577688]
    exact Nat.mul_le_mul w744559 hdb
  have w388030 : (minpoly K (ζ : w384117 s)).natDegree ≤ b ^ b := by
    have hm : (X ^ d.factorial - C (1 : K)).Monic := monic_X_pow_sub_C _ hfac
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans ?_
    · have h : ((ζ : w384117 s)) ^ d.factorial = 1 := by
        rw [← SubmonoidClass.coe_pow, w527432]; rfl
      simp [h]
    · rw [natDegree_X_pow_sub_C]
      exact d.factorial_le_pow.trans ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
  set w991681 : Fin (d + 1) → w658516 s := Fin.snoc (α := fun _ => w658516 s) y ζ with w247319
  have w671995 : ∀ k, (minpoly K (w991681 k : w384117 s)).natDegree ≤ b ^ b * b * b ^ b := by
    intro k
    induction k using Fin.lastCases with
    | last => simp only [w247319, Fin.snoc_last]; exact w388030.trans (Nat.le_mul_of_pos_left _ (by positivity))
    | cast i => simp only [w247319, Fin.snoc_castSucc]; exact (w079152 i).trans (Nat.le_mul_of_pos_right _ (by positivity))
  set b' := w247342 5 b - 1 with hb'
  have w370334 : w247342 2 b ≤ w247342 4 b := w267231 2 2 b
  have hsq : 4 * (b + 1) ^ 2 ≤ b' := w301175 ((w099196 b).trans w370334)
  obtain ⟨w896916, w886000⟩ := w812939 b
  have hrank : finrank K (adjoin K (Set.range fun k => (w991681 k : w384117 s))) ≤ b' := by
    have hT : Set.range (fun k => (w991681 k : w384117 s)) = ↑(Finset.univ.image fun k => (w991681 k : w384117 s)) := by simp
    rw [hT]
    refine (w983409 _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ (b ^ b * b * b ^ b) fun x hx => ?_).trans ?_)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact w671995 i
    · calc (b ^ b * b * b ^ b) ^ (Finset.univ.image fun k => (w991681 k : w384117 s)).card ≤ (b ^ b * b * b ^ b) ^ (d + 1) :=
            pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.2 (by positivity)) (Finset.card_image_le.trans (by simp))
        _ ≤ b' := ?_
      refine w301175 (le_trans ?_ (w668989 b))
      rw [show b ^ b * b * b ^ b = b ^ (2 * b + 1) by ring, ← pow_mul]
      exact Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨Θ, w585314, w734761, w510933⟩ := w895930 w315411 (w932405 3) (fun _ => le_rfl) N b' s (d + 1) w991681 hX
    (by omega) (fun k => by
      induction k using Fin.lastCases with
      | last => simp only [w247319, Fin.snoc_last]; exact w622312 w928473 hX w051711 (by omega)
      | cast i => simp only [w247319, Fin.snoc_castSucc]; exact w622312 w928473 hX (w495122 i) (by omega)) hrank
  rw [w075373] at w585314
  have w185660 : b' ≤ G b := (Nat.sub_le _ _).trans ((w267231 5 3 b).trans (w912953 b))
  have hbG : b ≤ G b := le_trans (by omega) w185660
  refine ⟨⟨Θ, ⟨w622312 w928473 hX w585314 (w912953 b), w734761.trans w185660⟩, χ, hχ, g₀,
    ⟨hg0, S.w087159.2.trans (Nat.pow_le_pow_right (by omega) hbG)⟩, y,
    fun i => ⟨by have h := w510933 (Fin.castSucc i); simp only [w247319, Fin.snoc_castSucc] at h; exact h, w622312 w928473 hX (w495122 i) (by omega), w047063 i⟩,
    ζ, ⟨by have h := w510933 (Fin.last d); simp only [w247319, Fin.snoc_last] at h; exact h, w527432, by rw [w098454]; exact hprim⟩, fun j => ?_⟩⟩
  set ι := algebraMap (w658516 s) (w384117 s) with hι
  have w153652 : ((g₀ : ℤ) : w384117 s) ≠ 0 := w469885 hg0
  have w075690 : ∏ i, (X - C (ι (y i))) = X ^ d + ∑ l ∈ Finset.range d, C (ι (cN l)) * X ^ l := by
    have h := congrArg (Polynomial.map ι) w566506
    rw [w603913] at h
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_sum, Polynomial.map_mul] at h
    exact h.symm
  set x : Fin d → w384117 s := fun i => ((g₀ : ℤ) : w384117 s)⁻¹ * ι (y i) with w366543
  have hx := w357377 (inv_ne_zero w153652) (fun i => ι (y i)) (fun l => ι (cN l)) w075690
  have w639332 : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l = ι (A l) / (g₀ : w384117 s) := by
    intro l
    rw [hx, w760070]
    simp only [l.2, l.2.ne, ↓reduceIte, ↓reduceDIte, w133564, zero_add, map_mul, map_pow, map_intCast, Fin.eta]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    field_simp
    rw [← mul_pow, one_div, inv_mul_cancel₀ w153652, one_pow, one_mul]
  have w936649 : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have hp : ∏ i, (X - C (x i)) = ((Finset.univ.val.map x).map fun t => X - C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have hcard : Multiset.card (Finset.univ.val.map x) = d := by simp
    rw [hp, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have w841431 : ∑ l, (S.left (.inl j) l : w384117 s) * ι (A l) = (g₀ : w384117 s) * ι (v671116 (MvPolynomial.X j)) := by
    have w646408 : ∀ k, ∑ l, (S.left (.inl j) l : w658516 s) * S.right l k = if Sum.inl j = k then 1 else 0 := by
      intro k
      have h := congrFun (congrFun S.inv.1 (.inl j)) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have h : ∑ l, (S.left (.inl j) l : w658516 s) * A l = (g₀ : w658516 s) * v671116 (MvPolynomial.X j) := by
      simp only [hA, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, w646408]
      simp [w573381]
    simpa [map_sum, map_mul, map_intCast] using congrArg ι h
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l * (-1) ^ (d - (l : ℕ))) *
    MvPolynomial.esymm (Fin d) ℤ (d - l), ?_⟩
  have w711095 : (fun i => (y i : w384117 s) / (g₀ : w384117 s)) = x := funext fun i => by
    simp [w366543, hι, div_eq_inv_mul]
  rw [w711095]
  simp only [map_sum, map_mul, map_intCast, map_pow, map_neg, map_one, eq_intCast]
  calc ∑ l : Fin d, (S.left (.inl j) l : w384117 s) * (-1) ^ (d - (l : ℕ)) *
        MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l))
      = ∑ l : Fin d, (S.left (.inl j) l : w384117 s) * (ι (A l) / (g₀ : w384117 s)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_assoc, ← w936649, w639332]
    _ = (v671116 (MvPolynomial.X j) : w384117 s) := by
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, w841431, mul_div_cancel_left₀ _ w153652]
        rfl

end w439130.w966260.w451509
