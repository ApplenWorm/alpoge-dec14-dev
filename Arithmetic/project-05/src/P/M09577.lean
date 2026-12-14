module
public import P.M44687
public import P.M54134

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w930355.w781288
open Polynomial IntermediateField

section
open Polynomial IntermediateField

section Degrees

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w137972 (A : IntermediateField F K) [FiniteDimensional F A] (x : K)
    (p : K[X]) (hp : p.Monic) (hcoeff : ∀ k, p.coeff k ∈ A) (hx : p.eval x = 0) :
    ∃ B : IntermediateField F K, A ≤ B ∧ x ∈ B ∧ FiniteDimensional F B ∧
      Module.finrank F B ≤ Module.finrank F A * p.natDegree := by
  obtain ⟨p', w428092, w795580, w295639⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap A K) p).2 fun k => ⟨⟨p.coeff k, hcoeff k⟩, rfl⟩) hp
  have hint : IsIntegral A x := ⟨p', w295639, by rw [← eval_map, w428092, hx]⟩
  let E : IntermediateField A K := A⟮x⟯
  have hle : A ≤ E.restrictScalars F := fun a ha => E.algebraMap_mem ⟨a, ha⟩
  have hE : extendScalars hle = E := IntermediateField.ext fun _ => Iff.rfl
  have h1 := finrank_bot_mul_relfinrank hle
  rw [relfinrank_eq_finrank_of_le hle, hE, adjoin.finrank hint] at h1
  have h2 : (minpoly A x).natDegree ≤ p.natDegree := by
    rw [← w795580]
    exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero A x w295639.ne_zero
      (by rw [aeval_def, ← eval_map, w428092, hx]))
  have hpos : 0 < Module.finrank F (E.restrictScalars F) := by
    rw [← h1]
    exact Nat.mul_pos Module.finrank_pos (minpoly.natDegree_pos hint)
  refine ⟨E.restrictScalars F, hle, mem_adjoin_simple_self A x, Module.finite_of_finrank_pos hpos, ?_⟩
  rw [← h1]
  exact Nat.mul_le_mul_left _ h2

theorem w836205 (n : ℕ) :
    ∀ (m : ℕ) (A : IntermediateField F K) [FiniteDimensional F A] (x : Fin m → K) (p : Fin m → K[X]),
      (∀ k, (p k).Monic) → (∀ k j, (p k).coeff j ∈ A) → (∀ k, (p k).eval (x k) = 0) →
      (∀ k, (p k).natDegree ≤ n) →
      ∃ B : IntermediateField F K, A ≤ B ∧ (∀ k, x k ∈ B) ∧ FiniteDimensional F B ∧
        Module.finrank F B ≤ Module.finrank F A * n ^ m := by
  intro m
  induction m with
  | zero =>
    intro A _ x p _ _ _ _
    exact ⟨A, le_rfl, fun k => k.elim0, inferInstance, by rw [pow_zero, mul_one]⟩
  | succ m ih =>
    intro A _ x p w295639 hcoeff w432456 w795580
    obtain ⟨B₁, w205780, hx₁, w554964, w290046⟩ :=
      w137972 A (x 0) (p 0) (w295639 0) (hcoeff 0) (w432456 0)
    obtain ⟨B, w201935, hx, hfin, hrank⟩ := ih B₁ (fun k => x k.succ) (fun k => p k.succ)
      (fun k => w295639 _) (fun k j => w205780 (hcoeff _ j)) (fun k => w432456 _) fun k => w795580 _
    refine ⟨B, w205780.trans w201935, Fin.cases (w201935 hx₁) hx, hfin, hrank.trans ?_⟩
    calc Module.finrank F B₁ * n ^ m ≤ Module.finrank F A * n * n ^ m :=
          Nat.mul_le_mul_right _ (w290046.trans (Nat.mul_le_mul_left _ (w795580 0)))
      _ = Module.finrank F A * n ^ (m + 1) := by ring

end Degrees

theorem w685967 {R ι : Type} [CommRing R] [IsDomain R] (s : Finset ι) (z : ι → R)
    (g : R) : (∏ i ∈ s, (X - C (z i))).scaleRoots g = ∏ i ∈ s, (X - C (z i * g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih,
      X_sub_C_scaleRoots]

end

def w118327 (b : ℕ) : ℕ := b ^ (3 * b) + b ^ 2 + 5 * b + 2

def w696541 (G : ℕ → ℕ) (c : ℕ) : ℕ := ∑ k ∈ Finset.range (c + 1), G k

def w720181 (G₁ : ℕ → ℕ) (b : ℕ) : ℕ := w696541 G₁ (w118327 b) + w118327 b

theorem w896899 (G : ℕ → ℕ) : Monotone (w696541 G) := fun a c h =>
  Finset.sum_le_sum_of_subset fun k hk =>
    Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ h))

theorem w101110 (G : ℕ → ℕ) (c : ℕ) : G c ≤ w696541 G c :=
  Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ c)

theorem w162380 {σ : Type} (n : ℤ) : w526300 (MvPolynomial.C n : MvPolynomial σ ℤ) = n.natAbs := by
  classical
  rw [w526300, Finset.sum_eq_single (0 : σ →₀ ℕ)]
  · rw [MvPolynomial.coeff_C, ite_cond_eq_true _ _ (eq_self 0)]
  · intro m _ hm
    rw [MvPolynomial.coeff_C, ite_cond_eq_false _ _ (eq_false (Ne.symm hm))]
    rfl
  · intro h0
    rw [not_not.1 (MvPolynomial.mem_support_iff.not.1 h0)]
    rfl

theorem w669383 {σ : Type} (j : σ) : w526300 (MvPolynomial.X j : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [w526300, MvPolynomial.X, MvPolynomial.support_monomial]

section House

variable {s : ℕ} (hH : w287648) {X : ℕ} (hX : 2 ≤ X)
include hH hX

theorem v555593 {a : ℕ} {n : ℤ} (hn : n.natAbs ≤ X ^ a) : v489348 X a (n : w658516 s) := by
  have h := (hH s X a a 0 0 hX).2.2.2.2.1 (MvPolynomial.C n)
    ⟨by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, by rw [w162380]; exact hn⟩
  rwa [eq_intCast, map_intCast] at h

theorem w033018 (j : Fin s) : v489348 X 1 (v671116 (MvPolynomial.X j) : w658516 s) :=
  (hH s X 1 1 0 0 hX).2.2.2.2.1 _ ⟨(MvPolynomial.totalDegree_X j).le, by
    rw [w669383, pow_one]; omega⟩

theorem w622312 {a c : ℕ} {y : w658516 s} (h : v489348 X a y) (hac : a ≤ c) : v489348 X c y :=
  (hH s X a c y y hX).1 h hac

theorem w248138 {ι : Type} (t : Finset ι) (f : ι → w658516 s) {a : ℕ}
    (h : ∀ i ∈ t, v489348 X a (f i)) : v489348 X (a + t.card) (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using v555593 (s := s) hH hX (a := a) (n := 0) (by simp)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h3 := (hH s X a (a + t.card) (f i) (∑ j ∈ t, f j) hX).2.2.1 (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rwa [max_eq_right (Nat.le_add_right a _), add_assoc] at h3

theorem w266276 {a c : ℕ} {y y' : w658516 s} (h : v489348 X a y) (h' : v489348 X c y') :
    v489348 X (a + c) (y * y') :=
  (hH s X a c y y' hX).2.2.2.1 h h'

end House

theorem w849074 {R : Type} [CommRing R] {d : ℕ} (c : Fin d → R) (k : ℕ) :
    (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).coeff k =
      if h : k < d then c ⟨k, h⟩ else if k = d then 1 else 0 := by
  classical
  rw [coeff_add, coeff_X_pow, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k < d
  · rw [dif_pos h, if_neg h.ne, zero_add, Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro l _ hl
      rw [ite_eq_right_iff]
      intro w794563
      exact absurd (Fin.ext w794563.symm) hl
    · simp
  · rw [dif_neg h, Finset.sum_eq_zero fun l _ => by
      rw [ite_eq_right_iff]; intro w794563; exact absurd (w794563 ▸ l.2) h, add_zero]

theorem w071536 {R : Type} [CommRing R] [Nontrivial R] {d : ℕ} (c : Fin d → R) :
    (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).Monic ∧
      (X ^ d + ∑ l : Fin d, C (c l) * X ^ (l : ℕ)).natDegree = d := by
  have h := degree_sum_fin_lt c
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem w131550 {s : ℕ} {p : Polynomial (w658516 s)} {z : w658516 s} (h : p.IsRoot z) :
    (p.map (algebraMap (w658516 s) (w384117 s))).eval (z : w384117 s) = 0 := by
  rw [eval_map, show (z : w384117 s) = algebraMap (w658516 s) (w384117 s) z from rfl, eval₂_at_apply,
    h.eq_zero, map_zero]

theorem w622731 {R : Type} [CommRing R] {n : ℕ} (y : Fin n → R) (i : Fin n) :
    (∏ j, (X - C (y j))).IsRoot (y i) := by
  rw [IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem w910645 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι κ ℤ} {N : Matrix κ ι ℤ} (h : M * N = 1) (l m : ι) :
    ∑ o, (M l o : R) * (N o m : R) = if l = m then 1 else 0 := by
  have h' := congrArg (fun P : Matrix ι ι ℤ => ((P l m : ℤ) : R)) h
  simp only [Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] at h'
  rw [h']
  split_ifs <;> simp

section w638417

variable {H b s r d : ℕ} {a : Fin d → ℚ}

def w913129 (S : v750023 H b s r a) : Fin s ⊕ Fin r → ℤ := Sum.elim (fun _ => S.scale) fun _ => 1

def w601380 (w : Fin r → w658516 s) : Fin s ⊕ Fin r → w658516 s :=
  Sum.elim (fun j => v671116 (MvPolynomial.X j)) w

def w996770 (S : v750023 H b s r a) (w : Fin r → w658516 s) (l : Fin d) : w658516 s :=
  ∑ o, ((w913129 S o * S.right l o : ℤ) : w658516 s) * w601380 w o

def w379978 (S : v750023 H b s r a) (w : Fin r → w658516 s) (l : Fin d) : w658516 s :=
  ((S.scale ^ (d - 1 - l) : ℤ) : w658516 s) * w996770 S w l

def w569321 (S : v750023 H b s r a) (w : Fin r → w658516 s) : Polynomial (w658516 s) :=
  X ^ d + ∑ l : Fin d, C (w379978 S w l) * X ^ (l : ℕ)

theorem w402486 (S : v750023 H b s r a) (w : Fin r → w658516 s) (χ : w658516 s →+* ℂ)
    (hχ : ∀ j, χ (v671116 (MvPolynomial.X j)) = (S.v812463 j : ℂ))
    (hw : ∀ i, χ (w i) = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l)) (l : Fin d) :
    χ (w996770 S w l) = S.scale * (a l : ℂ) := by
  have hg : ∀ o, (w913129 S o : ℂ) * χ (w601380 w o) =
      S.scale * ∑ m, (S.left o m : ℂ) * (a m : ℂ) := by
    rintro (j | i)
    · simp [w913129, w601380, hχ, v750023.v812463]
    · simp [w913129, w601380, hw]
  rw [w996770, map_sum]
  simp_rw [map_mul, map_intCast]
  calc ∑ o, ((w913129 S o * S.right l o : ℤ) : ℂ) * χ (w601380 w o)
      = ∑ o, (S.right l o : ℂ) * (S.scale * ∑ m, (S.left o m : ℂ) * (a m : ℂ)) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [← hg o]
        push_cast
        ring
    _ = S.scale * ∑ m, (∑ o, (S.right l o : ℂ) * (S.left o m : ℂ)) * (a m : ℂ) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun o _ => by ring
    _ = S.scale * (a l : ℂ) := by
        simp_rw [w910645 (R := ℂ) S.inv.2.1]
        simp

theorem w344612 (S : v750023 H b s r a) (w : Fin r → w658516 s) (j : Fin s) :
    ∑ l, (S.left (.inl j) l : w658516 s) * w996770 S w l = S.scale * v671116 (MvPolynomial.X j) := by
  classical
  simp_rw [w996770, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ o, ∑ l, (S.left (.inl j) l : w658516 s) * (((w913129 S o * S.right l o : ℤ) : w658516 s) *
        w601380 w o)
      = ∑ o, (w913129 S o : w658516 s) * (∑ l, (S.left (.inl j) l : w658516 s) * (S.right l o : w658516 s)) *
          w601380 w o := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        push_cast
        ring
    _ = S.scale * v671116 (MvPolynomial.X j) := by
        simp_rw [w910645 (R := w658516 s) S.inv.1]
        simp [w913129, w601380]

theorem w084259 (S : v750023 H b s r a) (w : Fin r → w658516 s) (χ : w658516 s →+* ℂ)
    (hχ : ∀ j, χ (v671116 (MvPolynomial.X j)) = (S.v812463 j : ℂ))
    (hw : ∀ i, χ (w i) = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l))
    (p : Polynomial ℚ) (hp : p.Monic) (hpd : p.natDegree = d) (hpa : ∀ l : Fin d, p.coeff l = a l) :
    (w569321 S w).map χ = (p.map (algebraMap ℚ ℂ)).scaleRoots (S.scale : ℂ) := by
  have w795580 : (p.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hpd]
  ext k
  rw [coeff_map, w569321, w849074, coeff_scaleRoots, w795580, coeff_map]
  by_cases hk : k < d
  · rw [dif_pos hk, w379978, map_mul, map_intCast, w402486 S w χ hχ hw,
      hpa ⟨k, hk⟩, show d - k = d - 1 - k + 1 by omega]
    simp only [eq_ratCast]
    push_cast
    ring
  · rw [dif_neg hk]
    by_cases w453312 : k = d
    · have h1 : p.coeff k = 1 := by rw [w453312, ← hpd]; exact hp.coeff_natDegree
      rw [ite_cond_eq_true _ _ (eq_true w453312), h1, w453312, Nat.sub_self]
      simp
    · rw [ite_cond_eq_false _ _ (eq_false w453312), map_zero,
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
      simp

end w638417

theorem w193384 (b : ℕ) : b ^ (3 * b) ≤ w118327 b := by
  unfold w118327
  omega

theorem w863916 (b : ℕ) : b * b + (4 * b + 1) + 1 ≤ w118327 b := by
  unfold w118327
  nlinarith [Nat.zero_le (b ^ (3 * b))]

theorem w950865 {H b s r d : ℕ} {a : Fin d → ℚ} (S : v750023 H b s r a)
    (w : Fin r → w658516 s) (y : Fin d → w658516 s) (w566506 : w569321 S w = ∏ i, (X - C (y i))) (j : Fin s) :
    ∃ P : MvPolynomial (Fin d) ℤ, MvPolynomial.aeval (fun i => (y i : w384117 s) / S.scale) P =
      ((v671116 (MvPolynomial.X j) : w658516 s) : w384117 s) := by
  classical
  have hinj : Function.Injective (algebraMap (w222586 s) (w384117 s)) := by
    rw [IsScalarTower.algebraMap_eq (w222586 s) (w932981 s) (w384117 s)]
    exact (algebraMap (w932981 s) (w384117 s)).injective.comp (IsFractionRing.injective _ _)
  have w890153 : (S.scale : w384117 s) ≠ 0 := by
    rw [← map_intCast (algebraMap (w222586 s) (w384117 s))]
    exact (map_ne_zero_iff _ hinj).2 (Int.cast_ne_zero.2 S.w087159.1)
  have w146431 := (w071536 (w379978 S w)).2
  set xs : Fin d → w384117 s := fun i => (y i : w384117 s) / S.scale with hxs
  have w728137 : ∏ i, (X - C (xs i)) =
      ((w569321 S w).map (algebraMap (w658516 s) (w384117 s))).scaleRoots (S.scale : w384117 s)⁻¹ := by
    rw [w566506, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    rw [w685967]
    simp only [hxs, div_eq_mul_inv]
    rfl
  have hnd : ((w569321 S w).map (algebraMap (w658516 s) (w384117 s))).natDegree = d := by
    rw [natDegree_map_eq_of_injective (f := algebraMap (w658516 s) (w384117 s)) Subtype.val_injective]
    exact w146431
  have hcoeff : ∀ l : Fin d, (∏ i, (X - C (xs i))).coeff l =
      algebraMap (w658516 s) (w384117 s) (w996770 S w l) / S.scale := by
    intro l
    rw [w728137, coeff_scaleRoots, hnd, coeff_map, w569321, w849074, dif_pos l.2,
      w379978, map_mul, map_intCast, show d - (l : ℕ) = d - 1 - l + 1 by omega]
    push_cast
    rw [inv_pow, pow_succ]
    have hm : (S.scale : w384117 s) ^ (d - 1 - (l : ℕ)) ≠ 0 := pow_ne_zero _ w890153
    field_simp
  have w936649 : ∀ l : Fin d, (∏ i, (X - C (xs i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval xs (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have h1 : ∏ i, (X - C (xs i)) = ((Finset.univ.val.map xs).map fun t => X - C t).prod := by
      rw [Multiset.map_map]
      rfl
    have hcard : Multiset.card (Finset.univ.val.map xs) = d := by simp
    rw [h1, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard,
      MvPolynomial.aeval_esymm_eq_multiset_esymm]
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l) *
    ((-1) ^ (d - l) * MvPolynomial.esymm (Fin d) ℤ (d - l)), ?_⟩
  rw [map_sum]
  calc ∑ l, MvPolynomial.aeval xs (MvPolynomial.C (S.left (.inl j) l) *
        ((-1) ^ (d - l) * MvPolynomial.esymm (Fin d) ℤ (d - l)))
      = ∑ l, (S.left (.inl j) l : w384117 s) *
          (algebraMap (w658516 s) (w384117 s) (w996770 S w l) / S.scale) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, MvPolynomial.aeval_C, map_mul, map_pow, map_neg, map_one, ← w936649, hcoeff,
          eq_intCast]
    _ = algebraMap (w658516 s) (w384117 s) (∑ l, (S.left (.inl j) l : w658516 s) * w996770 S w l) /
          S.scale := by
        rw [map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, map_intCast, mul_div_assoc]
    _ = ((v671116 (MvPolynomial.X j) : w658516 s) : w384117 s) := by
        rw [w344612, map_mul, map_intCast]
        field_simp
        rfl

theorem w289027 (w095606 : w896750) (w462405 : w997316) (hH : w287648)
    (hR : w075802) (hRs : w482196) {G₁ : ℕ → ℕ}
    (w647901 : ∀ G, Monotone G → (∀ b, G₁ b ≤ G b) → v182658 G) {G : ℕ → ℕ}
    (hG : ∀ b, w720181 G₁ b ≤ G b) : w797187 G := by
  intro N b s r d F _ _ x₀ S σ hd hsr w579870 hN hdb
  classical
  have w755456 : 1 ≤ N ^ b := Nat.one_le_pow _ _ (by omega)
  have hb : 1 ≤ b := w579870.trans_le hdb
  have hbG : w118327 b ≤ G b := (Nat.le_add_left _ _).trans (hG b)
  obtain ⟨χ, hχ⟩ := w462405 s fun j => ((S.v812463 j : ℚ) : ℂ)
  have w609005 : χ.comp v671116 = (algebraMap ℚ ℂ).comp
      (MvPolynomial.aeval fun j => ∑ l, (S.left (.inl j) l : ℚ) * w913974 d x₀ l).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, eq_intCast MvPolynomial.C n, map_intCast]
    · rw [RingHom.comp_apply, hχ j, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, eq_ratCast]
      rfl
  have hw : ∀ i : Fin r, ∃ w : w658516 s, ((S.eqn i).map v671116).IsRoot w ∧
      χ w = algebraMap ℚ ℂ (S.scale * ∑ l, (S.left (.inr i) l : ℚ) * w913974 d x₀ l) := by
    intro i
    refine w364708 s _ χ _ ((S.w211844 i).1.map _) ?_
    rw [IsRoot, Polynomial.map_map, eval_map, w609005, ← hom_eval₂, (S.w211844 i).2.2, map_zero]
  choose w w351823 w339576 using hw
  have hwH : ∀ i, v489348 N (b + 1) (w i) := fun i =>
    hR N b s _ (w i) hN ((S.w211844 i).1.map _)
      (fun k => by rw [coeff_map]; exact (hH s N b b 0 0 hN).2.2.2.2.1 _ ((S.w211844 i).2.1.2 k))
      (w351823 i)
  obtain ⟨hqm, w146431⟩ : (w569321 S w).Monic ∧ (w569321 S w).natDegree = d :=
    w071536 (w379978 S w)
  have w428092 : (w569321 S w).map χ = ∏ i, (X - C ((S.scale : ℂ) * σ i x₀)) := by
    rw [w084259 S w χ hχ w339576 _ (LinearMap.charpoly_monic _)
      (by rw [LinearMap.charpoly_natDegree, hd]) (fun l => rfl), w095606 F σ x₀ hd,
      w685967]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
  obtain ⟨y, w566506, w047063⟩ := hRs s d (w569321 S w) χ (fun i => S.scale * σ i x₀) hqm w428092
  have w429106 : ∀ o, v489348 N (b + 1) (w601380 w o) := by
    rintro (j | i)
    · exact w622312 hH hN (w033018 hH hN j) (by omega)
    · exact hwH i
  have hwt : ∀ o l, (w913129 S o * S.right l o).natAbs ≤ N ^ (2 * b) := by
    intro o l
    rw [Int.natAbs_mul, two_mul, pow_add]
    refine Nat.mul_le_mul ?_ (S.inv.2.2.2 l o)
    rcases o with j | i
    · simpa [w913129] using S.w087159.2
    · simpa [w913129] using w755456
  have w702812 : ∀ l, v489348 N (3 * b + 1 + d) (w996770 S w l) := by
    intro l
    have h := w248138 hH hN Finset.univ
      (fun o => ((w913129 S o * S.right l o : ℤ) : w658516 s) * w601380 w o) (a := 2 * b + (b + 1))
      fun o _ => w266276 hH hN (v555593 hH hN (hwt o l)) (w429106 o)
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr] at h
    exact w622312 hH hN h (by omega)
  have w006533 : ∀ l, v489348 N (b * b + (4 * b + 1)) (w379978 S w l) := by
    intro l
    refine w266276 hH hN (v555593 hH hN ?_) (w622312 hH hN (w702812 l) (by omega))
    rw [Int.natAbs_pow]
    calc S.scale.natAbs ^ (d - 1 - (l : ℕ)) ≤ (N ^ b) ^ (d - 1 - (l : ℕ)) :=
          Nat.pow_le_pow_left S.w087159.2 _
      _ ≤ (N ^ b) ^ b := Nat.pow_le_pow_right w755456 (by omega)
      _ = N ^ (b * b) := by rw [← pow_mul]
  have w607300 : ∀ k, v489348 N (b * b + (4 * b + 1)) ((w569321 S w).coeff k) := by
    intro k
    rw [w569321, w849074]
    split_ifs
    · exact w006533 _
    · simpa using v555593 hH hN (s := s) (a := b * b + (4 * b + 1)) (n := 1)
        (by simpa using Nat.one_le_pow _ _ (by omega))
    · simpa using v555593 hH hN (s := s) (a := b * b + (4 * b + 1)) (n := 0) (by simp)
  have w157985 : ∀ i, v489348 N (b * b + (4 * b + 1) + 1) (y i) := fun i =>
    hR N _ s _ (y i) hN hqm w607300 (by rw [w566506]; exact w622731 y i)
  have w143865 : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  obtain ⟨ζ, w563269, w098454⟩ := w364708 s (X ^ d.factorial - C 1 : Polynomial (w658516 s)) χ
    (Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (monic_X_pow_sub_C 1 w143865) (by
      rw [IsRoot, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_one, eval_sub, eval_pow,
        eval_X, eval_C, (Complex.isPrimitiveRoot_exp _ w143865).pow_eq_one, sub_self])
  have w527432 : ζ ^ d.factorial = 1 := by
    have h := w563269
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at h
    exact sub_eq_zero.1 h
  have w254759 : ∀ n : ℤ, n.natAbs ≤ 1 → v489348 N 0 (n : w658516 s) := fun n hn =>
    v555593 hH hN (by simpa using hn)
  have w138752 : v489348 N 1 ζ := hR N 0 s _ ζ hN (monic_X_pow_sub_C 1 w143865) (fun k => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs
      all_goals first
        | simpa using w254759 0 (by simp)
        | simpa using w254759 1 (by simp)
        | simpa using w254759 (-1) (by simp)) w563269
  obtain ⟨A₁, -, w512041, w554964, w290046⟩ := w836205 b r
    (⊥ : IntermediateField (w932981 s) (w384117 s)) (fun i => (w i : w384117 s))
    (fun i => (S.eqn i).map (algebraMap (w222586 s) (w384117 s))) (fun i => (S.w211844 i).1.map _)
    (fun i k => by
      rw [coeff_map, IsScalarTower.algebraMap_apply (w222586 s) (w932981 s) (w384117 s)]
      exact IntermediateField.algebraMap_mem _ _)
    (fun i => by
      rw [IsScalarTower.algebraMap_eq (w222586 s) (w658516 s) (w384117 s), ← Polynomial.map_map]
      exact w131550 (w351823 i))
    (fun i => natDegree_map_le.trans (S.w211844 i).2.1.1)
  haveI := w554964
  obtain ⟨A₂, w811567, w604720, w700341, w818252⟩ := w137972 A₁ (ζ : w384117 s)
    (X ^ d.factorial - C 1) (monic_X_pow_sub_C 1 w143865)
    (fun k => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      exact A₁.sub_mem (by split_ifs <;> simp) (by split_ifs <;> simp))
    (by
      have h := congrArg Subtype.val w527432
      push_cast at h
      rw [eval_sub, eval_pow, eval_X, eval_C, h, sub_self])
  haveI := w700341
  have hT : ∀ P : w222586 s, ((v671116 P : w658516 s) : w384117 s) =
      algebraMap (w932981 s) (w384117 s) (algebraMap (w222586 s) (w932981 s) P) := fun P =>
    (IsScalarTower.algebraMap_apply (w222586 s) (w658516 s) (w384117 s) P).symm.trans
      (IsScalarTower.algebraMap_apply (w222586 s) (w932981 s) (w384117 s) P)
  have w094576 : ∀ o, (w601380 w o : w384117 s) ∈ A₂ := by
    rintro (j | i)
    · show ((v671116 (MvPolynomial.X j) : w658516 s) : w384117 s) ∈ A₂
      rw [hT]
      exact A₂.algebraMap_mem _
    · exact w811567 (w512041 i)
  have w207445 : ∀ k, ((w569321 S w).map (algebraMap (w658516 s) (w384117 s))).coeff k ∈ A₂ := by
    intro k
    rw [coeff_map, w569321, w849074]
    split_ifs
    · rw [w379978, w996770, map_mul, map_intCast, map_sum]
      refine A₂.mul_mem (intCast_mem A₂ _) (A₂.sum_mem fun o _ => ?_)
      rw [map_mul, map_intCast]
      exact A₂.mul_mem (intCast_mem A₂ _) (w094576 o)
    · rw [map_one]
      exact A₂.one_mem
    · rw [map_zero]
      exact A₂.zero_mem
  obtain ⟨A₃, w755585, w865191, w483270, w683107⟩ := w836205 d d A₂
    (fun i => (y i : w384117 s)) (fun _ => (w569321 S w).map (algebraMap (w658516 s) (w384117 s)))
    (fun _ => hqm.map _) (fun _ => w207445)
    (fun i => w131550 (by rw [w566506]; exact w622731 y i))
    (fun _ => natDegree_map_le.trans w146431.le)
  have w471838 : Module.finrank (w932981 s) A₃ ≤ b ^ (3 * b) := by
    rw [IntermediateField.finrank_bot, one_mul] at w290046
    rw [natDegree_X_pow_sub_C] at w818252
    calc Module.finrank (w932981 s) A₃ ≤ b ^ r * d.factorial * d ^ d :=
          w683107.trans (Nat.mul_le_mul_right _ (w818252.trans (Nat.mul_le_mul_right _ w290046)))
      _ ≤ b ^ b * b ^ b * b ^ b := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hb (by omega)) ?_) ?_
          · exact (Nat.factorial_le_pow d).trans
              ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
          · exact (Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb)
      _ = b ^ (3 * b) := by ring
  let g : Fin (d + 1) → w658516 s := Fin.cases ζ y
  have w833526 : ∀ k, (g k : w384117 s) ∈ A₃ := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact w755585 w604720
    · exact w865191 i
  have hadj : Module.finrank (w932981 s) (adjoin (w932981 s) (Set.range fun k => (g k : w384117 s))) ≤
      w118327 b := by
    haveI := w483270
    refine (IntermediateField.finrank_le_of_le_right (adjoin_le_iff.2 ?_)).trans
      (w471838.trans (w193384 b))
    rintro _ ⟨k, rfl⟩
    exact w833526 k
  have w109355 : ∀ k, v489348 N (w118327 b) (g k) := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · exact w622312 hH hN w138752 (by have := w863916 b; omega)
    · exact w622312 hH hN (w157985 i) (w863916 b)
  obtain ⟨Θ, w684550, w734761, w510933⟩ := w647901 (w696541 G₁) (w896899 G₁)
    (w101110 G₁) N (w118327 b) s (d + 1) g hN
    (by have := w863916 b; nlinarith) w109355 hadj
  refine ⟨{ Θ := Θ
            hΘ := ⟨w622312 hH hN w684550 ((Nat.le_add_right _ _).trans (hG b)), w734761.trans hbG⟩
            χ := χ
            hχ := hχ
            g₀ := S.scale
            hg := ⟨S.w087159.1, S.w087159.2.trans (Nat.pow_le_pow_right (by omega)
              ((by have := w863916 b; nlinarith : b ≤ w118327 b).trans hbG))⟩
            y := y
            hy := fun i => ⟨w510933 i.succ, w622312 hH hN (w157985 i) ((w863916 b).trans hbG),
              w047063 i⟩
            ζ := ζ
            hζ := ⟨w510933 0, w527432, by rw [w098454]; exact Complex.isPrimitiveRoot_exp _ w143865⟩
            coords := w950865 S w y w566506 }⟩

end w439130.w966260.w930355.w781288
