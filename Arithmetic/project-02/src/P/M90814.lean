module
public import P.M42218
public import P.M51759
public import P.M89072

@[expose] public section

noncomputable section

open w357961 w563048.V w655421 Polynomial IntermediateField Module w439130.w250134.w274735
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] {b : w201712 s A} {x : w281707 p A}

omit [Fact p.Prime] in
private theorem w945684 {R : Type} [CommRing R] (w : WittVector p R) :
    (v370472.w199371 p w).natDegree ≤ p := by
  unfold v370472.w199371 v370472.v978183
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  rw [natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm' := (Finset.mem_Ioo.1 hm).2
  refine natDegree_mul_le.trans ?_
  have h1 : (((p.choose m / p : ℕ) : (R)[X]) * (X - C (w.coeff 0)) ^ m).natDegree ≤ m := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_natCast, zero_add]
    refine natDegree_pow_le.trans ?_
    have := natDegree_X_sub_C_le (w.coeff 0)
    nlinarith
  have h2 : (C (w.coeff 0) ^ (p - m)).natDegree = 0 := by rw [← C_pow, natDegree_C]
  omega

private theorem w158393 {k K : Type} [Field k] [Field K] [Algebra k K] (w : WittVector p k) (t : K) :
    w645089 (trunc w) t = aeval t (v370472.w199371 p w) := by
  simp only [w645089, v370472.w199371, v370472.v978183, w439130.w250134.v978183, w961327, w446709, map_add,
    map_neg, map_sum, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_natCast]
  congr 2
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem w449416 {k K : Type} [Field k] [Field K] [Algebra k K] {M M' : IntermediateField k K}
    (e : M = M') (y : K) : algebraMap M K (Algebra.trace M K y) = algebraMap M' K (Algebra.trace M' K y) := by
  subst e
  rfl

namespace w574486

variable (C : w574486 b x)

abbrev v854560 : C.w482450.K := (b.w560990 x.v711957).w822831 C.w482450

def w945758 (u : w080701.w702044 p) (i j : w962455 s.σ.g) (m : ℕ) : (w080701.w702044 p)⟮C.v854560⟯ :=
  Algebra.trace (w080701.w702044 p)⟮C.v854560⟯ C.w482450.K
    (u • (C.w404988 i ^ m * C.w404988 j) / w093574 (w080701.w702044 p) C.w482450.ξ C.v854560 ^ (p + 1))

variable (hb : b.w776169)
include hb

theorem w183766 : w903725 (w080701.w702044 p) C.v854560 :=
  ((hb.map x.v711957).w409720 C.w482450).w346957

theorem w685385 (hp : s.σ.w095456 * s.β.d < p)
    {res : w080701.w702044 p → (w080701.w702044 p)⟮C.v854560⟯ →ₗ[w080701.w702044 p] w080701.w702044 p}
    (hres : ∀ a g, w081683 (w080701.w702044 p) C.v854560 (w222366 C.v854560 a g) =
      res a (Algebra.trace (w080701.w702044 p)⟮C.v854560⟯ C.w482450.K g))
    (u : w080701.w702044 p) {i j : w962455 s.σ.g} {m : ℕ} (hm : i.1.1 * m + j.1.1 = p + 1) (l₀ : Fin s.β.r) :
    u * C.w309539 i j m = ∑ l, res ((x (b.v080867 l)).coeff 0) (C.w945758 u i j m *
      aeval (AdjoinSimple.gen (w080701.w702044 p) C.v854560)
        (v370472.w199371 p (x (b.v080867 l)) - v370472.w199371 p (x (b.v080867 l₀)))) := by
  classical
  have hk : w368040 (w080701.w702044 p) (s.σ.w095456 * s.β.d) := w966102 _ hp
  have w350140 : s.β.d < p := by
    have w376869 : 8 ≤ s.σ.w095456 := by
      have := s.σ.two_le
      unfold v088177.w095456
      omega
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hp
  have hd : ((s.β.d : ℕ) : w080701.w702044 p) ≠ 0 := w966102 _ w350140 _ s.β.d_pos le_rfl
  have hf := C.v014250 hm
  have hW := C.w608014.w900932 (hb.map x.v139867).branch hk C.family (C.w068554 ▸ hf)
  rw [w199131, C.w068554] at hW
  have w107972 : ∀ l, w609803.w527508 (b.w560990 x.v139867).branch l = trunc (x (b.v080867 l)) :=
    fun _ => rfl
  simp only [w107972, w961327, w158393] at hW
  have h0 := ((hb.map x.v711957).w409720 C.w482450).w850859
    ((b.w560990 x.v711957).w605801 C.w482450) hd hf (w945684 (x (b.v080867 l₀)))
  have w222448 : ∀ l, (b.w560990 x.v711957).v080867 l = (x (b.v080867 l)).coeff 0 := fun _ => rfl
  simp only [w222448] at h0
  have w592256 : ∀ (g : C.w482450.K) (E : (w080701.w702044 p)[X]),
      Algebra.trace (w080701.w702044 p)⟮C.v854560⟯ C.w482450.K (g * aeval C.v854560 E) =
        Algebra.trace (w080701.w702044 p)⟮C.v854560⟯ C.w482450.K g *
          aeval (AdjoinSimple.gen (w080701.w702044 p) C.v854560) E := by
    intro g E
    have hE : aeval C.v854560 E = algebraMap (w080701.w702044 p)⟮C.v854560⟯ C.w482450.K
        (aeval (AdjoinSimple.gen (w080701.w702044 p) C.v854560) E) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [hE, mul_comm g, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hmt : C.w945758 u i j m = u • Algebra.trace (w080701.w702044 p)⟮C.v854560⟯ C.w482450.K
      (C.w404988 i ^ m * C.w404988 j / w093574 (w080701.w702044 p) C.w482450.ξ C.v854560 ^ (p + 1)) := by
    rw [w945758, smul_div_assoc, LinearMap.map_smul_of_tower]
  simp only [hres, w592256] at h0
  rw [w309539, hW, hmt]
  simp only [hres, w592256]
  have key : ∀ l, res ((x (b.v080867 l)).coeff 0) (u • Algebra.trace (w080701.w702044 p)⟮C.v854560⟯ C.w482450.K
      (C.w404988 i ^ m * C.w404988 j / w093574 (w080701.w702044 p) C.w482450.ξ C.v854560 ^ (p + 1)) *
        aeval (AdjoinSimple.gen (w080701.w702044 p) C.v854560)
          (v370472.w199371 p (x (b.v080867 l)) - v370472.w199371 p (x (b.v080867 l₀)))) =
      u * res ((x (b.v080867 l)).coeff 0) (Algebra.trace (w080701.w702044 p)⟮C.v854560⟯ C.w482450.K
        (C.w404988 i ^ m * C.w404988 j / w093574 (w080701.w702044 p) C.w482450.ξ C.v854560 ^ (p + 1)) *
          aeval (AdjoinSimple.gen (w080701.w702044 p) C.v854560) (v370472.w199371 p (x (b.v080867 l)))) -
      u * res ((x (b.v080867 l)).coeff 0) (Algebra.trace (w080701.w702044 p)⟮C.v854560⟯ C.w482450.K
        (C.w404988 i ^ m * C.w404988 j / w093574 (w080701.w702044 p) C.w482450.ξ C.v854560 ^ (p + 1)) *
          aeval (AdjoinSimple.gen (w080701.w702044 p) C.v854560) (v370472.w199371 p (x (b.v080867 l₀)))) := by
    intro l
    simp only [map_sub, mul_sub, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0,
    mul_zero, sub_zero]

theorem w425740 (sc : w852238 s.σ.g → w080701.w702044 p) {i j : w962455 s.σ.g} {m : ℕ}
    (hm : i.1.1 * m + j.1.1 = p + 1) (v : v189202 (Fin s.β.r)) {Q : (w080701.w702044 p)[X]}
    (hQ : Algebra.trace (w080701.w702044 p)⟮(b.w560990 x.v711957).w384502 C.w482450 (.inr v)⟯ C.w482450.K
        ((b.w560990 x.v711957).w116414 C.w482450 sc (.inr v) (.inl i) ^ m *
          (b.w560990 x.v711957).w116414 C.w482450 sc (.inr v) (.inl j)) =
      aeval (AdjoinSimple.gen (w080701.w702044 p) ((b.w560990 x.v711957).w384502 C.w482450 (.inr v))) Q)
    {a : Fin s.β.r → w080701.w702044 p} (ha : a = fun l => (x (b.v080867 l)).coeff 0) {T : (w080701.w702044 p)⟮C.v854560⟯}
    (hT : T = (AdjoinSimple.gen (w080701.w702044 p) C.v854560 - algebraMap _ _ (a v.1.2.1)) /
      algebraMap _ _ (a v.1.2.2 - a v.1.2.1)) :
    C.w945758 (sc (.inl i) ^ m * sc (.inl j)) i j m * algebraMap _ _ (a v.1.2.2 - a v.1.2.1) ^ (p + 1) *
      aeval T (w473284 (v370472.w252216 a) v) ^ (p + 1) = aeval T Q := by
  subst ha
  beta_reduce at hT ⊢
  have hb' := hb.map x.v711957
  have hinj := (hb'.w409720 C.w482450).injective
  have hρ : (x (b.v080867 v.1.2.2)).coeff 0 - (x (b.v080867 v.1.2.1)).coeff 0 ≠ 0 :=
    sub_ne_zero.2 fun e => v.2.1 (hinj e).symm
  have w354601 : algebraMap (w080701.w702044 p) C.w482450.K
      ((x (b.v080867 v.1.2.2)).coeff 0 - (x (b.v080867 v.1.2.1)).coeff 0) ≠ 0 :=
    (_root_.map_ne_zero _).2 hρ
  have w346383 : (b.w560990 x.v711957).w384502 C.w482450 (.inr v) =
      (C.v854560 - algebraMap (w080701.w702044 p) C.w482450.K ((x (b.v080867 v.1.2.1)).coeff 0)) /
        algebraMap (w080701.w702044 p) C.w482450.K ((x (b.v080867 v.1.2.2)).coeff 0 - (x (b.v080867 v.1.2.1)).coeff 0) :=
    hb'.w095178 C.w482450 v
  have htT : C.v854560 = (b.w560990 x.v711957).w384502 C.w482450 (.inr v) *
      algebraMap (w080701.w702044 p) C.w482450.K ((x (b.v080867 v.1.2.2)).coeff 0 - (x (b.v080867 v.1.2.1)).coeff 0) +
        algebraMap (w080701.w702044 p) C.w482450.K ((x (b.v080867 v.1.2.1)).coeff 0) := by
    rw [w346383, div_mul_cancel₀ _ w354601, sub_add_cancel]
  have hadj : (w080701.w702044 p)⟮(b.w560990 x.v711957).w384502 C.w482450 (.inr v)⟯ =
      (w080701.w702044 p)⟮C.v854560⟯ := by
    refine le_antisymm ((adjoin_simple_le_iff).2 ?_) ((adjoin_simple_le_iff).2 ?_)
    · rw [w346383]
      exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
    · rw [htT]
      exact add_mem (mul_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
  have w414016 : algebraMap (w080701.w702044 p)⟮C.v854560⟯ C.w482450.K T =
      (b.w560990 x.v711957).w384502 C.w482450 (.inr v) := by
    rw [hT, map_div₀, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, w346383]
  have w902343 : w093574 (w080701.w702044 p) C.w482450.ξ ((b.w560990 x.v711957).w384502 C.w482450 (.inr v)) ≠ 0 :=
    (w646193 ((b.w560990 x.v711957).w605801 C.w482450)).1 (hb'.w646933 C.w482450 _)
  have w378312 : w093574 (w080701.w702044 p) C.w482450.ξ C.v854560 =
      algebraMap (w080701.w702044 p) C.w482450.K ((x (b.v080867 v.1.2.2)).coeff 0 - (x (b.v080867 v.1.2.1)).coeff 0) *
        w093574 (w080701.w702044 p) C.w482450.ξ ((b.w560990 x.v711957).w384502 C.w482450 (.inr v)) := by
    conv_lhs => rw [htT]
    rw [map_add, Derivation.leibniz, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
  have hμ : (b.w560990 x.v711957).w906116 C.w482450 (.inr v) = algebraMap (w080701.w702044 p)⟮C.v854560⟯ C.w482450.K
      (aeval T (w473284 (v370472.w252216 fun l => (x (b.v080867 l)).coeff 0) v)) := by
    rw [hb'.w402340, ← aeval_algebraMap_apply, w414016]
    rfl
  have w615437 := eq_div_of_mul_eq (pow_ne_zero _ w902343) (hb'.w811234 C.w482450 sc (.inr v) i)
  have w177911 := eq_div_of_mul_eq (pow_ne_zero _ w902343) (hb'.w811234 C.w482450 sc (.inr v) j)
  have hK : (b.w560990 x.v711957).w116414 C.w482450 sc (.inr v) (.inl i) ^ m *
      (b.w560990 x.v711957).w116414 C.w482450 sc (.inr v) (.inl j) =
      ((sc (.inl i) ^ m * sc (.inl j)) • (C.w404988 i ^ m * C.w404988 j) /
        w093574 (w080701.w702044 p) C.w482450.ξ C.v854560 ^ (p + 1)) *
      algebraMap (w080701.w702044 p)⟮C.v854560⟯ C.w482450.K
        (algebraMap (w080701.w702044 p) (w080701.w702044 p)⟮C.v854560⟯
          ((x (b.v080867 v.1.2.2)).coeff 0 - (x (b.v080867 v.1.2.1)).coeff 0) ^ (p + 1) *
          aeval T (w473284 (v370472.w252216 fun l => (x (b.v080867 l)).coeff 0) v) ^ (p + 1)) := by
    rw [map_mul, map_pow, map_pow, ← hμ, ← IsScalarTower.algebraMap_apply, w378312, w615437, w177911, Algebra.smul_def, ← hm]
    simp only [div_pow, mul_pow, ← pow_mul, pow_add, map_mul, map_pow, w404988]
    field_simp
  have w592256 : Algebra.trace (w080701.w702044 p)⟮C.v854560⟯ C.w482450.K
      ((b.w560990 x.v711957).w116414 C.w482450 sc (.inr v) (.inl i) ^ m *
        (b.w560990 x.v711957).w116414 C.w482450 sc (.inr v) (.inl j)) =
      C.w945758 (sc (.inl i) ^ m * sc (.inl j)) i j m *
        (algebraMap (w080701.w702044 p) (w080701.w702044 p)⟮C.v854560⟯
          ((x (b.v080867 v.1.2.2)).coeff 0 - (x (b.v080867 v.1.2.1)).coeff 0) ^ (p + 1) *
          aeval T (w473284 (v370472.w252216 fun l => (x (b.v080867 l)).coeff 0) v) ^ (p + 1)) := by
    rw [hK, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rfl
  apply (algebraMap (w080701.w702044 p)⟮C.v854560⟯ C.w482450.K).injective
  rw [mul_assoc, ← w592256, w449416 hadj.symm, hQ, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen, ← aeval_algebraMap_apply, w414016]

end w574486

end w439130.w250134
