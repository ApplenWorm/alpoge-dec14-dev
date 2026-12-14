import P.M91589

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w705092.v746865

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma w859825 {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K} (hx : x ∈ A) :
    x ∈ w730142 A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hx⟩

private lemma w061685 {A : Subalgebra k K} {q : PrimeSpectrum A} {x x' : K}
    (hx : x ∈ w730142 A q) (hx' : x' ∈ w730142 A q) : x * x' ∈ w730142 A q := by
  obtain ⟨s, hs, h⟩ := hx
  obtain ⟨s', hs', h'⟩ := hx'
  refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have e : ((s * s' : A) : K) * (x * x') = ((s : K) * x) * ((s' : K) * x') := by push_cast; ring
  rw [e]
  exact A.mul_mem h h'

private lemma w923669 {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K}
    (hx : x ∈ w730142 A q) (m : ℕ) : x ^ m ∈ w730142 A q := by
  induction m with
  | zero => simpa using w859825 (q := q) A.one_mem
  | succ m ih => rw [pow_succ]; exact w061685 ih hx

private lemma w210305 {R : Type} [CommRing R] {m : ℕ} (c : R) (y : Fin m → R) :
    w938749 (fun i => c * y i) = c ^ (∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, 1) * w938749 y := by
  simp only [w938749, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const, ← Finset.card_eq_sum_ones,
    Finset.prod_pow_eq_pow_sum]

private def w995988 (m d : ℕ) : Fin ((m + 1) * (d + 1) - 1 + 1) ≃ Fin (m + 1) × Fin (d + 1) :=
  (finCongr (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity)))).trans finProdFinEquiv.symm

private lemma w304324 (m d : ℕ) : w995988 m d 0 = (0, 0) :=
  (Equiv.eq_symm_apply _).mp (Fin.ext (by simp [w995988, finProdFinEquiv]))

private def w856699 (W : v827334 k K) {d : ℕ} (y : Fin (d + 2) → K) (hy : Function.Injective y)
    (h0 : y 0 = 0) (h1 : y 1 = 1) : v827334 k K where
  M := (W.M + 1) * (d + 1) - 1
  x j := W.x (w995988 W.M d j).1 * y (w995988 W.M d j).2.succ
  x_zero := by simp [w304324, W.x_zero, h1]
  x_ne j := mul_ne_zero (W.x_ne _) fun h => Fin.succ_ne_zero _ (hy (h.trans h0.symm))
  w501751 := by
    rw [eq_top_iff, ← W.w501751, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    apply IntermediateField.subset_adjoin
    exact ⟨(w995988 W.M d).symm (a, 0), by simp [h1]⟩

private def w688339 (m d : ℕ) (a : Fin (m + 1)) (i : Fin (d + 2)) :
    MvPolynomial (Fin ((m + 1) * (d + 1) - 1 + 1)) k :=
  Fin.cases 0 (fun i' => X ((w995988 m d).symm (a, i'))) i

private lemma w542657 (m d : ℕ) (a : Fin (m + 1)) (i : Fin (d + 2)) :
    (w688339 (k := k) m d a i).IsHomogeneous 1 := by
  cases i using Fin.cases with
  | zero => exact isHomogeneous_zero _ _ _
  | succ i => exact isHomogeneous_X _ _

theorem w478017 : w086014 := by
  intro w463900 k K _ _ _ _ n d y ⟨W⟩ w592256 hy h0 h1
  let Y₀ := w856699 W y hy h0 h1
  let D : ℕ := ∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, 1
  let g : Fin (W.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k := fun a => w938749 (w688339 W.M d a)
  have hx : ∀ a i, Y₀.x ((w995988 W.M d).symm (a, i)) = W.x a * y i.succ := fun a i => by
    simp [Y₀, w856699]
  have w573381 : ∀ a i, aeval Y₀.x (w688339 W.M d a i) = W.x a * y i := fun a i => by
    cases i using Fin.cases with
    | zero => simp only [w688339, Fin.cases_zero, h0, mul_zero]; exact map_zero _
    | succ i => simp only [w688339, Fin.cases_succ]; exact (aeval_X (R := k) Y₀.x _).trans (hx a i)
  have w107972 : ∀ a, aeval Y₀.x (g a) = W.x a ^ D * w938749 y := fun a => by
    rw [← w210305]
    simp only [g, w938749, map_prod]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [← w573381 a i, ← w573381 a j]
    exact map_sub _ _ _
  have w328243 : w938749 y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr
    fun j hj => sub_ne_zero.mpr (hy.ne (Finset.ne_of_mem_erase hj).symm)
  have hhom : ∀ a, (g a).IsHomogeneous D := fun a =>
    IsHomogeneous.prod _ _ _ fun i _ => IsHomogeneous.prod _ _ _ fun j _ =>
      (w542657 _ _ _ _).sub (w542657 _ _ _ _)
  obtain ⟨Y, hY⟩ := w463900 k K Y₀ n (W.M + 1) D g w592256 hhom
    ⟨0, by rw [w107972]; exact mul_ne_zero (pow_ne_zero _ (W.x_ne _)) w328243⟩
  refine ⟨Y, fun b => ⟨(hY b).1.formallySmooth, fun q hq => ?_⟩⟩
  obtain ⟨b₀, hle, hb⟩ := (hY b).2
  obtain ⟨z, e, c, hz, w477261, -, w974735, w127870⟩ := hb q hq
  set p := w995988 W.M d b₀
  have hxb : Y₀.x b₀ = W.x p.1 * y p.2.succ := by
    rw [← hx]; exact congrArg Y₀.x ((w995988 W.M d).symm_apply_apply b₀).symm
  have w352298 : y p.2.succ ≠ 0 := fun h => Fin.succ_ne_zero _ (hy (h.trans h0.symm))
  have hsub : ∀ j, Y₀.x j / Y₀.x b₀ ∈ w730142 (Y.w667821 b) q := fun j =>
    w859825 (hle (Algebra.subset_adjoin ⟨j, rfl⟩))
  have w502249 : ∀ j, y j / y p.2.succ ∈ w730142 (Y.w667821 b) q := fun j => by
    cases j using Fin.cases with
    | zero => rw [h0, zero_div]; exact w859825 (Subalgebra.zero_mem _)
    | succ j =>
      have := hsub ((w995988 W.M d).symm (p.1, j))
      rwa [hx, hxb, mul_div_mul_left _ _ (W.x_ne _)] at this
  have hw : ∀ a, W.x a / W.x p.1 ∈ w730142 (Y.w667821 b) q := fun a => by
    have := hsub ((w995988 W.M d).symm (a, p.2))
    rwa [hx, hxb, mul_div_mul_right _ _ w352298] at this
  have w269974 : w938749 (fun j => y j / y p.2.succ) = (y p.2.succ)⁻¹ ^ D * w938749 y := by
    rw [← w210305]; simp [div_eq_inv_mul]
  have w427851 : w938749 (fun j => y j / y p.2.succ) ≠ 0 := by
    rw [w269974]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero w352298)) w328243
  have hG : ∀ a, aeval Y₀.x (g a) / Y₀.x b₀ ^ D = (W.x a / W.x p.1) ^ D * w938749 (fun j => y j / y p.2.succ) :=
    fun a => by
      rw [w107972, hxb, w269974, div_pow, inv_pow, mul_pow]
      field_simp [W.x_ne a, W.x_ne p.1, w352298]
  refine ⟨z, e, fun i => ⟨(hz i).1, (hz i).2.1⟩, w477261, fun i => (hz i).2.2, p.2.succ, w352298, w502249, ?_, ?_⟩
  · have := w127870 p.1
    rwa [hG, div_self (W.x_ne _), one_pow, one_mul] at this
  · have := w061685 w974735 (w923669 (hw c) D)
    rw [hG] at this
    convert this using 1
    field_simp [W.x_ne c, W.x_ne p.1, w427851]

end w439130.w705092.v746865
