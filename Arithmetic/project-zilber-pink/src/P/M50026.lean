module
public import P.M91756
public import P.M75388

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g : ℕ}

private theorem w363772 : w912376 0 (1 : w034115 g) :=
  ⟨fun _ => 1, fun x => by rw [pow_zero, one_mul]; rfl⟩

private theorem w912376.v227210 {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (F : ι → w034115 g)
    (hF : ∀ i ∈ t, w912376 (deg i) (F i)) : w912376 (∑ i ∈ t, deg i) (∏ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact w363772
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem w912376.v078602 {ι : Type*} (t : Finset ι) {d : ℕ} (F : ι → w034115 g)
    (hF : ∀ i ∈ t, w912376 d (F i)) : w912376 d (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact w583883 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem w656840 (M : ℕ) (f : Frame g M) : w912376 (w277345 g) (w725268 M f) :=
  ⟨fun τ => w593078 M τ f, w629404 M f⟩

private theorem w912376.v172046 {d : ℕ} (n : ℤ) {F : w034115 g} (hF : w912376 d F) :
    w912376 d ((n : w034115 g) * F) := by
  have h := (w817499 (g := g) (n : ℂ)).mul hF
  rwa [map_intCast, zero_add] at h

theorem w542687 (M : ℕ) (n : (w935068 g 2 → w935068 g M) → ℤ) :
    w912376 (4 ^ g) (w692956 M n) := by
  refine w912376.v078602 _ _ fun σ _ => w912376.v172046 _ ?_
  have hσ : (w890875 M σ).1 = ∏ s, w252331 M (σ s) := by
    rw [w890875]
    exact SubmonoidClass.coe_finsetProd _ _
  have hc : (∑ _s : w935068 g 2, (1 : ℕ)) = 4 ^ g := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [hσ, ← hc]
  exact w912376.v227210 _ _ _ fun s _ => w246717 M (σ s)

private theorem w582753 {s : Finset ℕ} (E : ℕ) {F : ℕ → w034115 g}
    (hF : ∀ d ∈ s, w912376 (d + E) (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 := by
  classical
  choose! f hf using hF
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hτ : w137641 (w144437 x.1) := x.2
  have hp : (∑ d ∈ s, Polynomial.C (f d (w144437 x.1)) * Polynomial.X ^ (d + E)) = 0 := by
    refine Polynomial.funext fun κ => ?_
    obtain ⟨y, hy, w041011⟩ := w959643 hτ κ
    have h2 := map_sum (w439130.w056416.w999892.v080867 y) F s
    rw [h, map_zero] at h2
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum]
    refine Eq.trans ?_ h2.symm
    refine Finset.sum_congr rfl fun d' hd' => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    change _ = (F d').1 y
    rw [hf d' hd' y, hy, w041011, mul_comm]
  have hc := congrArg (fun p => Polynomial.coeff p (d + E)) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d (fun d' _ w713276 => ite_eq_right (by omega)) (fun hn => absurd hd hn), ite_eq_left rfl] at hc
  change (F d).1 x = 0
  rw [hf d hd x, hc, mul_zero]

theorem w912376.v450144 {s : Finset ℕ} {F : ℕ → w034115 g}
    (hF : ∀ d ∈ s, w912376 d (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 :=
  w582753 0 hF h

theorem w016911 {d : ℕ} {F : w034115 g} (hF : w912376 d F) :
    w677134 d (algebraMap (w034115 g) (w951984 g) F) :=
  ⟨0, F, 1, one_ne_zero, hF, w363772, by rw [map_one, mul_one]⟩

private theorem w188683 (d : ℕ) : w677134 d (0 : w951984 g) :=
  ⟨0, 0, 1, one_ne_zero, w583883 _, w363772, by rw [zero_mul, map_zero]⟩

private theorem w112546 : w677134 0 (1 : w951984 g) := by
  have h := w016911 (g := g) w363772
  rwa [map_one] at h

theorem w677134.mul {d e : ℕ} {x y : w951984 g} (hx : w677134 d x)
    (hy : w677134 e y) : w677134 (d + e) (x * y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', w519614, w446436⟩ := hy
  refine ⟨e₁ + e₂, P * P', Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul w519614, ?_⟩
  · convert hP.mul hP' using 1
    omega
  · rw [map_mul, map_mul, ← hxe, ← w446436]
    ring

theorem w677134.add {d : ℕ} {x y : w951984 g} (hx : w677134 d x)
    (hy : w677134 d y) : w677134 d (x + y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', w519614, w446436⟩ := hy
  refine ⟨e₁ + e₂, P * Q' + P' * Q, Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul w519614, ?_⟩
  · refine w912376.add ?_ ?_
    · convert hP.mul w519614 using 1
      omega
    · convert hP'.mul hQf using 1
      omega
  · rw [map_add, map_mul, map_mul, map_mul, ← hxe, ← w446436]
    ring

theorem w677134.v172046 {d : ℕ} (n : ℤ) {x : w951984 g} (hx : w677134 d x) :
    w677134 d ((n : w951984 g) * x) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hxe⟩ := hx
  exact ⟨e, (n : w034115 g) * P, Q, hQ, hP.v172046 n, hQf, by rw [map_mul, map_intCast, mul_assoc, hxe]⟩

private theorem w677134.v227210 {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (x : ι → w951984 g)
    (hx : ∀ i ∈ t, w677134 (deg i) (x i)) :
    w677134 (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact w112546
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem w677134.v078602 {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → w951984 g)
    (hx : ∀ i ∈ t, w677134 d (x i)) : w677134 d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact w188683 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem w677134.pow {w : ℕ} {x : w951984 g} (hx : w677134 w x) (n : ℕ) :
    w677134 (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact w112546
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

theorem w442569 {σ : Type*} {w : σ → ℕ} {x : σ → w951984 g}
    (hx : ∀ s, w677134 (w s) (x s)) {G : MvPolynomial σ ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : w677134 d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine w677134.v078602 _ _ fun m hm => ?_
  rw [eq_intCast]
  refine w677134.v172046 _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact w677134.v227210 _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact (hx i).pow (m i)

theorem w677134.v450144 {s : Finset ℕ} {x : ℕ → w951984 g}
    (hx : ∀ d ∈ s, w677134 d (x d)) (h : ∑ d ∈ s, x d = 0) : ∀ d ∈ s, x d = 0 := by
  classical
  choose! e P Q hQ hP hQf hxq using hx
  have hR : ∀ d ∈ s, w912376 (d + ∑ d' ∈ s, e d') (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    convert (hP d hd).mul (w912376.v227210 (s.erase d) e Q fun d' hd' =>
      hQf d' (Finset.mem_of_mem_erase hd')) using 1
    rw [← Finset.add_sum_erase s e hd]
    omega
  have hxR : ∀ d ∈ s, x d * algebraMap (w034115 g) (w951984 g) (∏ d' ∈ s, Q d') =
      algebraMap (w034115 g) (w951984 g) (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    rw [← Finset.mul_prod_erase s Q hd, map_mul, map_mul, ← mul_assoc, hxq d hd]
  have hsum : ∑ d ∈ s, P d * ∏ d' ∈ s.erase d, Q d' = 0 := by
    apply IsFractionRing.injective (w034115 g) (w951984 g)
    rw [map_sum, map_zero, ← Finset.sum_congr rfl hxR, ← Finset.sum_mul, h, zero_mul]
  have w307765 : algebraMap (w034115 g) (w951984 g) (∏ d' ∈ s, Q d') ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (w034115 g) (w951984 g))]
    exact Finset.prod_ne_zero_iff.mpr hQ
  intro d hd
  have hd' := hxR d hd
  rw [w582753 _ hR hsum d hd, map_zero] at hd'
  exact (mul_eq_zero.mp hd').resolve_right w307765

theorem w327363 {σ : Type*} {w : σ → ℕ} {x : σ → w951984 g}
    (hx : ∀ s, w677134 (w s) (x s)) {G : MvPolynomial σ ℤ} (hG : aeval x G = 0) (m : ℕ) :
    aeval x (weightedHomogeneousComponent w m G) = 0 := by
  classical
  have hsub : (Function.support fun n => weightedHomogeneousComponent w n G) ⊆
      ((G.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro n hn
    by_contra hnt
    exact hn (weightedHomogeneousComponent_eq_zero' n G fun d hd hdn =>
      hnt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdn⟩)))
  have hG' := sum_weightedHomogeneousComponent w G
  rw [finsum_eq_sum_of_support_subset _ hsub] at hG'
  have hsum : ∑ n ∈ G.support.image (Finsupp.weight w), aeval x (weightedHomogeneousComponent w n G) = 0 := by
    rw [← map_sum, hG', hG]
  by_cases hm : m ∈ G.support.image (Finsupp.weight w)
  · exact w677134.v450144
      (fun n _ => w442569 hx (weightedHomogeneousComponent_isWeightedHomogeneous n G)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m G fun d hd hdm => hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end w439130.w611278
