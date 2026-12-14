module
public import P.M76093
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w250134.w618655
open MvPolynomial w439130.V.w618655

section Taylor

variable {R : Type*} [CommRing R]

private def w607945 (f : Polynomial R) (a e : R) : R :=
  f.eval (a + e) - f.eval a - f.derivative.eval a * e

private theorem w612895 (f : Polynomial R) (a e e' : R) :
    ∃ t : R, w607945 f a e - w607945 f a e' =
      (e - e') * (f.derivative.eval (a + e') - f.derivative.eval a + t * (e - e')) := by
  obtain ⟨t, ht⟩ := f.binomExpansion (a + e') (e - e')
  refine ⟨t, ?_⟩
  rw [show a + e' + (e - e') = a + e by ring] at ht
  unfold w607945
  linear_combination ht

private theorem w070188 (f : Polynomial R) (a : R) {I J : Ideal R} {e e' : R}
    (w681963 : e' ∈ I) (w513829 : e - e' ∈ J) (hI : e - e' ∈ I) :
    w607945 f a e - w607945 f a e' ∈ J * I := by
  obtain ⟨t, ht⟩ := w612895 f a e e'
  rw [ht]
  refine Ideal.mul_mem_mul w513829 (I.add_mem ?_ (I.mul_mem_left _ hI))
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (a + e') a f.derivative
  rw [hc, add_sub_cancel_left]
  exact I.mul_mem_right _ w681963

private theorem w199905 (f : Polynomial R) (a : R) {I : Ideal R} {e : R} (he : e ∈ I) :
    w607945 f a e ∈ I := by
  have h := w070188 f a (J := I) (zero_mem I) (by rwa [sub_zero]) (by rwa [sub_zero])
  have h0 : w607945 f a 0 = 0 := by simp [w607945]
  rw [h0, sub_zero] at h
  exact Ideal.mul_le_left h

private theorem w047660 (f : Polynomial R) (a e : R) :
    w607945 f a e =
      ∑ n ∈ Finset.range f.natDegree, (Polynomial.taylor a f).coeff (n + 2) * e ^ (n + 2) := by
  have h := Polynomial.eval_eq_sum_range' (p := Polynomial.taylor a f) (n := f.natDegree + 2)
    (by rw [Polynomial.natDegree_taylor]; omega) e
  rw [Polynomial.taylor_eval, Finset.sum_range_succ', Finset.sum_range_succ',
    Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_one, add_comm e a] at h
  rw [w607945, h]
  simp only [pow_zero, pow_one, mul_one, zero_add]
  ring

private def w151896 (f : Polynomial R) (a w y : R) : ℕ → R
  | 0 => 0
  | k + 1 => -(w * (y + w607945 f a (w151896 f a w y k)))

variable (f : Polynomial R) (a w y : R) {I : Ideal R}

private theorem w888200 (hy : y ∈ I) (k : ℕ) : w151896 f a w y k ∈ I := by
  induction k with
  | zero => exact zero_mem I
  | succ k ih => exact neg_mem (I.mul_mem_left _ (add_mem hy (w199905 f a ih)))

private theorem w488501 (hy : y ∈ I) (k : ℕ) :
    w151896 f a w y (k + 1) - w151896 f a w y k ∈ I ^ (k + 1) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one]
    exact sub_mem (w888200 f a w y hy 1) (w888200 f a w y hy 0)
  | succ k ih =>
    have hQ := w070188 f a (w888200 f a w y hy k) ih
      (sub_mem (w888200 f a w y hy (k + 1)) (w888200 f a w y hy k))
    have h2 : w151896 f a w y (k + 2) =
        -(w * (y + w607945 f a (w151896 f a w y (k + 1)))) := rfl
    have h1 : w151896 f a w y (k + 1) = -(w * (y + w607945 f a (w151896 f a w y k))) :=
      rfl
    have key : w151896 f a w y (k + 2) - w151896 f a w y (k + 1) =
        -w * (w607945 f a (w151896 f a w y (k + 1)) -
          w607945 f a (w151896 f a w y k)) := by
      linear_combination h2 - h1
    rw [key, pow_succ]
    exact Ideal.mul_mem_left _ _ hQ

private theorem w886309 (hy : y ∈ I) (m : ℕ) :
    f.eval (a + w151896 f a w y (m + 1)) - f.eval a + y ∈
      I ^ (m + 1) ⊔ Ideal.span {f.derivative.eval a * w - 1} := by
  have hQ := w070188 f a (w888200 f a w y hy m)
    (w488501 f a w y hy m)
    (sub_mem (w888200 f a w y hy (m + 1)) (w888200 f a w y hy m))
  have key : ∀ e e' : R, e' = -(w * (y + w607945 f a e)) →
      f.eval (a + e') - f.eval a + y = (w607945 f a e' - w607945 f a e) +
        (f.derivative.eval a * w - 1) * -(y + w607945 f a e) := by
    intro e e' w681963
    unfold w607945 at w681963 ⊢
    linear_combination f.derivative.eval a * w681963
  rw [key (w151896 f a w y m) (w151896 f a w y (m + 1)) rfl]
  refine add_mem (Ideal.mem_sup_left ((Ideal.mul_le_left : I ^ (m + 1) * I ≤ I ^ (m + 1)) hQ))
    (Ideal.mem_sup_right ?_)
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self (f.derivative.eval a * w - 1))

end Taylor

section Weight

open scoped Pointwise

variable {ι κ : Type} [Fintype κ]

private def w102021 (c : ℕ) (a b : ℤ) : Set (ι ⊕ Option κ →₀ ℕ) :=
  {m | (m (.inr none) : ℤ) + a ≤ 2 * ∑ i, (m (.inr (some i)) : ℤ) ∧
    (m.degree : ℤ) + b ≤ 2 * c * ∑ i, (m (.inr (some i)) : ℤ)}

private theorem w653385 (c : ℕ) (a b a' b' : ℤ) :
    w102021 (ι := ι) (κ := κ) c a b + w102021 (ι := ι) (κ := κ) c a' b' ⊆
      w102021 c (a + a') (b + b') := by
  rintro _ ⟨m, hm, m', hm', rfl⟩
  simp only [w102021, Set.mem_ofPred_eq, Finsupp.coe_add, Pi.add_apply, map_add, Nat.cast_add,
    Finset.sum_add_distrib] at hm hm' ⊢
  constructor <;> linarith [hm.1, hm.2, hm'.1, hm'.2]

private theorem w809965 {c : ℕ} {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b' ≤ b) :
    w102021 (ι := ι) (κ := κ) c a b ⊆ w102021 (ι := ι) (κ := κ) c a' b' :=
  fun _ hm => ⟨by linarith [hm.1], by linarith [hm.2]⟩

variable {c : ℕ}

private theorem w271463 {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b' ≤ b)
    {P : MvPolynomial (ι ⊕ Option κ) ℤ} (hP : P ∈ restrictSupport ℤ (w102021 c a b)) :
    P ∈ restrictSupport ℤ (w102021 c a' b') :=
  restrictSupport_mono ℤ (w809965 ha hb) hP

private theorem w491240 {a b a' b' : ℤ} {P Q : MvPolynomial (ι ⊕ Option κ) ℤ}
    (hP : P ∈ restrictSupport ℤ (w102021 c a b))
    (hQ : Q ∈ restrictSupport ℤ (w102021 c a' b')) :
    P * Q ∈ restrictSupport ℤ (w102021 c (a + a') (b + b')) := by
  refine restrictSupport_mono ℤ (w653385 c a b a' b') ?_
  rw [restrictSupport_add]
  exact Submodule.mul_mem_mul hP hQ

private theorem w635030 {a b : ℤ} {m : ι ⊕ Option κ →₀ ℕ} (hm : m ∈ w102021 c a b) :
    monomial m (1 : ℤ) ∈ restrictSupport ℤ (w102021 c a b) :=
  (monomial_mem_restrictSupport ℤ).2 (Or.inl hm)

private theorem w018307 : (1 : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (w102021 c 0 0) :=
  w635030 (by simp [w102021])

private theorem w897779 {a b : ℤ} {P : MvPolynomial (ι ⊕ Option κ) ℤ}
    (hP : P ∈ restrictSupport ℤ (w102021 c a b)) (n : ℕ) :
    P ^ n ∈ restrictSupport ℤ (w102021 c (n * a) (n * b)) := by
  induction n with
  | zero => simpa using w018307
  | succ n ih =>
    rw [pow_succ]
    convert w491240 ih hP using 3 <;> push_cast <;> ring

private theorem w171949 {β : Type} {d : ℕ} (s : Finset β)
    (f : β → MvPolynomial (ι ⊕ Option κ) ℤ)
    (hf : ∀ i ∈ s, f i ∈ restrictSupport ℤ (w102021 c 0 (-d))) :
    ∏ i ∈ s, f i ∈ restrictSupport ℤ (w102021 c 0 (-(s.card * d : ℕ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w018307
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    convert w491240 (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) using 3 <;> push_cast
    ring

private theorem w776261 (i : κ) : (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (w102021 c 2 (2 * c - 1)) := by
  classical
  refine w635030 ?_
  simp [w102021, Finsupp.single_apply]

private theorem w141483 : (X (.inr none) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (w102021 c (-1) (-1)) := by
  classical
  refine w635030 ?_
  simp [w102021]

private theorem w265501 (l : ι) : (X (.inl l) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (w102021 c 0 (-1)) := by
  classical
  refine w635030 ?_
  simp [w102021]

private theorem w583776 {α : Type} (f : α → ι) (P : MvPolynomial α ℤ) :
    rename (fun x => (Sum.inl (f x) : ι ⊕ Option κ)) P ∈
      restrictSupport ℤ (w102021 c 0 (-(P.totalDegree : ℤ))) := by
  classical
  rw [mem_restrictSupport_iff]
  intro m hm
  have w573381 : m (.inr none) = 0 := by
    by_contra h
    have := vars_rename _ P ((mem_vars_iff_mem_support _).2 ⟨m, hm, Finsupp.mem_support_iff.2 h⟩)
    simp at this
  have hd : m.degree ≤ P.totalDegree :=
    (le_totalDegree hm).trans (totalDegree_rename_le _ P)
  have hs : 0 ≤ ∑ i, (m (.inr (some i)) : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hc : 0 ≤ (c : ℤ) * ∑ i, (m (.inr (some i)) : ℤ) := mul_nonneg (Nat.cast_nonneg _) hs
  refine ⟨by simp [w573381]; linarith, ?_⟩
  have : (m.degree : ℤ) ≤ P.totalDegree := by exact_mod_cast hd
  linarith

end Weight

section w991617

variable {ι : Type}

private theorem w093996 {T : Finset ι} (q : Polynomial (MvPolynomial T ℤ)) (x : ι) :
    w157710 (fun t : T => (X t.1 : MvPolynomial ι ℤ)) (X x) q =
      aeval (fun o : Option T => o.elim (X x) fun t => X t.1) ((optionEquivLeft ℤ T).symm q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [w157710, map_add, Polynomial.eval₂_add] at *; rw [hp, hq]
  | monomial n r =>
    simp [w157710, optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, bind₁_rename,
      Function.comp_def]
    rfl

private theorem w932393 {T : Finset ι} {b : ℕ} {q : Polynomial (MvPolynomial T ℤ)}
    (hq : w596923 b q) (x : ι) :
    v992012 (4 * b + 2) (w157710 (fun t : T => (X t.1 : MvPolynomial ι ℤ)) (X x) q) := by
  obtain ⟨-, -, hX, -⟩ := w951798 ι ι 1 1 0 0
  have h0 : v992012 (2 * b + 1) ((optionEquivLeft ℤ T).symm q) :=
    (w951798 T ι b b 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      ((optionEquivLeft ℤ T).symm q) (by rwa [AlgEquiv.apply_symm_apply])
  have h1 := (w951798 (Option T) ι (2 * b + 1) 1 ((optionEquivLeft ℤ T).symm q) 0
    ).2.2.2.2.2.2.2.2.2.2.2.1 h0
    (fun o : Option T => o.elim (X x) fun t => X t.1) (fun o => by cases o <;> exact hX _)
  rw [w093996]
  convert h1 using 1
  ring

private theorem w008342 {σ : Type} {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : w596923 g q) : w596923 (2 * g) (Polynomial.derivative q) := by
  obtain ⟨-, w579418, -, hC, -, -, hmul, -⟩ := w951798 σ σ g g (q.coeff 0) (q.coeff 0)
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ g
  · have hC' : v992012 g ((k : MvPolynomial σ ℤ) + 1) := by
      have := hC ((k + 1 : ℕ) : ℤ) (by
        rw [Int.natAbs_natCast]
        exact hk.trans (Nat.lt_two_pow_self).le)
      simpa using this
    have := (w951798 σ σ g g (q.coeff (k + 1)) ((k : MvPolynomial σ ℤ) + 1)).2.2.2.2.2.2.1
      (hq.2 _) hC'
    rwa [two_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact (w951798 σ σ (2 * g) 0 0 0).2.1

end w991617

namespace v810778

variable {ι : Type} [Fintype ι] [DecidableEq ι] (𝒟 : v810778 ι)

private def w962989 (l : {l // l ∉ 𝒟.T}) :
    Polynomial (MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ) :=
  (𝒟.ν l).map (rename fun t : 𝒟.T => (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T})).toRingHom

omit [Fintype ι] [DecidableEq ι] in
private theorem w814270 (φ : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ)
    (hφ : ∀ t : 𝒟.T, φ (X t.1) = X (.inl t.1)) (q : Polynomial (MvPolynomial 𝒟.T ℤ))
    (x : MvPolynomial ι ℤ) :
    φ (w157710 (fun t : 𝒟.T => X t.1) x q) =
      (q.map (rename fun t : 𝒟.T =>
        (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T})).toRingHom).eval (φ x) := by
  have h : φ.comp (aeval fun t : 𝒟.T => (X t.1 : MvPolynomial ι ℤ)) =
      rename fun t : 𝒟.T => (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T}) := by
    rw [comp_aeval]
    ext t
    simp [hφ]
  rw [w157710, Polynomial.eval_map, ← h]
  exact Polynomial.hom_eval₂ q _ φ.toRingHom x

omit [Fintype ι] [DecidableEq ι] in
private theorem w698280 (l : {l // l ∉ 𝒟.T}) :
    rename Sum.inl (𝒟.rel l) = (𝒟.w962989 l).eval (X (.inl l.1)) := by
  rw [rel, w814270 𝒟 (rename Sum.inl) (fun t => rename_X _ _), rename_X, w962989]

private def w810337 (l : {l // l ∉ 𝒟.T}) : MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  ∏ l' ∈ Finset.univ.erase l, (𝒟.w962989 l').derivative.eval (X (.inl l'.1))

private theorem w578019 (l : {l // l ∉ 𝒟.T}) :
    (𝒟.w962989 l).derivative.eval (X (.inl l.1)) * 𝒟.w810337 l = rename Sum.inl 𝒟.v511422 := by
  rw [w810337, Finset.mul_prod_erase _
    (fun l' => (𝒟.w962989 l').derivative.eval (X (.inl l'.1))) (Finset.mem_univ l), v511422,
    map_prod]
  refine Finset.prod_congr rfl fun l' _ => ?_
  rw [w814270 𝒟 (rename Sum.inl) (fun t => rename_X _ _), rename_X, w962989,
    Polynomial.derivative_map]

private def w738913 (N : ℕ) (l : {l // l ∉ 𝒟.T}) :
    MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  w151896 (𝒟.w962989 l) (X (.inl l.1)) (X (.inr none) * 𝒟.w810337 l)
    (X (.inr (some l))) N

private def v805014 (N : ℕ) (i : ι) : MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  if h : i ∈ 𝒟.T then 0 else 𝒟.w738913 N ⟨i, h⟩

private theorem w222027 (N : ℕ) (l : {l // l ∉ 𝒟.T}) :
    aeval (fun i => X (.inl i) + 𝒟.v805014 N i) (𝒟.rel l) =
      (𝒟.w962989 l).eval (X (.inl l.1) + 𝒟.w738913 N l) := by
  have hc : 𝒟.v805014 N l.1 = 𝒟.w738913 N l := by simp [v805014, l.2]
  rw [rel, w814270 𝒟 (aeval _) (fun t => by simp [v805014, t.2]), aeval_X, hc,
    w962989]

end v810778

namespace v810778

variable {ι : Type} [Fintype ι] [DecidableEq ι] (𝒟 : v810778 ι)

private theorem w892803 (c : ℕ) {g : ℕ} (l : {l // l ∉ 𝒟.T})
    (hν : w596923 g (𝒟.ν l)) (n : ℕ) :
    (Polynomial.taylor (X (.inl l.1)) (𝒟.w962989 l)).coeff n ∈
      restrictSupport ℤ (w102021 c 0 (-(2 * g + 1 : ℕ))) := by
  rw [Polynomial.taylor_coeff, Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Submodule.sum_mem _ fun e he => ?_
  have w681963 : e ≤ g := (Polynomial.le_natDegree_of_mem_supp e he).trans
    ((Polynomial.natDegree_hasseDeriv_le _ n).trans
      ((Nat.sub_le _ _).trans ((Polynomial.natDegree_map_le ..).trans hν.1)))
  have hc : ((𝒟.ν l).coeff (e + n)).totalDegree ≤ g := (hν.2 (e + n)).1
  rw [Polynomial.hasseDeriv_coeff, w962989, Polynomial.coeff_map, ← nsmul_eq_mul]
  have h1 := w271463 (c := c) (b' := -(g : ℤ)) le_rfl (by omega)
    (w583776 (κ := {l // l ∉ 𝒟.T}) (c := c) Subtype.val ((𝒟.ν l).coeff (e + n)))
  have h2 := w897779 (w265501 (κ := {l // l ∉ 𝒟.T}) (c := c) l.1) e
  exact w271463 (by simp) (by push_cast; omega) (w491240 (nsmul_mem h1 _) h2)

private theorem w498328 (c : ℕ) {g : ℕ} (hg : 𝒟.v686540 g)
    (l : {l // l ∉ 𝒟.T}) : X (.inr none) * 𝒟.w810337 l ∈
      restrictSupport ℤ (w102021 c (-1) (-1 - (g * (2 * g + 1) : ℕ))) := by
  have hcard : (Finset.univ.erase l).card ≤ g :=
    (Finset.card_erase_le.trans (Finset.card_univ.trans_le (Fintype.card_subtype_le _))).trans
      hg.card_le
  have hp := w171949 (c := c) (d := 2 * g + 1) (Finset.univ.erase l)
      (fun l' => (𝒟.w962989 l').derivative.eval (X (.inl l'.1))) fun l' _ => by
    rw [← Polynomial.taylor_coeff_one]
    exact 𝒟.w892803 c l' (hg.bounded l') 1
  have hle : ((Finset.univ.erase l).card * (2 * g + 1) : ℕ) ≤ g * (2 * g + 1) :=
    Nat.mul_le_mul_right _ hcard
  refine w271463 (by simp) ?_ (w491240 w141483 hp)
  have : (((Finset.univ.erase l).card * (2 * g + 1) : ℕ) : ℤ) ≤ (g * (2 * g + 1) : ℕ) := by
    exact_mod_cast hle
  linarith

private theorem w494156 {g : ℕ} (hg : 𝒟.v686540 g) (l : {l // l ∉ 𝒟.T})
    (k : ℕ) : 𝒟.w738913 k l ∈ restrictSupport ℤ
      (w102021 (2 * g + 2 + g * (2 * g + 1)) 1 (2 * g + 2 + g * (2 * g + 1) : ℕ)) := by
  set c := 2 * g + 2 + g * (2 * g + 1) with hc
  induction k with
  | zero => exact zero_mem _
  | succ k ih =>
    have hy := w271463 (c := c) (b' := 2 * c - (2 * g + 1 : ℕ)) le_rfl (by push_cast; omega)
      (w776261 (ι := ι) (c := c) l)
    have htail : w607945 (𝒟.w962989 l) (X (.inl l.1)) (𝒟.w738913 k l) ∈
        restrictSupport ℤ (w102021 c 2 (2 * c - (2 * g + 1 : ℕ))) := by
      rw [w047660]
      refine Submodule.sum_mem _ fun n _ => ?_
      have hp := w271463 (a' := 2) (b' := 2 * c) (by push_cast; omega)
        (by push_cast; nlinarith) (w897779 ih (n + 2))
      exact w271463 (by simp) (by push_cast; omega)
        (w491240 (𝒟.w892803 c l (hg.bounded l) (n + 2)) hp)
    refine neg_mem (w271463 (by simp) ?_
      (w491240 (𝒟.w498328 c hg l) (add_mem hy htail)))
    push_cast
    linarith

private theorem w716832 {g : ℕ} (hg : 𝒟.v686540 g) {c : ℕ}
    (hc : 2 * (2 * g + 2 + g * (2 * g + 1)) ≤ c) : w907463 𝒟.rel 𝒟.v511422 c := by
  intro N
  refine ⟨𝒟.v805014 N, fun l m hm => ?_, fun i => ?_⟩
  · unfold v805014 at hm
    split_ifs at hm with h
    · simp at hm
    obtain ⟨h1, h2⟩ := ((mem_restrictSupport_iff ℤ).1 (𝒟.w494156 hg ⟨l, h⟩ N)) hm
    have hx : ∑ l', m (.inl l') ≤ m.degree := by
      rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
      exact Nat.le_add_right _ _
    rw [← Nat.cast_sum] at h1 h2
    set j := ∑ i, m (.inr (some i))
    refine ⟨by omega, by omega, ?_⟩
    have hcj : 2 * (2 * g + 2 + g * (2 * g + 1)) * j ≤ c * j := Nat.mul_le_mul_right _ hc
    have h3 : (m.degree : ℤ) ≤ (2 * (2 * g + 2 + g * (2 * g + 1)) * j : ℕ) := by
      push_cast at h2 ⊢
      nlinarith
    have h4 : m.degree ≤ 2 * (2 * g + 2 + g * (2 * g + 1)) * j := by exact_mod_cast h3
    omega
  · rw [w222027, w698280]
    rcases N with _ | m
    · simp
    have h := w886309 (𝒟.w962989 i) (X (.inl i.1)) (X (.inr none) * 𝒟.w810337 i)
      (X (.inr (some i))) (I := Ideal.span (Set.range fun i => X (.inr (some i))))
      (Ideal.subset_span ⟨i, rfl⟩) m
    rw [mul_left_comm, 𝒟.w578019 i] at h
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact h

private theorem w888995 {g : ℕ} (hg : 𝒟.v686540 g) (l : {l // l ∉ 𝒟.T}) :
    v992012 (4 * g + 2) (𝒟.rel l) :=
  w932393 (hg.bounded l) l.1

private theorem w545490 {g : ℕ} (hg : 𝒟.v686540 g) : v992012 (g * (8 * g + 2)) 𝒟.v511422 := by
  have h := ((w951798 ι {l // l ∉ 𝒟.T} (4 * (2 * g) + 2) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    Finset.univ _ fun l _ => w932393 (w008342 (hg.bounded l)) l.1).2
  refine (w951798 ι ι _ _ 𝒟.v511422 0).1 ?_ h
  rw [Finset.card_univ]
  exact Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hg.card_le) (by omega)

private theorem w258324 {g : ℕ} (hg : 𝒟.v686540 g) : v992012 (g * g) 𝒟.lead := by
  have h := ((w951798 ι {l // l ∉ 𝒟.T} g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
    fun l _ => (w951798 𝒟.T ι g 0 (𝒟.ν l).leadingCoeff 0).2.2.2.2.2.2.2.2.2.1
      ((hg.bounded l).2 _) Subtype.val).2
  refine (w951798 ι ι _ _ 𝒟.lead 0).1 ?_ h
  rw [Finset.card_univ]
  exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans hg.card_le)

end v810778

private theorem w499395 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    8 * g * g + 8 * g + 4 ≤ G' g := by
  obtain ⟨⟨-, hG⟩, hG'⟩ := hL
  have w759487 : ∀ b, b ≤ G b := fun b =>
    (Nat.le_succ_of_le (Nat.le_succ b)).trans ((Nat.le_self_pow (by omega) _).trans (hG b))
  have w832365 : G g ≤ G' g := by
    refine le_trans ?_ (hG' g)
    rw [show 99 = 98 + 1 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le w759487 98 (G g)
  refine le_trans ?_ ((hG g).trans w832365)
  rcases g with _ | g
  · norm_num
  have h3 : (g + 1 + 2) ^ 3 ≤ (g + 1 + 2) ^ (g + 1 + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 8 * (g + 1) * (g + 1) + 8 * (g + 1) + 4 ≤ (g + 1 + 2) ^ 3 := by
    ring_nf
    nlinarith [sq_nonneg g]
  exact h4.trans h3

theorem w706178 : w752548 := by
  intro G G' hL ι _ _ 𝒟 g hg
  have hB := w499395 hL g
  refine ⟨𝒟.w716832 hg (by nlinarith), fun l => ?_, ?_, ?_⟩
  · exact (w951798 ι ι _ _ (𝒟.rel l) 0).1 (by nlinarith) (𝒟.w888995 hg l)
  · exact (w951798 ι ι _ _ 𝒟.v511422 0).1 (by nlinarith) (𝒟.w545490 hg)
  · exact (w951798 ι ι _ _ 𝒟.lead 0).1 (by nlinarith) (𝒟.w258324 hg)

end w439130.w250134.w618655
