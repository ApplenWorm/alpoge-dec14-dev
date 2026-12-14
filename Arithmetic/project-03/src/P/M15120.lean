import P.M76093
import P.M73302

noncomputable section
namespace w439130.w250134.w618655
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.w618655
open w439130.w966260.v542217 (w007973)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem w613098 (x : WittVector p R) :
    eval₂Hom (Int.castRingHom R) ![x.coeff 0, 0] (w439130.D.w183744 p) = 0 := by
  have h := w439130.D.w059716 p x 0
  simp only [add_zero, WittVector.zero_coeff] at h
  linear_combination -h

private theorem w439126 [CharP R p] (P : Polynomial (WittVector p R))
    (θ : WittVector p R) :
    (P.eval θ).coeff 1 = (P.eval (WittVector.teichmuller p (θ.coeff 0))).coeff 1 +
      (P.derivative.eval θ).coeff 0 ^ p * θ.coeff 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨e, he⟩ : ∃ e, e = WittVector.teichmuller p (θ.coeff 0) := ⟨_, rfl⟩
  rw [← he]
  have he0 : e.coeff 0 = θ.coeff 0 := by rw [he, WittVector.teichmuller_coeff_zero]
  have he1 : e.coeff 1 = 0 := by rw [he, WittVector.teichmuller_coeff_pos p _ 1 one_pos]
  have w767044 : (θ - e).coeff 0 = 0 := by
    simp only [← WittVector.constantCoeff_apply, map_sub]
    simp only [WittVector.constantCoeff_apply, he0, sub_self]
  have w420040 : (θ - e).coeff 1 = θ.coeff 1 := by
    have h := w439130.D.w059716 p e (θ - e)
    rw [add_sub_cancel, w767044, w613098, he1] at h
    linear_combination -h
  have hd : (P.derivative.eval e).coeff 0 = (P.derivative.eval θ).coeff 0 := by
    simp only [← WittVector.constantCoeff_apply, ← Polynomial.eval₂_at_apply]
    simp only [WittVector.constantCoeff_apply, he0]
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P e (θ - e)
  rw [add_sub_cancel] at hk
  have w055743 : (P.derivative.eval e * (θ - e)).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, w767044, mul_zero]
  have hb1 : (P.derivative.eval e * (θ - e)).coeff 1 =
      (P.derivative.eval θ).coeff 0 ^ p * θ.coeff 1 := by
    rw [w439130.D.v560718, w767044, w420040, hd, zero_pow hp0, zero_mul, add_zero]
  have w532320 : (k * (θ - e) ^ 2).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, pow_two, WittVector.mul_coeff_zero, w767044, zero_mul, mul_zero]
  have w578897 : (k * (θ - e) ^ 2).coeff 1 = 0 := by
    rw [w439130.D.v560718, pow_two, w439130.D.v560718, WittVector.mul_coeff_zero, w767044]
    simp [hp0]
  rw [hk, w439130.D.w059716, w578897, w532320, w613098, w439130.D.w059716, w055743,
    w613098, hb1]
  ring

variable {L : Type} (A : Subring R)

private theorem w561725 {x : L → R} (hx : ∀ l, x l ∈ A) (F : MvPolynomial L ℤ) :
    aeval x F ∈ A := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa using A.add_mem hf hg
  | mul_X f l hf => simpa using A.mul_mem hf (hx l)

private theorem w875907 {x : L → WittVector p R} (hx : ∀ l j, (x l).coeff j ∈ A)
    (F : MvPolynomial L ℤ) (j : ℕ) : (aeval x F).coeff j ∈ A := by
  let y : L → WittVector p A := fun l ↦ WittVector.mk p fun j ↦ ⟨(x l).coeff j, hx l j⟩
  have hy : x = fun l ↦ WittVector.map A.subtype (y l) := by
    funext l
    ext j
    simp [y, WittVector.map_coeff]
  have h : aeval x F = WittVector.map A.subtype (aeval y F) := by
    rw [hy]
    exact (DFunLike.congr_fun (comp_aeval y (WittVector.map (p := p) A.subtype).toIntAlgHom) F).symm
  rw [h, WittVector.map_coeff]
  exact ((aeval y F).coeff j).2

private theorem w652361 {t : R} (ht : t ∈ A) (j : ℕ) :
    (WittVector.teichmuller p t).coeff j ∈ A := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rwa [WittVector.teichmuller_coeff_zero]
  · rw [WittVector.teichmuller_coeff_pos p t j hj]
    exact A.zero_mem

private theorem w692738 (x : L → WittVector p R) (F : MvPolynomial L ℤ) :
    (aeval x F).coeff 0 = aeval (fun l ↦ (x l).coeff 0) F := by
  rw [← WittVector.constantCoeff_apply]
  exact DFunLike.congr_fun (comp_aeval x (WittVector.constantCoeff (p := p) (R := R)).toIntAlgHom) F

end Witt


section w289150
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

private def w290283 (T : Finset ι) : Set (v973332 fun _ : ι ↦ 2) := {v | v.1.1 ∈ T ∨ v.1.2 = 0}

omit [Fact p.Prime] in
private theorem w995281 (l : ι) (j : ℕ) (hj : j < 2) :
    (w317477 p (fun _ : ι ↦ 2) K l).coeff j = X ⟨(l, j), hj⟩ := by
  rw [w317477, WittVector.coeff_mk, dite_eq_left_of_eq_true (eq_true hj)]

omit [Fact p.Prime] in
private theorem w104776 {T : Finset ι} {l : ι} (hl : l ∈ T) (j : ℕ) :
    (w317477 p (fun _ : ι ↦ 2) K l).coeff j ∈ supported K (w290283 T) := by
  rw [w317477, WittVector.coeff_mk]
  split_ifs
  · exact X_mem_supported.2 (Or.inl hl)
  · exact zero_mem _

private theorem w519029 {T : Finset ι} {R : Type} [CommRing R] (x : ι → R) (l : ι)
    (q : Polynomial (MvPolynomial T ℤ)) :
    aeval x (w157710 (fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)) (X l) q) =
      (q.map (aeval fun i : T ↦ x i.1).toRingHom).eval (x l) := by
  rw [w157710, Polynomial.eval_map]
  change (aeval x).toRingHom (q.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun F ↦ by
      induction F using MvPolynomial.induction_on <;> simp_all
  · exact aeval_X _ _

private theorem w340911 (T : Finset ι) (f : MvPolynomial ι ℤ) :
    w899055 p K f ∈ supported K (w290283 T) := by
  rw [w899055, w418905, w692738]
  refine Subalgebra.pow_mem _ (w561725 (supported K _).toSubring (fun l ↦ ?_) f) p
  rw [w995281 p K l 0 two_pos]
  exact X_mem_supported.2 (Or.inr rfl)

private theorem w016628 [CharP K p] (𝒟 : v810778 ι)
    (v : v973332 fun _ : ι ↦ 2) (w573381 : v.1.1 ∉ 𝒟.T) (h1 : v.1.2 = 1) :
    (w418905 p K (𝒟.rel ⟨v.1.1, w573381⟩)).coeff 1 - w899055 p K (w157710
      (fun i : 𝒟.T ↦ X i.1) (X v.1.1) (Polynomial.derivative (𝒟.ν ⟨v.1.1, w573381⟩))) * X v ∈
      supported K (w290283 𝒟.T) := by
  classical
  obtain ⟨⟨l, j⟩, hj⟩ := v
  dsimp only at w573381 h1 ⊢
  subst h1
  have hrel : w418905 p K (𝒟.rel ⟨l, w573381⟩) = ((𝒟.ν ⟨l, w573381⟩).map
      (aeval fun i : 𝒟.T ↦ w317477 p (fun _ : ι ↦ 2) K i.1).toRingHom).eval
        (w317477 p (fun _ : ι ↦ 2) K l) := w519029 _ _ _
  rw [hrel, w899055, w418905, w519029, ← Polynomial.derivative_map,
    ← w995281 p K l 1 one_lt_two, w439126, add_sub_cancel_right]
  set t := WittVector.teichmuller p ((w317477 p (fun _ : ι ↦ 2) K l).coeff 0)
  let y : ι → WittVector p (w007973 K 2 ι) := fun i ↦
    if i = l then t else if i ∈ 𝒟.T then w317477 p (fun _ : ι ↦ 2) K i else 0
  have hT : (fun i : 𝒟.T ↦ y i.1) = fun i ↦ w317477 p (fun _ : ι ↦ 2) K i.1 :=
    funext fun i ↦ by simp [y, ne_of_mem_of_not_mem i.2 w573381, i.2]
  have hy : ((𝒟.ν ⟨l, w573381⟩).map (aeval fun i : 𝒟.T ↦ w317477 p (fun _ : ι ↦ 2) K i.1).toRingHom).eval t =
      aeval y (𝒟.rel ⟨l, w573381⟩) := by
    rw [v810778.rel, w519029, hT]
    simp [y]
  rw [hy]
  refine w875907 (supported K _).toSubring (fun i k ↦ ?_) _ 1
  simp only [y]
  split_ifs with hl hT'
  · refine w652361 _ ?_ k
    rw [w995281 p K l 0 two_pos]
    exact X_mem_supported.2 (Or.inr rfl)
  · exact w104776 p K hT' k
  · simp

end w289150


section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private theorem w369182 {T : Finset ι} (l : ι) {q : Polynomial (MvPolynomial T ℤ)}
    {g : ℕ} (hq : q.natDegree ≤ g) (hc : ∀ k, (q.coeff k).totalDegree ≤ g) :
    (w157710 (fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)) (X l) q).totalDegree ≤ 2 * g := by
  rw [w157710, Polynomial.eval₂_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk : k ≤ g := by have := Finset.mem_range.1 hk; omega
  have h1 : ((aeval fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)).toRingHom (q.coeff k)).totalDegree ≤
      g := by
    have e (F : MvPolynomial T ℤ) : (aeval fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)).toRingHom F =
        rename Subtype.val F := by
      induction F using MvPolynomial.induction_on <;> simp_all
    rw [e]
    exact (totalDegree_rename_le _ _).trans (hc k)
  have h2 : ((X l : MvPolynomial ι ℤ) ^ k).totalDegree ≤ k :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  calc _ ≤ _ := totalDegree_mul _ _
    _ ≤ g + k := add_le_add h1 h2
    _ ≤ 2 * g := by omega

private theorem w112638 {T : Type} {q : Polynomial (MvPolynomial T ℤ)} {g : ℕ}
    (hq : q.natDegree ≤ g) (hc : ∀ k, (q.coeff k).totalDegree ≤ g) :
    (Polynomial.derivative q).natDegree ≤ g ∧
      ∀ k, ((Polynomial.derivative q).coeff k).totalDegree ≤ g := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by omega), fun k ↦ ?_⟩
  rw [Polynomial.coeff_derivative]
  have h : ((k : MvPolynomial T ℤ) + 1).totalDegree = 0 := by
    rw [show ((k : MvPolynomial T ℤ) + 1) = C ((k : ℤ) + 1) by simp]
    exact totalDegree_C _
  exact (totalDegree_mul _ _).trans (by rw [h, add_zero]; exact hc _)

variable (p K) in
private theorem w747159 [CharP K p] (hC : w856342) {f : MvPolynomial ι ℤ} {c : ℕ}
    (hf : f.totalDegree ≤ c) :
    w899055 p K f ∈ w271546 p (fun _ : ι ↦ 2) K 1 c ∧
      (w418905 p K f).coeff 1 ∈ w271546 p (fun _ : ι ↦ 2) K 1 c := by
  obtain ⟨h0, h1⟩ := (hC p K ι f).1 c 1 1 hf zero_le_one fun _ ↦ le_rfl
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := w539713 h0 p
  rw [show (p : ℝ) * (c * 1 / p) = c by field_simp] at h
  exact ⟨h, by simpa using h1⟩

private theorem w579604 {Q : w007973 K 2 ι} {a b : ℝ} (h : Q ∈ w271546 p (fun _ : ι ↦ 2) K 1 a)
    (hab : a ≤ b) : Q ∈ w271546 p (fun _ : ι ↦ 2) K 1 b :=
  w606670.2 fun m hm ↦ (w606670.1 h m hm).trans hab

private theorem w071190 (m : v174850 fun _ : ι ↦ 2) :
    (monomial m 1 : w007973 K 2 ι) ∈ w271546 p (fun _ : ι ↦ 2) K 1 (v957260 p 1 m) :=
  w606670.2 fun a ha ↦ by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem w923681 {β : Type} (s : Finset β) (f : β → w007973 K 2 ι) {c : ℝ}
    (h : ∀ b ∈ s, f b ∈ w271546 p (fun _ : ι ↦ 2) K 1 c) :
    ∏ b ∈ s, f b ∈ w271546 p (fun _ : ι ↦ 2) K 1 (s.card * c) := by
  induction s using Finset.cons_induction with
  | empty => simpa [v957260] using w071190 (p := p) (K := K) (0 : v174850 fun _ : ι ↦ 2)
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    convert w294710 (h a (Finset.mem_cons_self a s))
      (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb)) using 2
    push_cast
    ring

private theorem w057133 (H : Submodule K (w007973 K 2 ι)) {r r' : ℝ} (h : r ≤ r') :
    H * w271546 p (fun _ : ι ↦ 2) K 1 r ≤ H * w271546 p (fun _ : ι ↦ 2) K 1 r' :=
  mul_le_mul' le_rfl fun _ hx ↦ w579604 hx h

private theorem w413573 {H : Submodule K (w007973 K 2 ι)} {x y : w007973 K 2 ι} {r k : ℝ}
    (hx : x ∈ H * w271546 p (fun _ : ι ↦ 2) K 1 r) (hy : y ∈ w271546 p (fun _ : ι ↦ 2) K 1 k) :
    x * y ∈ H * w271546 p (fun _ : ι ↦ 2) K 1 (r + k) := by
  have h : H * w271546 p (fun _ : ι ↦ 2) K 1 r * w271546 p (fun _ : ι ↦ 2) K 1 k ≤
      H * w271546 p (fun _ : ι ↦ 2) K 1 (r + k) := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb ↦ w294710 ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

end Degrees


section Substitution
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private def w749889 (D : v973332 (fun _ : ι ↦ 2) → Prop) [DecidablePred D] (m : v174850 fun _ : ι ↦ 2) :
    ℕ :=
  Finsupp.weight (fun v ↦ if D v then 1 else 0) m

variable (p) in
private def w853379 (H : Submodule K (w007973 K 2 ι)) (D : v973332 (fun _ : ι ↦ 2) → Prop)
    [DecidablePred D] (b : w007973 K 2 ι) (s : v973332 (fun _ : ι ↦ 2) → w007973 K 2 ι) (β : ℝ)
    (m : v174850 fun _ : ι ↦ 2) : Prop :=
  (w749889 D m : ℝ) ≤ v957260 p 1 m ∧
    aeval (fun v ↦ if D v then b * X v else X v) (monomial m (1 : K)) =
      b ^ w749889 D m * monomial m 1 ∧
    aeval (fun v ↦ if D v then s v else X v) (monomial m (1 : K)) ∈
      w271546 p (fun _ : ι ↦ 2) K 1 (v957260 p 1 m + β * w749889 D m) ∧
    aeval (fun v ↦ if D v then b * X v else X v) (monomial m (1 : K)) -
        aeval (fun v ↦ if D v then s v else X v) (monomial m (1 : K)) ∈
      H * w271546 p (fun _ : ι ↦ 2) K 1 (v957260 p 1 m + β * w749889 D m)

variable {H : Submodule K (w007973 K 2 ι)} {D : v973332 (fun _ : ι ↦ 2) → Prop} [DecidablePred D]
  {b : w007973 K 2 ι} {s : v973332 (fun _ : ι ↦ 2) → w007973 K 2 ι} {β : ℝ}

private theorem w200722 : w853379 p H D b s β 0 := by
  refine ⟨by simp [w749889, v957260], by simp [w749889], ?_, by simp⟩
  simpa [v957260, w749889] using w071190 (p := p) (K := K) (0 : v174850 fun _ : ι ↦ 2)

private theorem w671295 (hb : b ∈ w271546 p (fun _ : ι ↦ 2) K 1 β)
    {m₁ m₂ : v174850 fun _ : ι ↦ 2} (h₁ : w853379 p H D b s β m₁)
    (h₂ : w853379 p H D b s β m₂) : w853379 p H D b s β (m₁ + m₂) := by
  obtain ⟨c₁, e₁, d₁, r₁⟩ := h₁
  obtain ⟨c₂, e₂, d₂, r₂⟩ := h₂
  have hn : w749889 D (m₁ + m₂) = w749889 D m₁ + w749889 D m₂ := map_add _ _ _
  have hg : v957260 p 1 (m₁ + m₂) = v957260 p 1 m₁ + v957260 p 1 m₂ := map_add _ _ _
  have hr : v957260 p 1 (m₁ + m₂) + β * (w749889 D (m₁ + m₂) : ℝ) =
      v957260 p 1 m₁ + β * w749889 D m₁ + (v957260 p 1 m₂ + β * w749889 D m₂) := by
    rw [hg, hn]
    push_cast
    ring
  have hm : (monomial (m₁ + m₂) (1 : K) : w007973 K 2 ι) = monomial m₁ 1 * monomial m₂ 1 := by
    rw [monomial_mul_monomial, one_mul]
  have hΦ : aeval (fun v ↦ if D v then b * X v else X v) (monomial m₂ (1 : K)) ∈
      w271546 p (fun _ : ι ↦ 2) K 1 (v957260 p 1 m₂ + β * w749889 D m₂) := by
    rw [e₂]
    exact w579604 (w294710 (w539713 hb _) (w071190 m₂)) (le_of_eq (by ring))
  refine ⟨by rw [hn, hg]; push_cast; linarith, by rw [hm, map_mul, e₁, e₂, hn]; ring, ?_, ?_⟩
  · rw [hm, map_mul, hr]
    exact w294710 d₁ d₂
  · rw [hm, map_mul, map_mul, hr]
    have key : ∀ x y z w : w007973 K 2 ι, x * y - z * w = (x - z) * y + (y - w) * z := fun _ _ _ _ ↦ by
      ring
    rw [key]
    refine add_mem (w413573 r₁ hΦ) ?_
    exact w057133 H (le_of_eq (by ring)) (w413573 r₂ d₁)

private theorem w548849 (hD : ∀ v, D v → v.1.2 = 1)
    (hs : ∀ v, D v → s v ∈ w271546 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (hd : ∀ v, D v → b * X v - s v ∈ H * w271546 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (v : v973332 fun _ : ι ↦ 2) : w853379 p H D b s β (Finsupp.single v 1) := by
  have hX : (monomial (Finsupp.single v 1) (1 : K) : w007973 K 2 ι) = X v := rfl
  have w795580 : v957260 p 1 (Finsupp.single v 1) = w269440 p v := by simp [v957260, Finsupp.weight_single]
  have hn : w749889 D (Finsupp.single v 1) = if D v then 1 else 0 := by
    simp [w749889, Finsupp.weight_single]
  have hX' := w071190 (p := p) (K := K) (Finsupp.single v 1)
  rw [hX, w795580] at hX'
  by_cases h : D v
  · have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h1 : w269440 p v = 1 := by simp [w269440, hD v h, hp]
    have hr : 1 + β =
        v957260 p 1 (Finsupp.single v 1) + β * (w749889 D (Finsupp.single v 1) : ℝ) := by
      simp [w795580, hn, h, h1]
    refine ⟨by simp [hn, w795580, h, h1], ?_, ?_, ?_⟩
    · simp only [hX, aeval_X, hn, h, ↓reduceIte, pow_one]
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr]
      exact hs v h
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr]
      exact hd v h
  · have hr : v957260 p 1 (Finsupp.single v 1) =
        v957260 p 1 (Finsupp.single v 1) + β * (w749889 D (Finsupp.single v 1) : ℝ) := by
      simp [hn, h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [w795580, hn]
      simp only [h, ↓reduceIte, Nat.cast_zero]
      unfold w269440
      positivity
    · simp only [hX, aeval_X, hn, h, ↓reduceIte, pow_zero, one_mul]
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr, w795580]
      exact hX'
    · simp only [hX, aeval_X, h, ↓reduceIte, sub_self]
      exact zero_mem _

private theorem w858316 (hb : b ∈ w271546 p (fun _ : ι ↦ 2) K 1 β)
    (hD : ∀ v, D v → v.1.2 = 1) (hs : ∀ v, D v → s v ∈ w271546 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (hd : ∀ v, D v → b * X v - s v ∈ H * w271546 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (m : v174850 fun _ : ι ↦ 2) : w853379 p H D b s β m := by
  induction m using Finsupp.induction_linear with
  | zero => exact w200722
  | add m₁ m₂ h₁ h₂ => exact w671295 hb h₁ h₂
  | single v k =>
    induction k with
    | zero =>
      rw [Finsupp.single_zero]
      exact w200722
    | succ k ih =>
      rw [Finsupp.single_add]
      exact w671295 hb ih (w548849 hD hs hd v)

end Substitution


section Bounds

private theorem w933571 (g : ℕ) : g + (2 * g * g + 2 * g) * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc g + (2 * g * g + 2 * g) * g ≤ (g + 2) ^ 4 := by
          nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w730768 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g + (2 * g * g + 2 * g) * g ≤ G' g := by
  have hG (b : ℕ) : b ≤ G b :=
    ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hL.1.2 b)
  have w571671 (n : ℕ) : ∀ b, b ≤ G^[n] b := by
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih => exact fun b ↦ (hG b).trans (by rw [Function.iterate_succ_apply]; exact ih _)
  calc _ ≤ (g + 2) ^ (g + 2) := w933571 g
    _ ≤ G g := hL.1.2 g
    _ ≤ G^[98] (G g) := w571671 98 _
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hL.2 g

private theorem w158806 {σ K : Type} [Field K] {s : Set σ}
    {Q : MvPolynomial σ K} (hQ : Q ∈ supported K s) {v : σ} (w573381 : v ∉ s) : Q.degreeOf v = 0 := by
  by_contra h
  exact w573381 (mem_supported.1 hQ (Finset.mem_coe.2 (mem_vars_iff_degreeOf_ne_zero.2 h)))

end Bounds

theorem w111374 : w221155 := by
  intro hC G G' hL _ ι _ _ 𝒟 g hs p _ K _ _ A hA
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let D (l : {l // l ∉ 𝒟.T}) : w007973 K 2 ι := w899055 p K (w157710 (fun i : 𝒟.T ↦
    (X i.1 : MvPolynomial ι ℤ)) (X l.1) (Polynomial.derivative (𝒟.ν l)))
  let R (l : {l // l ∉ 𝒟.T}) : w007973 K 2 ι := (w418905 p K (𝒟.rel l)).coeff 1
  let E (l : {l // l ∉ 𝒟.T}) : w007973 K 2 ι := ∏ m ∈ Finset.univ.erase l, D m
  have w083319 : w899055 p K 𝒟.v511422 = ∏ l, D l := by
    simp only [D, v810778.v511422, w899055, w418905, map_prod, ← WittVector.constantCoeff_apply,
      Finset.prod_pow]
  have hDE (l) : w899055 p K 𝒟.v511422 = D l * E l := by
    rw [w083319, Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  have hcard : Fintype.card {l // l ∉ 𝒟.T} ≤ g :=
    (Fintype.card_subtype_le _).trans hs.card_le
  have hD (l) : D l ∈ w271546 p (fun _ : ι ↦ 2) K 1 (2 * g) := by
    obtain ⟨h1, h2⟩ := hs.bounded l
    obtain ⟨w860464, h2'⟩ := w112638 h1 fun k ↦ (h2 k).1
    exact_mod_cast (w747159 p K hC (w369182 l.1 w860464 h2')).1
  have hR (l) : R l ∈ w271546 p (fun _ : ι ↦ 2) K 1 (2 * g) := by
    obtain ⟨h1, h2⟩ := hs.bounded l
    exact_mod_cast (w747159 p K hC (w369182 l.1 h1 fun k ↦ (h2 k).1)).2
  have w728137 (s : Finset {l // l ∉ 𝒟.T}) :
      ∏ l ∈ s, D l ∈ w271546 p (fun _ : ι ↦ 2) K 1 (2 * g * g) := by
    refine w579604 (w923681 s D fun l _ ↦ hD l) ?_
    have : (s.card : ℝ) ≤ g := by exact_mod_cast (Finset.card_le_univ s).trans hcard
    nlinarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * g * g + 2 * g := ⟨_, rfl⟩
  have w666750 : w899055 p K 𝒟.v511422 ∈ w271546 p (fun _ : ι ↦ 2) K 1 β :=
    w579604 (w083319 ▸ w728137 Finset.univ) (by linarith)
  have hX (v : v973332 fun _ : ι ↦ 2) (h : v.1.2 = 1) : X v ∈ w271546 p (fun _ : ι ↦ 2) K 1 1 := by
    refine w606670.2 fun a ha ↦ ?_
    rw [support_X, Finset.mem_singleton] at ha
    subst ha
    simp [v957260, Finsupp.weight_single, w269440, h, hp]
  let w385141 (v : v973332 fun _ : ι ↦ 2) : Prop := v.1.1 ∉ 𝒟.T ∧ v.1.2 = 1
  let s (v : v973332 fun _ : ι ↦ 2) : w007973 K 2 ι := if h : v.1.1 ∈ 𝒟.T then 0 else
    w899055 p K 𝒟.v511422 * X v - E ⟨v.1.1, h⟩ * R ⟨v.1.1, h⟩
  let H : Submodule K (w007973 K 2 ι) :=
    Submodule.span K {a | ∃ i, ∃ j < 2, a = (w418905 p K (𝒟.rel i)).coeff j}
  have hs' (v) (h : w385141 v) : s v ∈ w271546 p (fun _ : ι ↦ 2) K 1 (1 + β) := by
    simp only [s, h.1, ↓reduceDIte]
    refine sub_mem (w579604 (w294710 w666750 (hX v h.2)) (by linarith)) ?_
    exact w579604 (w294710 (w728137 _) (hR _)) (by linarith)
  have hd (v) (h : w385141 v) :
      w899055 p K 𝒟.v511422 * X v - s v ∈ H * w271546 p (fun _ : ι ↦ 2) K 1 (1 + β) := by
    have hmem : R ⟨v.1.1, h.1⟩ ∈ H := Submodule.subset_span (R := K)
      (s := {a | ∃ i, ∃ j < 2, a = (w418905 p K (𝒟.rel i)).coeff j})
      ⟨⟨v.1.1, h.1⟩, 1, one_lt_two, rfl⟩
    have hE : E ⟨v.1.1, h.1⟩ ∈ w271546 p (fun _ : ι ↦ 2) K 1 (1 + β) :=
      w579604 (w728137 _) (by linarith)
    simp only [s, h.1, ↓reduceDIte, sub_sub_cancel]
    rw [show E ⟨v.1.1, h.1⟩ * R ⟨v.1.1, h.1⟩ = R ⟨v.1.1, h.1⟩ * E ⟨v.1.1, h.1⟩ from mul_comm _ _]
    exact Submodule.mul_mem_mul hmem hE
  have key := w858316 w666750 (fun v h ↦ h.2) hs' hd
  let ψ : w007973 K 2 ι →ₐ[K] w007973 K 2 ι := aeval (fun v ↦ if w385141 v then s v else X v)
  have hψ (Q : w007973 K 2 ι) : ψ Q ∈ supported K (w290283 𝒟.T) := by
    induction Q using MvPolynomial.induction_on with
    | C a => simpa [ψ] using Subalgebra.algebraMap_mem (supported K _) a
    | add f₁ f₂ hf₁ hf₂ => simpa [ψ] using add_mem hf₁ hf₂
    | mul_X f v hf =>
      rw [map_mul]
      refine mul_mem hf ?_
      by_cases h : w385141 v
      · have w573381 := w016628 p K 𝒟 v h.1 h.2
        have hE : E ⟨v.1.1, h.1⟩ ∈ supported K (w290283 𝒟.T) :=
          Subalgebra.prod_mem _ fun l _ ↦ w340911 p K _ _
        have he : s v = -(E ⟨v.1.1, h.1⟩ * (R ⟨v.1.1, h.1⟩ - D ⟨v.1.1, h.1⟩ * X v)) := by
          simp only [s, h.1, ↓reduceDIte, hDE ⟨v.1.1, h.1⟩]
          ring
        simp only [ψ, aeval_X, h, ↓reduceIte, he]
        exact neg_mem (mul_mem hE w573381)
      · simp only [ψ, aeval_X, h, ↓reduceIte]
        refine X_mem_supported.2 ?_
        have w291978 : v.1.2 < 2 := v.2
        simp only [w385141, not_and] at h
        by_cases hT : v.1.1 ∈ 𝒟.T
        · exact Or.inl hT
        · exact Or.inr (by have := h hT; omega)
  have hG : (g : ℝ) + β * g ≤ G' g := by
    have := w730768 hL g
    rw [hβ]
    exact_mod_cast this
  have w814361 : 0 ≤ β := by rw [hβ]; positivity
  have w295639 (m) (hm : m ∈ A.support) :
      v957260 p 1 m ≤ g ∧ w749889 w385141 m ≤ g := by
    have h := w606670.1 hA m hm
    exact ⟨h, by exact_mod_cast (key m).1.trans h⟩
  refine ⟨∑ m ∈ A.support, A.coeff m •
    (w899055 p K 𝒟.v511422 ^ (g - w749889 w385141 m) * ψ (monomial m 1)), ?_, fun l hl ↦ ?_, ?_⟩
  · refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨hm1, w304552⟩ := w295639 m hm
    refine w579604 (w294710 (w539713 w666750 _) (key m).2.2.1) ?_
    rw [Nat.cast_sub w304552]
    nlinarith
  · refine w158806 (Subalgebra.sum_mem _ fun m _ ↦
      Subalgebra.smul_mem _ (mul_mem (pow_mem (w340911 p K _ _) _) (hψ _)) _) ?_
    rintro (h | h)
    · exact hl h
    · exact one_ne_zero h
  · change _ ∈ H * w271546 p (fun _ : ι ↦ 2) K 1 (G' g)
    nth_rw 1 [A.as_sum]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    obtain ⟨hm1, w304552⟩ := w295639 m hm
    obtain ⟨-, he, -, hr⟩ := key m
    have hsplit : w899055 p K 𝒟.v511422 ^ g * monomial m (A.coeff m) -
        A.coeff m • (w899055 p K 𝒟.v511422 ^ (g - w749889 w385141 m) * ψ (monomial m 1)) =
        A.coeff m • ((aeval fun v ↦ if w385141 v then w899055 p K 𝒟.v511422 * X v else X v)
          (monomial m (1 : K)) - ψ (monomial m 1)) * w899055 p K 𝒟.v511422 ^ (g - w749889 w385141 m) := by
      have w171211 : (monomial m (A.coeff m) : w007973 K 2 ι) = A.coeff m • monomial m (1 : K) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [w171211, he, ← pow_sub_mul_pow _ w304552]
      simp only [smul_eq_C_mul]
      ring
    rw [hsplit, Algebra.smul_mul_assoc]
    refine Submodule.smul_mem _ _ (w057133 H ?_ (w413573 hr (w539713 w666750 _)))
    rw [Nat.cast_sub w304552]
    nlinarith

end w439130.w250134.w618655
