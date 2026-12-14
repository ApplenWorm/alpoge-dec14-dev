module
public import P.M13269

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial Matrix Height
open w439130.w966260.w930355 (v721114 w526300)
open Fintype (card)

namespace w975392

lemma w723486 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {X b : ℕ}
    {p : MvPolynomial σ ℤ} (h : v721114 X b p) : v721114 X b (rename f p) := by
  classical
  refine ⟨(totalDegree_rename_le f p).trans h.1, le_of_eq_of_le ?_ h.2⟩
  unfold w526300
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simp [coeff_rename_mapDomain f hf]

lemma w258447 {τ : Type} (k : τ) {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) :
    v721114 X b (MvPolynomial.X k - 1 : MvPolynomial τ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans ?_, ?_⟩
  · simp [totalDegree_X, hb]
  · have hsub : (MvPolynomial.X k - 1 : MvPolynomial τ ℤ).support ⊆ {Finsupp.single k 1, 0} := by
      intro e he
      rw [mem_support_iff] at he
      by_contra w713276
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at w713276
      simp [coeff_X, coeff_one, Ne.symm w713276.1, Ne.symm w713276.2] at he
    have hcoeff : ∀ e, ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs ≤ 1 := by
      intro e
      simp only [coeff_sub, coeff_X, coeff_one]
      split_ifs <;> simp_all
    calc w526300 (MvPolynomial.X k - 1 : MvPolynomial τ ℤ)
        ≤ ∑ e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)),
            ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ _e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)), 1 := Finset.sum_le_sum fun e _ => hcoeff e
      _ ≤ 2 := by simp
      _ ≤ X := hX
      _ ≤ X ^ b := Nat.le_self_pow (by omega) X

lemma w981588 {σ τ : Type} {f : σ → τ} {t : τ} (h : ∀ s, f s ≠ t)
    (p : MvPolynomial σ ℤ) : pderiv t (rename f p) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun ht => by
    obtain ⟨s, -, hs⟩ := mem_vars_rename f p ht
    exact h s hs

lemma w859042 {σ τ : Type} [Fintype σ] [Fintype τ] {f : σ → τ}
    (hf : Function.Injective f) (x v : τ → ℚ) (p : MvPolynomial σ ℤ) :
    ∑ t, aeval x (pderiv t (rename f p)) * v t = ∑ s, aeval (x ∘ f) (pderiv s p) * v (f s) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun t ht => ?_) fun s => ?_).symm
  · rw [w981588 (fun s hs => ht ⟨s, hs⟩), map_zero, zero_mul]
  · rw [pderiv_rename hf, aeval_rename]


section System
variable {ι β : Type}

def v779970 (x : ι → ℚ) (I : β → ι) : β ⊕ (ι ⊕ Unit) → ℚ :=
  Sum.elim (x ∘ I) (Sum.elim x fun _ => 1)

def v710062 (l : ι) : Option β → β ⊕ (ι ⊕ Unit) := fun o => o.elim (.inr (.inl l)) .inl

def w215121 (P : ι → MvPolynomial (Option β) ℤ) : ι ⊕ Unit → MvPolynomial (β ⊕ (ι ⊕ Unit)) ℤ :=
  Sum.elim (fun l => rename (v710062 l) (P l)) fun _ => MvPolynomial.X (.inr (.inr ())) - 1

def v466447 [DecidableEq β] (N : Matrix β ι ℚ) : Matrix β (β ⊕ (ι ⊕ Unit)) ℚ :=
  of fun b => Sum.elim (fun c => if b = c then 1 else 0) (Sum.elim (N b) fun _ => 0)

lemma w868765 (l : ι) : Function.Injective (v710062 (β := β) l) := by
  rintro (_ | c) (_ | c') h <;> simp_all [v710062]

lemma w440705 (x : ι → ℚ) (I : β → ι) (l : ι) :
    v779970 x I ∘ v710062 l = fun o : Option β => o.elim (x l) (x ∘ I) := by
  funext o
  cases o <;> rfl

lemma w529305 [Fintype ι] [DecidableEq ι] (x : ι → ℚ) (I : β → ι)
    (P : ι → MvPolynomial (Option β) ℤ)
    (h : ∀ l, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0) :
    aeval (v779970 x I) (w439130.V.v817492.v882934 (w215121 P)) ≠ 0 := by
  have hdiag : (aeval (v779970 x I)).mapMatrix (of fun i j => pderiv (.inr j) (w215121 P i)) =
      diagonal (Sum.elim (fun l => aeval (fun o : Option β => o.elim (x l) (x ∘ I))
        (pderiv none (P l))) fun _ => 1) := by
    ext i j
    rcases i with l | ⟨⟩ <;> rcases j with l' | ⟨⟩
    · by_cases hl : l = l'
      · subst hl
        simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, w215121, Sum.elim_inl,
          diagonal_apply_eq]
        rw [show (Sum.inr (Sum.inl l) : β ⊕ (ι ⊕ Unit)) = v710062 l none from rfl,
          pderiv_rename (w868765 l), aeval_rename, w440705]
      · have w713276 : ∀ o, v710062 (β := β) l o ≠ .inr (.inl l') := by
          rintro (_ | c) ho <;> simp_all [v710062]
        simp [w215121, w981588 w713276, hl]
    · have w713276 : ∀ o, v710062 (β := β) l o ≠ .inr (.inr ()) := by
        rintro (_ | c) ho <;> simp [v710062] at ho
      simp [w215121, w981588 w713276]
    · simp [w215121]
    · simp [w215121]
  rw [w439130.V.v817492.v882934, AlgHom.map_det, hdiag, det_diagonal, Fintype.prod_sum_type]
  simpa using Finset.prod_ne_zero_iff.mpr fun l _ => h l

lemma w276929 [Fintype β] [DecidableEq β] (U : Matrix β ι ℚ) (I : β → ι)
    (w557112 : (of fun b c => U b (I c)).det ≠ 0) (l : ι) (w109557 : ℚ) (D : β → ℚ)
    (h : ∀ b, w109557 * U b l + ∑ c, D c * U b (I c) = 0) (a : β) :
    w109557 * ((of fun b c => U b (I c))⁻¹ * U) a l + D a = 0 := by
  set M := (of fun b c => U b (I c))⁻¹
  have w091560 : M * of (fun b c => U b (I c)) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr w557112)
  have key : ∀ c, ∑ b, M a b * U b (I c) = if a = c then 1 else 0 := fun c => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun w091560 a) c
  have e2 : ∑ b, ∑ c, M a b * (D c * U b (I c)) = D a := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ b c, M a b * (D c * U b (I c)) = D c * (M a b * U b (I c)) from
      fun _ _ => by ring, ← Finset.mul_sum, key]
    simp
  calc w109557 * (M * U) a l + D a = ∑ b, M a b * (w109557 * U b l + ∑ c, D c * U b (I c)) := by
        rw [Matrix.mul_apply, Finset.mul_sum, ← e2]
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [h]

end System

end w975392

open w975392 in
theorem w387848 : w975392 := by
  classical
  intro w012264 w952475 hTypes a X L m J ι β _ _ _ x U I P ha w073567 hι hX w513829 hx hhx hI w557112 hP hT hG
  obtain ⟨w417284, w688451⟩ := w952475
  have w463900 : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have w281186 : 0 < J := lt_of_lt_of_le (mul_pos (by positivity) w463900) hT
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exfalso
    have h0 : w950587 x (w217348 ι) (w217348 ι) (J / a) :=
      w417284 ι ι Empty Empty β Empty x id (w217348 ι) U (w217348 ι) (w217348 ι) 0 0 1
        (Equiv.equivOfIsEmpty Empty β) (J / a) (J / a) le_rfl (by ext i; exact i.elim)
        (by ext i; exact i.elim) (by simp) hG
    have h1 := (w688451 ι Empty x (w217348 ι) (J / a)).1.1 h0
    have h2 : 0 < J / a := div_pos w281186 (by exact_mod_cast ha)
    linarith
  set M := (of fun b c => U b (I c))⁻¹ with w357003
  have hM : M.det ≠ 0 := by
    rw [w357003, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero w557112
  have w493687 : One.w360535 (v779970 x I) (v466447 (M * U)) (J / a) := by
    refine (w688451 (β ⊕ (ι ⊕ Unit)) β (v779970 x I) (v466447 (M * U)) (J / a)).2 ?_
    exact w417284 ι (β ⊕ (ι ⊕ Unit)) Empty Empty β β (v779970 x I) (Sum.inr ∘ Sum.inl) (w217348 ι) U
      (w217348 _) (v466447 (M * U)) 0 0 M (Equiv.refl β) _ _ le_rfl (by ext i; exact i.elim)
      (by ext b l; simp [v466447]) hM hG
  have hcard : card β + card (ι ⊕ Unit) ≤ 2 * a + 1 := by
    have := Fintype.card_le_of_injective I hI
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  refine hTypes (2 * a + 1) a (2 ^ 2 ^ L) (2 ^ 2 ^ One.w289288 (2 * a + 1) a L) m _
    (w012264 (2 * a + 1) a L m ha w073567) β (ι ⊕ Unit) X (w215121 P) (v779970 x I) (v466447 (M * U)) J
    Fintype.card_pos (by simp) hcard hX ?_ (w529305 x I P fun l => (hP l).2.2.1) ?_
    (fun b c => by simp [v466447]) ?_ hT ?_ w493687
  · rintro (l | ⟨⟩)
    · refine ⟨w723486 (w868765 l) (hP l).1, ?_⟩
      simp only [w215121, Sum.elim_inl]
      rw [aeval_rename, w440705]
      exact (hP l).2.1
    · exact ⟨w258447 _ hX Nat.one_le_two_pow, by simp [w215121, v779970]⟩
  · rintro (b | l | ⟨⟩) <;> simp [v779970, hx]
  · rintro b (l | ⟨⟩)
    · simp only [w215121, Sum.elim_inl]
      rw [w859042 (w868765 l), w440705, Fintype.sum_option]
      simp only [v710062, Option.elim_none, Option.elim_some, v466447, of_apply, Sum.elim_inr,
        Sum.elim_inl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact w276929 U I w557112 l _ _ (hP l).2.2.2 b
    · simp [w215121, pderiv_X, v466447, Pi.single_apply]
  · have hsub : ∑ b, logHeight₁ (x (I b)) ≤ ∑ l, logHeight₁ (x l) := by
      rw [← Finset.sum_image (f := fun l => logHeight₁ (x l)) fun b _ c _ h => hI h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun l _ _ => zero_le_logHeight₁ _
    simp only [Fintype.sum_sum_type, v779970, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      logHeight₁_one, Finset.sum_const_zero, add_zero]
    push_cast
    nlinarith

end w439130.V.w121505
