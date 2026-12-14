import P.M28273

set_option autoImplicit false
noncomputable section
namespace w258468.w042523
open E291425
variable {k E ν : Type} [Field k] [Field E] [Algebra k E]

theorem w118917 {v : w877358 k E} {a : E} {x y : k} (h : v.w961495 (a - algebraMap k E x) 1) (h' : v.w961495 (a - algebraMap k E y) 1) : x = y := by
  have := h'.v121055 h
  rw [sub_sub_sub_cancel_left, ← map_sub] at this
  exact sub_eq_zero.1 (v.w209885.1 this)

theorem v939105 {v : w877358 k E} {a b : E} {x y : k} (h : v.w961495 (a - algebraMap k E x) 1) (h' : v.w961495 (b - algebraMap k E y) 1) :
    v.w961495 (a * b - algebraMap k E (x * y)) 1 := by
  have w277002 : v.w961495 b 0 := by simpa using (h'.mono zero_le_one).add (v.w133803 y)
  have := (h.mul w277002).add ((v.w133803 x).mul h')
  rw [add_zero] at this
  convert this using 1
  rw [map_mul]; ring

theorem w962002 {v : w877358 k E} {α : ν → E} {e : E} {T t : ν → k} (h : ∀ j, v.w961495 (α j - algebraMap k E (T j)) 1) (h' : ∀ j, v.w961495 ((e • α) j - algebraMap k E (t j)) 1)
    (w744651 : T ≠ 0) (t0 : t ≠ 0) : ∃ c ≠ (0 : k), t = c • T := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 w744651
  have q : t = (t j / T j) • T := funext fun l => by
    have a := v939105 (h j) (h' l)
    rw [show α j * (e • α) l = α l * (e • α) j by simp only [Pi.smul_apply, smul_eq_mul]; ring] at a
    have b := w118917 a (v939105 (h l) (h' j))
    have hj' : T j ≠ 0 := hj
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination b
  exact ⟨_, fun z => t0 (by rw [q, z, zero_smul]), q⟩

open MvPolynomial in
theorem w593636 {τ : Type} (β : ν → MvPolynomial τ E) (c : k) (R : MvPolynomial (Option ν) k) :
    aeval (fun o : Option τ => o.elim (C (algebraMap k E c)) X) (aeval (fun o : Option ν => o.elim (X none) fun l => rename some (β l)) R : MvPolynomial (Option τ) E) =
      aeval β (aeval (fun o : Option ν => o.elim (C c) X) R : MvPolynomial ν k) := by
  have e (f : MvPolynomial τ E) : aeval (fun o : Option τ => o.elim (C (algebraMap k E c)) X) (rename some f) = f := (aeval_rename _ _ _).trans (aeval_X_left_apply f)
  induction R using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add P Q p q => simp only [map_add, p, q]
  | mul_X P o p =>
    simp only [map_mul, p, aeval_X]
    cases o
    · simp [MvPolynomial.algebraMap_apply]
    · exact congrArg _ ((e _).trans (aeval_X β _).symm)

variable [IsAlgClosed k] [CharZero k] [w030724 k E]

theorem w080838 {v : w877358 k E} {ζ : E} (h : v.v121985 ζ < 0) : Infinite (w877358 k E) := by
  have z (c : k) : ∃ w : w877358 k E, w.w961495 (ζ - algebraMap k E c) 1 := by
    by_contra! n
    have o (w : w877358 k E) : w.v121985 (ζ - algebraMap k E c) ≤ 0 := by
      by_contra! p
      exact n w ((w.w271392 _).mono p)
    have s := (w710257 (k := k) (ζ - algebraMap k E c)).trans (w084647 _).symm
    simp only [fun w => max_eq_right (o w), finsum_zero] at s
    have l := single_le_finsum v (w070251 (ζ - algebraMap k E c)) fun _ => le_max_right _ _
    rw [s] at l
    have g : v.w961495 (ζ - algebraMap k E c) 0 := (v.w271392 _).mono (by have := le_max_left (-v.v121985 (ζ - algebraMap k E c)) 0; omega)
    have g' : v.w961495 ζ 0 := by simpa using g.add (v.w133803 c)
    rcases v.w520643.1 g' with e | e
    · simp [e] at h
    · omega
  choose w hw using z
  exact .of_injective w fun c c' e => w118917 (hw c) (e ▸ hw c')

theorem w344779 {g : ℕ} (w833144 : ∀ D D' : w877358 k E →₀ ℕ, g + D'.degree ≤ D.degree → ∃ f ≠ (0 : E), ∀ v : w877358 k E, v.w961495 f (D' v - D v))
    (P : w877358 k E) (Z : Finset (w877358 k E)) (ne : Z.Nonempty) (hP : P ∉ Z) : ∃ χ : E, Transcendental k χ ∧ v957260 k χ ≤ g + Z.card ∧
      (∀ w : w877358 k E, w.w961495 (χ - algebraMap k E 0) 1 → w = P) ∧ ∀ w ∈ Z, w.w961495 (χ - algebraMap k E 1) 1 := by
  classical
  obtain ⟨ψ, w155750, h⟩ := w833144 (.single P (g + Z.card)) (∑ w ∈ Z, .single w 1) (by simp [map_sum])
  have w512847 (w) (hw : w ∈ Z) : w.val ψ < 1 := by
    have n : P ≠ w := fun e => hP (e ▸ hw)
    refine w.w263539.1 ((h w).mono ?_)
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hw, n]
  have h0 (w) (n : w ≠ P) : w.w961495 (1 + ψ) 0 := w.w520859.add ((h w).mono (by simp [Finsupp.single_apply, n.symm]; positivity))
  have h1 : P.w961495 (1 + ψ) (-((g + Z.card : ℕ) : ℤ)) := (P.w520859.mono (by omega)).add ((h P).mono (by rw [Finsupp.single_eq_same]; omega))
  have u1 (w) (hw : w ∈ Z) : w.val (1 + ψ) = 1 := w.val.map_one_add_of_lt (w512847 w hw)
  obtain ⟨w579066, hw0⟩ := ne
  have u0 : 1 + ψ ≠ 0 := fun e => by simpa [e] using u1 w579066 hw0
  have e1 : (1 + ψ)⁻¹ - algebraMap k E 1 = -ψ * (1 + ψ)⁻¹ := by rw [map_one]; field_simp; ring
  have f1 (w) (hw : w ∈ Z) : w.w961495 ((1 + ψ)⁻¹ - algebraMap k E 1) 1 := by
    rw [e1, w.w263539, map_mul, map_inv₀, u1 w hw, Valuation.map_neg]; simpa using w512847 w hw
  have w085608 (w : w877358 k E) (hw : w.w961495 (1 + ψ)⁻¹ 1) : w = P := by
    by_contra n
    have := (h0 w n).mul hw
    rw [mul_inv_cancel₀ u0, zero_add, w.w263539] at this
    simp at this
  refine ⟨(1 + ψ)⁻¹, E291425.v941678.2 fun c e => ?_, ?_, fun w hw => w085608 w (by simpa using hw), f1⟩
  · have c1 : c = 1 := w118917 (v := w579066) (a := (1 + ψ)⁻¹) (by simp [e]) (f1 w579066 hw0)
    subst c1
    exact mul_ne_zero (neg_ne_zero.2 w155750) (inv_ne_zero u0) (e1.symm.trans (by simp [e]))
  · obtain ⟨T, t1, t2⟩ := w881394 (k := k) (1 + ψ)⁻¹
    have := (P.w520643.1 h1).resolve_left u0
    rcases Finset.subset_singleton_iff.1 (fun w hw => Finset.mem_singleton.2 (w085608 w ((w.w271392 _).mono ((t1 w).1 hw))) : T ⊆ {P}) with e | e
    · rw [e, Finset.sum_empty] at t2; omega
    · rw [e, Finset.sum_singleton, w877358.w926864] at t2; omega

theorem w949289 [Finite ν] (α : ν → E) : {w : w877358 k E | ¬ ∃ t : ν → k, ∀ j, w.w961495 (α j - algebraMap k E (t j)) 1}.Finite := by
  refine (Set.finite_iUnion fun j => w113498 (k := k) (α j)).subset fun w hw => ?_
  by_contra n
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at n
  choose t ht using fun j => w.w280025 (n j ▸ w.w271392 (α j))
  exact hw ⟨t, ht⟩

end w258468.w042523
