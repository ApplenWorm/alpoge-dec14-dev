module
public import P.M50778

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w082989

variable {σ τ : Type}

theorem w302706 (a b : σ) : v992012 2 (X a - X b : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, -, hneg, -⟩ := w951798 σ σ 1 1 (X b) (X b)
  obtain ⟨-, -, -, -, -, w081924, -⟩ := w951798 σ σ 1 1 (X a) (-X b)
  rw [sub_eq_add_neg]
  exact w081924 (w461152.w721313 a) (hneg (w461152.w721313 b))

theorem w903527 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (f : σ → τ) : v992012 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := w951798 σ τ g g P P
  exact h hP f

theorem w248387 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := w951798 σ σ g g' P Q
  exact h hP hQ

theorem w266155 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (k : ℕ) : v992012 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := w951798 σ σ g g P P
  exact h hP k

theorem w418337 {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := w951798 σ τ g g 0 0
  exact (h s f hf).1

theorem w989500 {S : Type} [CommRing S] [inst : Algebra ℤ S] (f : σ → S) (s : σ) :
    @aeval ℤ S σ _ _ inst f (X s) = f s :=
  aeval_X f s

theorem w917258 {S : Type} [CommRing S] [inst : Algebra ℤ S] (f : σ → S) (a : ℤ) :
    @aeval ℤ S σ _ _ inst f (C a) = a := by
  rw [aeval_C]
  exact eq_intCast _ a

end w082989

theorem w575562 : w082989 := by
  intro G G' w513829 hT E g R x _ hR w795580 w639332 hx
  classical
  have hL : Lift G G' := v383889.lift (i := 0) w513829
  have w912555 : v074912.v047363 G := hT.1.2.2.2.2.2.2.2.2.1
  let y' : Option E.τ → (RatFunc E.K) := fun o => o.elim RatFunc.X fun j => algebraMap E.K (RatFunc E.K) (E.y j)
  have hind : AlgebraicIndependent ℚ y' := by
    have h0 : AlgebraicIndependent E.K fun _ : PUnit.{1} => (RatFunc.X : (RatFunc E.K)) :=
      algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := E.K))
    have h1 := AlgebraicIndependent.sumElim_comp (A := (RatFunc E.K)) E.indep h0
    refine (algebraicIndependent_equiv' ((Equiv.optionEquivSumPUnit E.τ).trans (Equiv.sumComm _ _)) ?_).2 h1
    funext o
    cases o <;> rfl
  let E' : w198150 := { K := (RatFunc E.K), τ := Option E.τ, y := y', indep := hind }
  let w745381 : Option E.τ ⊕ Fin (g + 1) → Polynomial E.K :=
    Sum.elim (fun o => o.elim Polynomial.X fun j => Polynomial.C (E.y j)) fun i => Polynomial.C (R.coeff i)
  let w : Option E.τ ⊕ Fin (g + 1) → E'.K := Sum.elim y' fun i => algebraMap E.K (RatFunc E.K) (R.coeff i)
  let w' : Option E.τ ⊕ Fin (g + 1) → E.K := Sum.elim (fun o => o.elim x E.y) fun i => R.coeff i
  let h : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ :=
    ∑ i : Fin (g + 1), X (Sum.inr i) * X (Sum.inl none) ^ (i : ℕ)
  have hw : w = algebraMap (Polynomial E.K) (RatFunc E.K) ∘ w745381 := by
    funext l
    rcases l with (_ | j) | i
    · simp [w, w745381, y', RatFunc.algebraMap_X]
    · simp [w, w745381, y', RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    · simp [w, w745381, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have hw' : w' = Polynomial.evalRingHom x ∘ w745381 := by
    funext l
    rcases l with (_ | j) | i <;> simp [w', w745381]
  have w027861 : aeval w745381 h = R := by
    simp only [h, w745381, map_sum, map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Option.elim_none]
    rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (R.coeff i) * Polynomial.X ^ i) (g + 1)]
    conv_rhs => rw [R.as_sum_range' (g + 1) (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial]
  have key : ∀ f : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ,
      @aeval ℤ E'.K _ _ _ (Ring.toIntAlgebra E'.K) w f = algebraMap (Polynomial E.K) (RatFunc E.K) (aeval w745381 f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => rw [w082989.w917258 (inst := Ring.toIntAlgebra E'.K)]; simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p l hp =>
      rw [map_mul, map_mul, map_mul, hp, w082989.w989500 (inst := Ring.toIntAlgebra E'.K), aeval_X,
        congrFun hw l]
      rfl
  have w713276 : @aeval ℤ E'.K _ _ _ (Ring.toIntAlgebra E'.K) w h ≠ 0 := by
    rw [key, w027861]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective (K := E.K))).2 hR
  have key₂ : ∀ (v : Option E.τ → E.K) (P : MvPolynomial (Option E.τ) ℤ),
      @aeval ℤ E'.K (Option E.τ) _ _ (Ring.toIntAlgebra E'.K) (fun o => algebraMap E.K (RatFunc E.K) (v o)) P =
        algebraMap E.K (RatFunc E.K) (aeval v P) := by
    intro v P
    induction P using MvPolynomial.induction_on with
    | C a => rw [w082989.w917258 (inst := Ring.toIntAlgebra E'.K)]; simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p l hp =>
      rw [map_mul, map_mul, map_mul, hp, w082989.w989500 (inst := Ring.toIntAlgebra E'.K), aeval_X]
  have hsize : ∀ l, w854558 (2 * g + 2) E'.y (w l) := by
    rintro (o | i)
    · refine ⟨X none - X (some o), fun h0 => ?_, w461152.w586498 (by omega) (w082989.w302706 _ _), ?_⟩
      · exact absurd (X_injective (sub_eq_zero.1 h0)) (by simp)
      · simp [w, E']
    · obtain ⟨H, w152520, w954584, w708344⟩ := w639332 (i : ℕ)
      refine ⟨rename (Option.map some) H, fun h0 => w152520 (rename_injective _ (Option.map_injective (Option.some_injective _))
        (h0.trans (map_zero _).symm)), w461152.w586498 (by omega) (w082989.w903527 w954584 _), ?_⟩
      rw [aeval_rename]
      have e : ((fun o : Option (Option E.τ) => o.elim (w (Sum.inr i)) E'.y) ∘ Option.map some) =
          fun o : Option E.τ => (algebraMap E.K (RatFunc E.K) (o.elim (R.coeff i) E.y) : E'.K) := by
        funext o
        cases o <;> rfl
      rw [e]
      exact (key₂ (fun o => o.elim (R.coeff i) E.y) H).trans (by rw [w708344, map_zero])
  have hh : v992012 (2 * g + 2) h := by
    have := w082989.w418337 (g := g + 1) (Finset.univ : Finset (Fin (g + 1)))
      (fun i => (X (Sum.inr i) * X (Sum.inl none) ^ (i : ℕ) : MvPolynomial (Option E.τ ⊕ Fin (g + 1)) ℤ))
      fun i _ => w461152.w586498 (by have := i.2; omega)
        (w082989.w248387 (w461152.w721313 _) (w082989.w266155 (w461152.w721313 _) _))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact w461152.w586498 (by omega) this
  obtain ⟨H, w152520, w954584, hHs⟩ := w912555 E' (2 * g + 2) _ w Sum.inl h rfl hsize hh w713276
  have hspec : w440010 w w' := by
    intro f hf
    rw [key] at hf
    have hf' : aeval w745381 f = 0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective (K := E.K))).1 hf
    rw [hw', w461152.w291260, hf', map_zero]
  have w579418 : aeval w' h = 0 := by
    rw [hw', w461152.w291260, w027861]
    simpa using hx
  refine ⟨H, w152520, w461152.w586498 ?_ w954584, hHs E.K w' hspec w579418⟩
  have h1 : 2 * g + 2 ≤ G g :=
    le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + 2)).trans (w513829.1.2 g))
  exact hL.le (i := 2) (show G (2 * g + 2) ≤ G^[2] g from w513829.1.1 h1) (by norm_num)

end w387988.w430892
