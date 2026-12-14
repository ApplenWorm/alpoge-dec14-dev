import P.M16444
import P.M09462
import P.M87200
import P.M92172
import P.M15790
set_option autoImplicit false
noncomputable section
namespace w399838.w814828.w658096
open MvPolynomial w581521 w581521.w380013 w581521.w438664 w060607 NumberField

variable {σ τ : Type} [Fintype σ] [Fintype τ] {R R' : ℕ}
theorem w113315 (h : Fintype.card σ ≤ R) : v811181 ℂ (σ → ℂ) ≤ R := (Fintype.card_congr (Equiv.prodPUnit σ)).trans_le h
theorem w263559 (b : w524132 R) (k : ℕ) : w524132 (A k R) := b.trans (w214441 k R)
theorem w595906 {x : σ → ℂ} {z : τ → ℂ} (h : w816339 ℂ R x z) (l : R ≤ R') : w816339 ℂ R' x z := fun j => (h j).imp fun _ k => ⟨w172116 k.1 l, k.2⟩
theorem w888700 {K : Type} [CommRing K] [Algebra K ℂ] {P : MvPolynomial σ K} (d : P.totalDegree ≤ R)
    (h : ∀ m, w123946 R (algebraMap K ℂ (P.coeff m))) : v071449 R (map (algebraMap K ℂ) P) :=
  ⟨(Finset.sup_mono (support_map_subset _ P)).trans d, fun m => by rw [coeff_map]; exact h m⟩
theorem w770383 {a a' : (σ → ℂ) × (τ → ℂ)} {w w'} (e : Eqv w864701 R w a w' a') {P Q : MvPolynomial (σ ⊕ τ) ℂ} (p : v071449 R P) (q : v071449 R Q)
    (h : eval (Sum.elim a.1 a.2) P = eval (Sum.elim a.1 a.2) Q) : eval (Sum.elim a'.1 a'.2) P = eval (Sum.elim a'.1 a'.2) Q := by
  let f : σ ⊕ τ → v405338.ι ℂ ((σ → ℂ) × (τ → ℂ)) := Sum.map (·, ()) (·, ())
  have i : Function.Injective f := (Prod.mk_left_injective ()).sumMap (Prod.mk_left_injective ())
  have k : ∀ (a : (σ → ℂ) × (τ → ℂ)) P, ev a (rename f P) = eval (Sum.elim a.1 a.2) P := fun a P =>
    (eval_rename _ _ _).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  have := (e _ _ (w100780 i p) (w100780 i q)).1
  rw [k, k, k, k] at this
  exact this h
theorem w144869 (k : IntermediateField ℚ ℂ) (f : FiniteDimensional ℚ k) {x : σ → ℂ} (h : ∀ i, x i ∈ k) : ∃ η, w357067 k η x := by
  classical
  have : Algebra.IsAlgebraic ℤ k := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨s, s0, hs⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image fun i => (⟨x i, h i⟩ : k))
  have a : ∀ i : Option σ, IsIntegral ℤ (s * i.elim 1 x) := by
    rintro (_ | i)
    · simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := s)
    · simpa using map_isIntegral_int (algebraMap k ℂ) (hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨η, hη⟩ := ((Set.finite_iUnion fun i : Option σ => (minpoly ℤ (s * i.elim 1 x : ℂ)).rootSet_finite ℂ).image norm).bddAbove
  refine ⟨|η|, f, abs_nonneg _, s, Int.cast_ne_zero.2 s0, fun i => ⟨mul_mem (intCast_mem _ s) (by cases i; exacts [one_mem _, h _]), a i,
    fun t => (hη ⟨_, Set.mem_iUnion.2 ⟨i, (minpoly.monic (a i)).mem_rootSet.2 ?_⟩, rfl⟩).trans (by
      linarith [le_abs_self η, Real.add_one_le_exp |η|])⟩⟩
  exact (Polynomial.aeval_algHom_apply t.toRingHom.toIntAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])
theorem w685740 {k η} {z : τ → ℂ} (h : w357067 k η z) (j : τ) : z j ∈ k ∧ w630828 η (z j) := by
  obtain ⟨-, -, s, a, b⟩ := h
  have c := b none
  rw [Option.elim_none, mul_one] at c
  exact ⟨inv_mul_cancel_left₀ a (z j) ▸ mul_mem (inv_mem c.1) (b (some j)).1, s, a, c.2, (b (some j)).2⟩

theorem w333840 (w127315 : K.w403636) (hg : K.w064731) (w039537 : w275361) : w312445 := fun κ κ' _ _ R 𝓡 b n n' p x k X f hX h ⟨z, hz⟩ => by
  obtain ⟨z, w617143, w020316⟩ := (w127315 (κ → ℂ) (κ' → ℂ) R b (w113315 n) (w113315 n') (fun _ a => ∀ f ∈ 𝓡, aeval (Sum.elim a.1 a.2) f = 0)
    (fun _ a _ a' e h f m => by
      simpa only [eval_map, eval_C, aeval_def] using w770383 e (w888700 (p f m).1 fun μ => K.P.w174985 _ ((p f m).2 μ))
        (w907492 (w031921 (w399838.K.P.v224196 b))) (by simpa only [eval_map, eval_C, aeval_def] using h f m)) () x z hz).1
  obtain ⟨η, hη⟩ := w144869 k f fun i => (h i).1
  obtain ⟨k', w456038, w475049, w303567⟩ := hg _ _ _ x z k η (w263559 b 2) (n.trans (w214441 _ _)) (n'.trans (w214441 _ _)) hη w020316
  have := w039537 _ _ _ x z X (w263559 b 2) (n.trans (w214441 _ _)) hX (fun i => (h i).2) w020316
  rw [w400815] at w475049 this
  exact ⟨z, k', w456038, w303567.1, w475049, fun i => ⟨(w685740 w303567 i).1, this i⟩, w617143⟩

theorem v892529 {D : w063846} {C : D.v410370} {s K N} (g : w933418.w132440 C s K N) [FiniteDimensional ℚ K] (p : Fin (C.r 3) → ℂ) :
    {x : g.R →+* ℂ | x ∘ g.f = p}.Finite := by
  have : NumberField K := {}
  have : Finite (𝓞 K →+* ℂ) := .of_injective _ RingHom.toIntAlgHom_injective
  refine (Set.finite_iUnion fun ι : 𝓞 K →+* ℂ => (?_ : {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}.Finite)).subset
    fun x m => Set.mem_iUnion.2 ⟨_, rfl, m⟩
  obtain e | ⟨x₀, a, b⟩ := Set.eq_empty_or_nonempty {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}
  · exact Set.finite_empty.subset e.le
  obtain ⟨u, u1, w780697⟩ := g.eta
  refine (w806956.fin _ w780697 x₀).subset fun x m => ?_
  have l : Set.range g.o ∪ Set.range g.f ⊆ x.eqLocus x₀ := Set.union_subset (Set.range_subset_iff.2
    (DFunLike.congr_fun (m.1.trans a.symm))) (Set.range_subset_iff.2 (congrFun (m.2.trans b.symm)))
  exact Subring.closure_le (t := x.eqLocus x₀).2 (Set.insert_subset ((map_units_inv x u).trans
    ((congrArg _ (Subring.closure_le.2 l u1)).trans (map_units_inv x₀ u).symm)) l)

def w997872 (P : σ → MvPolynomial τ ℤ) (a : σ → ℂ) (b : τ → ℂ) : Prop := a = fun l => aeval b (P l)
theorem w458657 (b : w524132 R) {S : (τ → ℂ) → Prop} (d : w671894 R S) {P : σ → MvPolynomial τ ℤ} (p : ∀ l, w117227 R (P l)) :
    w671894 R fun a : (σ → ℂ) × (τ → ℂ) => S a.2 ∧ w997872 P a.1 a.2 := fun _ a _ a' e h => ⟨d _ _ _ _ (w831394 e) h.1, funext fun l => by
  have k : ∀ a : (σ → ℂ) × (τ → ℂ), eval (Sum.elim a.1 a.2) (rename Sum.inr (map (algebraMap ℤ ℂ) (P l))) = aeval a.2 (P l) := fun a => by
    rw [eval_rename, eval_map]; rfl
  have := w770383 e (w913296 (K.P.v224196 b) (.inl l)) (w100780 Sum.inr_injective (w888700 (p l).1 fun μ => w511838 ((p l).2 μ) (K.P.v224196 b)))
  rw [eval_X, eval_X, k, k] at this
  exact this (congrFun h.2 l)⟩

theorem w948650 (x : σ → ℂ) {ζ : ℂ} (h : w123946 R ζ) : ∃ P : MvPolynomial (v405338.ι ℂ ((σ → ℂ) × ℂ)) ℂ, v071449 R P ∧ ev (x, ζ) P = 0 ∧ ∃ t : ℂ, ev (x, t) P ≠ 0 := by
  classical
  have o := w008539 h
  obtain ⟨p, p0, p1, p2, w042049⟩ := h
  let y : v405338.ι ℂ ((σ → ℂ) × ℂ) := Sum.inr ()
  have k : ∀ t : ℂ, ev (x, t) (∑ i ∈ Finset.range (R + 1), monomial (Finsupp.single y i) (p.coeff i : ℂ)) = Polynomial.aeval t p := fun t => by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le p1), ev, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eval_monomial, zsmul_eq_mul]; exact congrArg _ (Finsupp.prod_single_index (h := fun n e => v405338.e (x, t) n ^ e) (pow_zero _))
  refine ⟨_, ⟨totalDegree_finsetSum_le fun i m => (totalDegree_monomial_le _ _).trans (by simpa [Nat.lt_succ_iff] using m), fun m => ?_⟩,
    (k ζ).trans w042049, not_forall.1 fun z => p0 (Polynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective (Polynomial.funext fun t => ?_))⟩
  · rw [coeff_sum, Finset.sum_eq_ite (m y) fun i _ n => by
      rw [coeff_monomial, if_neg fun e => n (by rw [← e, Finsupp.single_eq_same])], coeff_monomial]
    split_ifs
    exacts [w511838 (p2 _) o, w031921 o, w031921 o]
  · rw [Polynomial.eval_map_algebraMap, ← k, z]; simp

theorem gen (hg : K.w064731) (pt : w188430) : w802107 := fun D C s K N g R fd b r w942729 ζ ⟨n, υ, _, z, _, _, e, _⟩ a => by
  have nR : n ≤ R := by simpa using z.1
  refine ⟨n, nR, υ, fun S h a => Subring.closure_le.2 (Set.range_subset_iff.2 h) (z.2.1.ge trivial), fun x y E k η o i ⟨w512593, t, t0, hs⟩ => ?_⟩
  obtain ⟨m, -, f, -⟩ := g.fr x y E o
  obtain ⟨k', w456038, w475049, w303567⟩ := hg _ _ (A 4 R) (x ∘ g.f) (fun i : Option _ => i.elim ζ (x ∘ υ)) k η (w263559 b 4) (by simpa using r.trans (w214441 4 R))
    (by simpa using (nR.trans_lt (lt_ack_right 6 R)).trans_le (w894628 (by omega : 1 ≤ 4) R)) ⟨i.2.1, w512593, t * C.θ 3 y g.i,
    mul_ne_zero t0 fun e => (C.base 3 three_pos dvd_rfl).1.model.ne y m (funext fun j => by rw [← f, e, mul_zero]; rfl),
    Option.forall.2 ⟨by simpa using hs _, fun j => by
      rw [show t * C.θ 3 y g.i * (some j).elim 1 (x ∘ g.f) = t * C.θ 3 y j from (mul_assoc _ _ _).trans
        (congrArg _ ((mul_comm _ _).trans (f j)))]
      exact hs j⟩⟩ (by
      rintro ⟨_ | j, _⟩
      exacts [w948650 _ (w758391 a (w214441 4 R)), pt D C s K N g R fd b r w942729 n υ z e x (j, ())])
  rw [w400815] at w475049 w303567
  exact ⟨k', w456038, w303567.1, w475049, w685740 w303567⟩
end w399838.w814828.w658096
