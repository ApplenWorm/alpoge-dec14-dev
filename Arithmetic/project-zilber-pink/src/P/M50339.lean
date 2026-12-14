import P.M93851
import P.M08422
import P.M66036
import P.M74847

set_option autoImplicit false
noncomputable section
namespace w581521.v405338.w664428
open MvPolynomial Set v805736.w446365 w810138.w884170
open w810138.F (w348426 w810372 w071643 v575289 w357546 w704162 w255389)
variable {κ : Type} {w c : ℕ}
theorem w768924 [Fintype κ] (w456038 : v575289) {P : Ideal (MvPolynomial κ ℂ)} (p : P.IsPrime) {j : Fin w → κ} (i : w810372 P j)
    (h : ∀ k, ¬ w810372 P (Fin.cons k j : Fin (w + 1) → κ)) : w348426 P ≤ w := by
  obtain ⟨f, g⟩ := ((w456038 _ P p).1 _).1 le_rfl
  have w592866 := Ideal.Quotient.mkₐ_surjective ℂ P
  simp only [w390991] at i h g
  generalize Ideal.Quotient.mkₐ ℂ P = π at w592866 i h g
  have b := i.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun x => by
    obtain ⟨x, rfl⟩ := w592866 x
    induction x using MvPolynomial.induction_on with
    | C a =>
      rw [show π (C a) = algebraMap ℂ _ a from π.commutes a]
      exact isAlgebraic_algebraMap (⟨_, Subalgebra.algebraMap_mem _ a⟩ : Algebra.adjoin ℂ (range fun i => π (X (j i))))
    | add x y u v => rw [map_add]; exact u.add v
    | mul_X x k u =>
      rw [map_mul]
      refine u.mul (by_contra fun n => h k ?_)
      exact (algebraicIndependent_equiv' (_root_.finSuccEquiv w) (funext fun l => l.cases rfl fun _ => rfl)).2
        ((i.option_iff_transcendental _).2 n)⟩
  have := g.cardinalMk_le_trdeg
  rw [← b.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin] at this
  exact_mod_cast this
theorem w820097 (F : MvPolynomial κ ℂ) (c₀ : κ) {N : ℕ} (h : F.totalDegree ≤ N) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 + N) ∧
    ∀ x : κ → ℂ, eval x Q = 0 ↔ (x c₀ ≠ 0 → eval (fun c => x c / x c₀) F = 0) := by
  have q : (∑ i ∈ Finset.range (F.totalDegree + 1), X c₀ ^ (N - i) * homogeneousComponent i F).IsHomogeneous N :=
    IsHomogeneous.sum _ _ _ fun i u => by
      simpa [(Nat.lt_succ_iff.1 (Finset.mem_range.1 u)).trans h] using ((isHomogeneous_X ℂ c₀).pow (N - i)).mul
        (homogeneousComponent_isHomogeneous i F)
  refine ⟨_, (isHomogeneous_X ℂ c₀).mul q, fun x => ?_⟩
  rw [map_mul, eval_X, mul_eq_zero, or_iff_not_imp_left]
  refine imp_congr_right fun u => (w157548 q u x).symm.trans ?_
  conv_rhs => rw [← sum_homogeneousComponent F]
  simp [u]

theorem v957260 : w544347 := fun v A κ _ X θ 𝒯 w060384 sp w632472 ζ M S h δ => by
  classical
  obtain ⟨c, h⟩ := h (δ + 1)
  refine ⟨1 + (Fintype.card κ + 1) * c, fun V cut W w => ?_⟩
  obtain ⟨-, -, -, -, N⟩ := v.n1 A X (w357546 θ) (v.w595371 A κ X θ 𝒯 M).1
  have w321856 : w810138.F.v556251 X (w357546 θ) V := let ⟨T, a, e⟩ := cut; ⟨(fun P x => eval (θ x) P) '' T, by
    rintro _ ⟨P, m, rfl⟩; exact ⟨δ, P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, T, hT, e⟩ := ((v.w303567 A κ X θ).1 V w321856).1
  obtain ⟨K, w484959, w488808, w243246, w076561⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ ζ ∈ K ∧ Subfield.closure (s : Set ℂ) ≤ K := by
    have := w628283 (insert ζ s)
    have l : ∀ x ∈ insert ζ s, x ∈ (algebraicClosure (Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ)) ℂ).toSubfield := fun x u =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure u⟩ : Subfield.closure _))
    exact ⟨_, w963267 _, w642057 _, l ζ (Finset.mem_insert_self _ _),
      Subfield.closure_le.2 fun x u => l x (Finset.mem_insert_of_mem u)⟩
  replace hT : T ⊆ w704162 θ K := fun f u => let ⟨k, P, a, b, d⟩ := hT u; ⟨k, P, a, fun m => w076561 (b m), d⟩
  obtain ⟨-, a3, w462446⟩ := v.w042049 A κ X θ 𝒯 w060384 sp w632472 ζ M S
  have w583709 := (v.p2 A κ X θ 𝒯 M).2 (S.sub X S.top).2 K w488808
  have w222759 : ∀ p ∈ X, p ∈ w810138.F.v807956 X θ K p := fun p u => ⟨u, fun _ _ h => h⟩
  obtain ⟨p, m, l⟩ := (v.p2 A κ X θ 𝒯 M).1 W K w.1 (countable_coe_iff.1 w484959)
  have w355409 : W ⊆ X := fun x u => (w.1.1.choose_spec.2.le u).1
  have w322294 := w355409 m
  have lw : w810138.F.v807956 X θ K p = W := by_contra fun n => by
    have lt : W ⊂ w810138.F.v807956 X θ K p := lt_of_le_of_ne l (Ne.symm n)
    have h1 := w.2.2 _ (w583709 p w322294).1 lt fun x u => e.superset ⟨u.1, fun f k => u.2 f (hT k) ((e.subset (w.2.1 m)).2 f k)⟩
    have h4 := (N W w.1).2 _ (w583709 p w322294).1 lt
    rw [(a3 K w488808 p w322294).2 W m l, (a3 K w488808 p w322294).2 _ (w222759 p w322294) subset_rfl] at h1
    omega
  obtain ⟨c₀, (c0 : θ p c₀ ≠ 0)⟩ := Function.ne_iff.1 (M.ne p w322294)
  obtain ⟨r1, r2⟩ := (w583709 p w322294).2 c₀ c0
  rw [lw] at r1 r2
  have w887069 : ∀ q ∈ X, w810138.F.v807956 X θ K q = W → θ q c₀ ≠ 0 → ∀ j : Fin (w810138.F.dim X (w357546 θ) W) → κ, AlgebraicIndependent K (w810138.F.v343061 θ c₀ q ∘ j) →
      ¬ w810138.F.v383889 X θ sp {τ ∈ V | ∀ i, θ τ (j i) = w810138.F.v343061 θ c₀ q (j i) * θ τ c₀} q := by
    rintro q u rfl c1 j
    exact v.w734003 A κ X θ 𝒯 w060384 sp w632472 ζ M S K w484959 w488808 V ⟨T, hT, e⟩ q u w c₀ j c1
  have w374330 := fun W (u : w810138.F.w989219 X (w357546 θ) W) (m : p ∈ W) => And.intro (((v.w475049 A κ X θ 𝒯 M).2 c₀).1 W u ⟨p, m, c0⟩).1
    ((v.w595371 A κ X θ 𝒯 M).2 W c₀ u ⟨p, m, c0⟩)
  obtain ⟨p1, p2⟩ := w374330 W w.1 m
  obtain ⟨j, hj⟩ := ((v.w456038 _ _ p1).1 _).1 p2.le
  have w127315 := p2.trans_le (v.w456038 _ _ p1).2.1
  replace N := (N W w.1).2
  clear p2 a3
  generalize w810138.F.dim X (w357546 θ) W = d at j hj w127315 N w887069 r2
  have R := w793289 (w := d) (c := c) K (w810138.F.v343061 θ c₀ p) fun j i => by
    obtain ⟨e0, e1, e2⟩ := v179057 K (w810138.F.v343061 θ c₀ p ∘ j)
    generalize (IntermediateField.adjoin K (range (w810138.F.v343061 θ c₀ p ∘ j))).toSubfield = E at e0 e1 e2
    have al : ∀ k, w810138.F.v343061 θ c₀ p k ∈ algebraicClosure E ℂ := fun k => w324134 _
      (fun y u => isAlgebraic_algebraMap (⟨y, e1 u⟩ : E)) e2 i _ fun u => d.not_succ_le_self ((r2 _).2 ⟨Fin.cons k j, by rwa [Fin.comp_cons]⟩)
    obtain ⟨n, σ, s1, -, ⟨L, l1, w079641, w166225⟩, s2⟩ := (v.a2 E e0).2.2 κ (θ p) (M.ne p w322294) fun a b => mem_algebraicClosure_iff.1
      (by rw [← div_div_div_cancel_right₀ c0]; exact div_mem (al b) (al a))
    refine ⟨L, l1, w079641.trans ?_, w166225 c₀⟩
    choose q w391106 _ using fun i => S.w670872 (σ i) (s1 i ζ (e1 w243246)) p w322294
    have w837989 : ∀ i i', w810138.w478944 (θ (q i)) (θ (q i')) → i = i' := fun i i' u => s2 i i' (w062119 (w391106 i).2.2 u (w391106 i').2.2)
    have := h _ (w474055.v892529 M.ne cut c₀ j fun i => w810138.F.v343061 θ c₀ p (j i)) (Finset.univ.image q) (fun x u => ?_) fun x u y u' z => ?_
    · rwa [Finset.card_image_of_injective _ fun i i' u => w837989 i i' ⟨1, one_ne_zero, by rw [u, one_smul]⟩, Finset.card_fin] at this
    · obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 u
      obtain ⟨c1, t⟩ := w849590 (w391106 i').2.2 c0
      have w109547 : ∀ k, w810138.F.v343061 θ c₀ (q i') (j k) = w810138.F.v343061 θ c₀ p (j k) := fun k => (t (j k)).trans (s1 i' _ (e2 k))
      have lq := (((w462446 _ (s1 i' ζ (e1 w243246))).2 p _ (w391106 i')).2 K fun y u => s1 i' y (e1 u)).1.trans lw
      have := w887069 _ (w391106 i').2.1 lq c1 j (by rwa [show w810138.F.v343061 θ c₀ (q i') ∘ j = w810138.F.v343061 θ c₀ p ∘ j from funext w109547])
      simp only [w109547] at this
      exact ⟨⟨w.2.1 (lq.le (w222759 _ (w391106 i').2.1)), fun k => ((congrArg (· * _) (w109547 k).symm).trans (div_mul_cancel₀ _ c1)).symm⟩, this⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 u
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 u'
      rw [w837989 i i' z]
  rw [← r1] at R
  choose F w085608 f1 f2 using w839619 v.w456038 p1 hj R
  choose Q w087246 w105579 using fun k => w820097 (rename (Fin.cons k j : Fin (d + 1) → κ) (F k)) c₀ ((totalDegree_rename_le _ _).trans
    ((f1 k).trans (Nat.mul_le_mul_right c (Nat.succ_le_succ w127315))))
  refine ⟨_, ⟨range Q, forall_mem_range.2 w087246, rfl⟩, ⟨w.1, fun x u => ⟨w355409 u, forall_mem_range.2 fun k => (w105579 k _).2 fun z =>
    f2 k _ ⟨x, ⟨u, z⟩, rfl⟩⟩⟩, fun W' u t => by_contra fun n => ?_⟩
  obtain ⟨w042049, w182631⟩ := w374330 W' u.1 (t m)
  refine (N W' u.1 ⟨t, n⟩).not_ge (w182631.trans_le (w768924 v.w456038 w042049 (j := j) (fun R z => hj R fun _ ⟨x, y, e⟩ => z _ ⟨x, ⟨t y.1, y.2⟩, e⟩)
    fun k z => w085608 k (z _ ?_)))
  rintro _ ⟨x, y, rfl⟩
  exact (w105579 k _).1 ((u.2 y.1).2 _ ⟨k, rfl⟩) y.2
end w581521.v405338.w664428
