import P.M32608
import P.M83412
import P.M86379
import P.M21504
import P.M80735
import P.M46057
import P.M67964
import P.M61891

set_option autoImplicit false
namespace w803620.w186228
open IntermediateField Submodule Set Filter w254209
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349 w199037)
open w740347.w821864 (w682062 w696482 v035323 w767388 w537204 w595857)
open w740347.w821864.w961996

variable {k L σ : Type} [Field k] [Field L] [Algebra k L]

theorem v780494 [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} {u : σ → L} {i : σ} (d : w220459 k O u i) :
    w682678 u (MvPolynomial.X i : MvPolynomial σ k) O := by
  have le : ∀ a : MvPolynomial σ k, O.valuation (MvPolynomial.aeval u a) ≤ 1 := fun a =>
    (O.valuation_le_one_iff _).2 (w713358 (w700363 d) (v509008 d) a)
  refine ⟨le, by rw [MvPolynomial.aeval_X]; exact d.2.1, fun a n => ?_⟩
  obtain ⟨Q, P, rfl⟩ := w186228.split i a
  have h : O.valuation (MvPolynomial.aeval u (MvPolynomial.rename Subtype.val P)) = 1 := by
    rw [MvPolynomial.aeval_rename]
    exact v791575 d P fun z => n (by rw [z, map_zero, add_zero]; exact dvd_mul_right _ _)
  rw [map_add, ← h]
  refine O.valuation.map_add_eq_of_lt_right (LT.lt.trans_eq ?_ h.symm)
  rw [map_mul, map_mul, MvPolynomial.aeval_X]
  exact (mul_le_of_le_one_right' (le Q)).trans_lt d.2.1

theorem w766643 {W : w696482 k} (R : v035323 W) (L : Type) [Field L] [Algebra k L] [w682062 k L] : w849040 w727035 fun p => w398963 (W L p) :=
  ⟨fun _ => w360410, fun _ => w499298, fun a b => ((R.mem L a).and (R.mem L b)).mono fun _ h => w571952 h.1 h.2,
    fun a b => ((R.mem L a).and (R.mem L b)).mono fun _ h => w485818 h.1 h.2⟩

theorem w620971 [CharZero k] [Algebra.IsAlgebraic ℚ k] (w676138 : w803620.w846000) (w420516 : w803620.w494866) {W : w696482 k} (R : v035323 W) [g : w682062 k L] [Fintype σ] [DecidableEq σ]
    (u : σ → L) (s r : ℕ) (G H : Submodule k L) (w605166 : G.FG) (w279730 : H.FG) (S : Type) [Field S] [Algebra k S] [w682062 k S] (O : ValuationSubring L) (i : σ)
    (φ : O →+* S) (w : {j // j ≠ i} → S) (M : Submodule k L) (d : w220459 k O u i) (un : w369767 O (u i)) (w168457 : IsLocalHom φ)
    (hc : ∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) (hw : ∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) (w524152 : M.FG) (mG : ∀ g ∈ G, g ∈ O)
    (w883187 : ∀ g ∈ H ⊔ M, u i * g ∈ O) (w113447 : w740347.w821864.w767388 W u s G {r} (fun _ => H) M) :
    w740347.w821864.w767388 W w s (span k (v825352 φ G)) {r} (fun _ => span k (v825352 φ ((u i * ·) '' H))) (v825352 φ ((u i * ·) '' M)) := by
  obtain rfl : w = fun j => φ ⟨u j.1, v509008 d j.1⟩ := funext fun j => (hw j).2.symm
  have : w682062 k k := { fg := fg_top_iff.2 inferInstance, reg := fun a _ => ⟨a, rfl⟩ }
  have : w682062 k (adjoin k (range u)) := w740347.w821864.w138145.w716448 u
  obtain ⟨⟨D, f, -⟩, -⟩ := w676138 k L g.fg σ u d.1
  have := fg_top_iff.1 g.fg
  have := d.1.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range u)) L
  have fr : w196953 (k := k) u D := ⟨f.dual, d.1.1, Algebra.finite_of_essFiniteType_of_isAlgebraic, inferInstance⟩
  obtain ⟨θ, χ, top, w368920⟩ := (w420516 k L g.fg σ O u i d).2 un
  obtain ⟨t0, t1, t2, w823203⟩ := w063158 O θ χ w368920.1 w368920.2.1 w368920.2.2.1 w368920.2.2.2 top
  have w097175 := w591386 (minpoly.monic (A := adjoin k (range u)) (x := θ) ⟨χ, w368920.1, w368920.2.1⟩)
  obtain ⟨n₁, g₁, a₁, e₁, rfl, i₁⟩ := gen φ hc w605166 1 fun g m => (one_mul g).symm ▸ mG g m
  obtain ⟨n₂, g₂, a₂, e₂, rfl, i₂⟩ := gen φ hc w279730 (u i) fun g m => w883187 g (mem_sup_left m)
  obtain ⟨n₃, g₃, a₃, e₃, rfl, i₃⟩ := gen φ hc w524152 (u i) fun g m => w883187 g (mem_sup_right m)
  simp only [one_mul, image_id'] at i₁
  have w544947 := v044035 φ hc (w766643 R L) (w766643 R S) (fun j => ⟨u j, v509008 d j⟩) (range (algebraMap (adjoin k (range u)) L))
    (fun l : Fin (minpoly (adjoin k (range u)) θ).natDegree => ⟨_, t1 l⟩) ⟨θ, t0⟩ (fun l => ⟨_, rfl⟩) (by
      rintro _ ⟨a, rfl⟩ o
      obtain ⟨P, Q, -, e, q⟩ := w418427 d.1.1 a.2
      exact ⟨P, Q, (v780494 d).2.2 Q (q _ O MvPolynomial.X_prime (v780494 d) o), e⟩)
    ((w018902 _ θ).symm.trans ((congrArg _ w097175.symm).trans (minpoly.aeval _ _)))
    ((congrArg O.valuation ((w053845 _ θ).symm.trans (congrArg (fun q => Polynomial.aeval θ (Polynomial.derivative q)) w097175.symm))).trans t2) w823203
    (Sum.elim a₁ (Sum.elim a₂ a₃))
  have z : φ ⟨u i, v509008 d i⟩ = 0 := by_contra fun n =>
    d.2.1.ne ((O.valuation_eq_one_iff _).1 (w168457.map_nonunit _ (Ne.isUnit n)))
  unfold v825352
  rw [← i₁, ← i₂, ← i₃, span_eq, span_eq]
  have w429742 := w537204 W R k L
  have w818866 := w537204 W R k S
  filter_upwards [w113447, w544947, w429742.1, (w537204 W R (adjoin k (range u)) L).1, R.ind (adjoin k (range u)) L _ _ (linearIndependent_pow θ),
    (w595857 W R L L).2 σ u D fr, w429742.2.2.1 _ (finite_range g₁), w429742.2.2.1 _ (finite_range g₂), w429742.2.2.1 _ (finite_range g₃),
    w818866.2.2.1 _ (finite_range (φ ∘ a₁)), w818866.2.2.1 _ (finite_range (φ ∘ a₂)), w818866.2.2.1 _ (finite_range (φ ∘ a₃)),
    (mem_inf_of_right (mem_principal_self _) : {p : ℕ | p.Prime} ∈ w727035), R.mem L θ, eventually_all.2 fun l => (w766643 R L).mul (u i) (g₂ l),
    eventually_all.2 fun l => (w766643 R L).mul (u i) (g₃ l)] with p w113447 w544947 ⟨⟨o⟩, ch, pf⟩ ⟨⟨o'⟩, _⟩ li w475049 b₁ b₂ b₃ c₁ c₂ c₃ hp w885046 m₂ m₃ w696705 C' hC' j r' hr' e y hy
  obtain ⟨D', fr', -⟩ := w475049
  obtain ⟨C, hC⟩ := w740347.w196953.w023119 p (w452652 (W k p)) _ σ _ D' hp fr'
  obtain ⟨B, w779923, cs, w845128, mu, ge⟩ := w544947 (w452652 (W k p)) hp (fun c => ⟨w398963 _ c, w285060 c, w285060 c⟩) fr'.ind
    (algebraMap (w452652 (W (adjoin k (range u)) p)) (w452652 (W L p))).fieldRange (fun c => by
      obtain ⟨c, -, rfl⟩ := w806458 c
      exact ⟨w398963 _ (algebraMap k _ c), (w285060 _).symm.trans (w285060 c)⟩)
    (fun j => ⟨w398963 _ ⟨u j, subset_adjoin _ _ ⟨j, rfl⟩⟩, (w285060 _).symm⟩) fun b m q l => by
      choose b' hb using m
      rw [← hb l, Fintype.linearIndependent_iff.1 li b' (Eq.trans (Finset.sum_congr rfl fun l _ => by
        rw [Algebra.smul_def, hb l, Function.comp_apply, w606341 w885046]) q) l, map_zero]
  have t : w398963 (W L p) (u i) ≠ 0 := fr'.ind.ne_zero i
  have w032096 := w094945 (U := fun j => (w398963 (W L p) (u j), w398963 (W S p) (φ ⟨u j, v509008 d j⟩))) hp.pos hC.lin hC.mon hC'.lin hC'.mon t
    ((congrArg _ z).trans w360410) mu ge
  rw [c₁.1, c₂.1, ← range_comp, ← range_comp] at hy
  have la := v761359 (F := w452652 (W k p)) w779923 cs t w032096 (a := w398963 (W L p) ∘ g₁) (b := w398963 (W L p) ∘ g₂) (d := w398963 (W L p) ∘ g₃) (d' := w398963 (W S p) ∘ φ ∘ a₃)
    (fun l => by
      have q := w845128 (.inl l)
      rw [Sum.elim_inl, e₁, one_mul] at q
      rw [one_mul]
      exact q) (fun l => by
      have q := w845128 (.inr (.inl l))
      rw [Sum.elim_inr, Sum.elim_inl, e₂, m₂] at q
      exact q) (fun l => by
      have q := w845128 (.inr (.inr l))
      rw [Sum.elim_inr, Sum.elim_inr, e₃, m₃] at q
      exact q) j (fun x m => by
      rw [range_comp, range_comp, ← b₁.1, ← b₂.1] at m
      rw [range_comp, ← b₃.1]
      exact subset_span (w113447 C hC j r' hr' e x m)) y hy
  rw [range_comp, ← c₃.1] at la
  obtain ⟨x, m, -, q⟩ := w538126.1 la
  exact ⟨x, m, q⟩

theorem w339510 (w676138 : w803620.w846000) (w420516 : w803620.w494866) : w803620.w411425 := by
  intro W R L σ _ _ _ _ _ u s r G H _ w605166 w279730 S _ _ _ O i φ w M d un _ w168457
  have : Algebra.IsAlgebraic ℚ w848704.w687479 := AlgebraicClosure.isAlgebraic ℚ
  exact w620971 w676138 w420516 R u s r G H w605166 w279730 S O i φ w M d un w168457

end w803620.w186228
