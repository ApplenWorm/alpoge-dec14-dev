import P.M67406
import P.M19154
import P.M83412
import P.M86379
import P.M37024

set_option autoImplicit false
noncomputable section
namespace w803620.w230280
open IntermediateField GT w955610 Submodule Set Filter
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349 w199037)
open w740347.w821864 (w682062 w696482 v035323 w537204 w595857)
open w740347.w821864.w961996 (w156232 w579117 w155066 w360410 w499298 w485818 w606341 w463196 w364730 w625997 w285060 w523550)
open w848704 (w687479)
theorem w510753 {K : Type} [Field K] [Algebra w687479 K] (h : v021549 w687479 K) : w682062 w687479 K :=
  { w684624 w687479 K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem v099498 {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : w387038 z D) : w196953 z D :=
  ⟨h.dual, h.tb.1, h.fin, h.v709014⟩
theorem w863920 {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] {p : ℕ} {y : κ → R} {C : R →+ R} {Θ w223361 F : Submodule Ω R} (h : w813283 p y C Θ F)
    (l : Θ ≤ w223361) : w813283 p y C w223361 F := fun a m => (h a m).imp fun _ q => ⟨l q.1, q.2⟩
section
variable {K K' : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'}
theorem w964449 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n K) (h : ∀ i j, A i j ∈ W) : w398963 W A.det = (A.map (w398963 W)).det := by
  let B : Matrix n n W := .of fun i j => ⟨A i j, h i j⟩
  have e : A.det = (B.det : K) := (W.subtype.map_det B).symm
  rw [e, w155066, (w156232 W).map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => (w579117 (h i j)).symm)
theorem w148570 {κ : Type} [Fintype κ] [DecidableEq κ] {D : κ → K → K} {D' : κ → w452652 W → w452652 W} (h : ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (w398963 W a) = w398963 W (D i a))
    {f : Option κ → K} (m : ∀ b, f b ∈ W) : w398963 W (v778588 D f) = v778588 D' (w398963 W ∘ f) := by
  rw [v778588, v778588, w964449]
  · refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    rcases a with _ | a
    · rfl
    · exact (h a _ (m b)).2.symm
  · rintro (_ | a) b
    · exact m b
    · exact (h a _ (m b)).1
variable [Algebra K K'] [w878349 W W'] {U U' : Submodule K K'}
theorem w841755 {g : K'} (h : g ∈ U) : w398963 W' g ∈ w199037 W W' U := subset_span (mem_image_of_mem _ h)
variable (W W') in
theorem w191726 (h : U ≤ U') : w199037 W W' U ≤ w199037 W W' U' := span_mono (image_mono h)
theorem v040221 {σ : Type} (P : MvPolynomial σ K) (h : ∀ s, P.coeff s ∈ W) {x : σ → K'} (m : ∀ i, x i ∈ W') :
    ∃ Q : MvPolynomial σ (w452652 W), (∀ s, Q.coeff s = w398963 W (P.coeff s)) ∧ MvPolynomial.aeval (w398963 W' ∘ x) Q = w398963 W' (MvPolynomial.aeval x P) := by
  classical
  refine ⟨∑ s ∈ P.support, MvPolynomial.monomial s (w398963 W (P.coeff s)), fun s => ?_, ?_⟩
  · simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with e
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 e, w360410]
  · conv_rhs => rw [P.as_sum]
    have q : ∀ s : σ →₀ ℕ, (s.prod fun i k => x i ^ k) ∈ W' := fun s => prod_mem fun i _ => pow_mem (m i) _
    have r : ∀ s, algebraMap K K' (P.coeff s) ∈ W' := fun s => w523550.2 (h s)
    simp only [map_sum, MvPolynomial.aeval_monomial]
    rw [w463196 _ fun s => mul_mem (r s) (q s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [w485818 (r s) (q s), w285060 (W := W), Finsupp.prod, Finsupp.prod, w364730 _ fun i => pow_mem (m i) _]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (w606341 (m i) _).symm)
end
section
variable {W : w696482 w687479} (hW : v035323 W) {K K' ι : Type} [Field K] [Algebra w687479 K] [w682062 w687479 K]
include hW
theorem nz {a : K} (h : a ≠ 0) : ∀ᶠ p in w727035, w398963 (W K p) a ≠ 0 := by
  filter_upwards [hW.mem K a, hW.mem K a⁻¹] with p m m' e
  exact ((w625997 m).1 e).elim h fun n => n m'
variable [Field K'] [Algebra w687479 K'] [w682062 w687479 K'] [Algebra K K'] [IsScalarTower w687479 K K']
variable (K) in
theorem w583709 (a : K') : ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)], w199037 (W K p) (W K' p) (span K {a}) = span _ {w398963 (W K' p) a} := by
  filter_upwards [(w537204 W hW K K').2.2.1 {a} (finite_singleton a)] with p h _
  rw [h.1, image_singleton]
variable [Finite ι]
variable (K) in
theorem w277002 (x : ι → K') (j : ℕ) : ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)], w199037 (W K p) (W K' p) (v657442 K x ^ j) = v657442 _ (w398963 (W K' p) ∘ x) ^ j := by
  filter_upwards [w740347.w821864.w314287.w888474 w537204 hW K (finite_range x) j] with p a _
  rw [v657442, v657442, range_comp, a]
theorem w747348 {U : Submodule K K'} (f : U.FG) (x : ι → K') (j : ℕ) : ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)],
    w199037 (W K p) (W K' p) (U * v657442 K x ^ j) = w199037 (W K p) (W K' p) U * v657442 _ (w398963 (W K' p) ∘ x) ^ j := by
  filter_upwards [w277002 hW K x j, ((w537204 W hW K K').2.2.2 _ _ f ((w346913 x).pow j)).1] with p a b _
  rw [b.1, a]
theorem w455305 {σ : Type} (x : ι → K') (I : σ → ι) {d d' : K'} {l n : ℕ} {P : MvPolynomial σ K} (m : d' ∈ v657442 K x ^ l) (P0 : P ≠ 0) (hP : P.IsHomogeneous n)
    (e : d * d' = MvPolynomial.aeval (x ∘ I) P) : ∀ᶠ p in w727035, ∀ [w878349 (W K p) (W K' p)], n < p ∧ ∃ d' ∈ v657442 (w452652 (W K p)) (w398963 (W K' p) ∘ x) ^ l,
      ∃ P ≠ (0 : MvPolynomial σ (w452652 (W K p))), P.IsHomogeneous n ∧ w398963 (W K' p) d * d' = MvPolynomial.aeval ((w398963 (W K' p) ∘ x) ∘ I) P := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 P0
  filter_upwards [(eventually_gt_atTop n).filter_mono (inf_le_left : w727035 ≤ atTop), w277002 hW K x l, nz hW hs,
    (eventually_all_finset P.support).2 fun s _ => hW.mem K (P.coeff s), eventually_all.2 fun i => hW.mem K' (x i), hW.mem K' d, hW.mem K' d'] with p a b c f g m1 w066881 _
  have f' : ∀ s, P.coeff s ∈ W K p := fun s => by
    by_cases h : s ∈ P.support
    · exact f s h
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨Q, w087246, w105579⟩ := v040221 (W' := W K' p) P f' (x := x ∘ I) fun i => g _
  refine ⟨a, w398963 _ d', ?_, Q, MvPolynomial.ne_zero_iff.2 ⟨s, fun z => c ((w087246 s).symm.trans z)⟩, fun s h => hP fun z => h (by rw [w087246, z, w360410]), ?_⟩
  · rw [← b]; exact w841755 m
  · rw [← w485818 m1 w066881, e, ← w105579]; rfl
end
theorem w067502 (key : w803620.w369628) (w446696 : w803620.w859282) (w676138 : w803620.w846000) (rel : w803620.w243048) : w803620.w197272 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D w976298 ht hD _ _ W hW M x θ e N l K w457948 m hm d hd d0 hK
  have hR : v021549 w687479 R := v021549.trans w976298 hD.fg
  haveI := w510753 w976298
  haveI := w510753 hR
  obtain ⟨D₀, h₀⟩ := (w676138 w687479 Ω w976298 τ t ht).1.exists
  obtain ⟨D', h'⟩ := (w676138 w687479 R hR (τ ⊕ κ) _ (w398686 ht hD.tb)).1.exists
  have w121947 : ∀ i a, D' (.inr i) a = D i a := (rel w687479 Ω R (τ ⊕ κ) κ _ D' D .inr h' hD fun i hi => by
    rcases i with i | i
    · exact ⟨t i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hi).1
  have hI : ∀ I : Option κ → Fin M, ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)], w398963 (W R p) (v778588 (D ·) (x ∘ I)) ≠ 0 → ∃ l', m * l + l' < p ∧
      ∃ d' ∈ v657442 (w452652 (W Ω p)) (w398963 (W R p) ∘ x) ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) (w452652 (W Ω p))), P.IsHomogeneous (m * l + l') ∧
        w398963 (W R p) d * d' = MvPolynomial.aeval ((w398963 (W R p) ∘ x) ∘ I) P := fun I => by
    by_cases z : v778588 (D ·) (x ∘ I) = 0
    · exact .of_forall fun p _ h => absurd (by rw [z, w360410]) h
    · obtain ⟨l', d', a, P, b, c, f⟩ := w446696 Ω R hD.fg κ y D hD M x (m * l) I z d hd d0
      filter_upwards [w455305 hW x I a b c f] with p h _ _
      exact ⟨l', h⟩
  have w213160 : (w850611 Ω (D ·) x).FG := w346913 _
  unfold w449706 w820043
  filter_upwards [eventually_all.2 hI, (w537204 W hW w687479 Ω).1, (w537204 W hW w687479 R).1, w740347.w821864.w314287.w138166, (w595857 W hW Ω R).2 τ t D₀ (v099498 h₀), (w595857 W hW R R).2 _ _ D' (v099498 h'),
    (eventually_gt_atTop (m * (N + e * l + l + 1) + 1)).filter_mono (inf_le_left : w727035 ≤ atTop), eventually_all.2 fun i => hW.mem R (x i), hW.mem R θ, hW.mem R d,
    nz hW w457948.ne, (w537204 W hW Ω R).2.2.1 _ (finite_range x), w747348 hW (fg_span_singleton (R := Ω) θ) x (N + e * (Fintype.card κ + 1) + 1), w583709 hW Ω θ, w747348 hW (w213160.pow e) x N,
    w277002 hW Ω (fun I : Option κ → Fin M => v778588 (D ·) (x ∘ I)) e,
    w747348 hW ((fg_span_singleton (R := Ω) (θ ^ (Fintype.card κ + 2))).mul (w213160.pow 1)) x (Fintype.card κ + 2 - 1 * (Fintype.card κ + 1)),
    w747348 hW (fg_span_singleton (R := Ω) (θ ^ (Fintype.card κ + 2))) (fun I : Option κ → Fin M => v778588 (D ·) (x ∘ I)) 1, w583709 hW Ω (θ ^ (Fintype.card κ + 2))]
    with p hI w802905 w538570 pp w456038 w475049 w641148 w382937 w885046 w401937 w010263 w504903 c1 c2 w915672 w905775 w383179 w550517 w548892 _ C j J hC hp w513829
  obtain ⟨⟨_⟩, _, _⟩ := w802905
  obtain ⟨⟨_⟩, -⟩ := w538570
  obtain ⟨E₀, f₀, -⟩ := w456038
  obtain ⟨E, f, hE⟩ := w475049
  haveI : IsScalarTower (w452652 (W w687479 p)) (w452652 (W Ω p)) (w452652 (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := w740347.w821864.w314287.w806458 _ c
    rw [← w285060, ← w285060, ← w285060, ← IsScalarTower.algebraMap_apply]
  have w337609 : w398963 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (w452652 (W Ω p)) (w452652 (W R p)) ∘ w398963 (W Ω p) ∘ t) (w398963 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact w285060 _
    · rfl
  rw [w337609] at f hC
  have w784294 : ∀ I : Option κ → Fin M, w398963 (W R p) (v778588 (D ·) (x ∘ I)) = v778588 (E <| .inr ·) ((w398963 (W R p) ∘ x) ∘ I) := fun I =>
    w148570 (fun i a m => by have := hE (.inr i) a m; rw [w121947] at this; exact this) fun b => w382937 _
  have w638097 : v657442 (w452652 (W Ω p)) (w398963 (W R p) ∘ fun I : Option κ → Fin M => v778588 (D ·) (x ∘ I)) = w850611 (w452652 (W Ω p)) (E <| .inr ·) (w398963 (W R p) ∘ x) := congrArg (v657442 _) (funext w784294)
  have md' : w558391 (w452652 (W Ω p)) (w398963 (W R p) ∘ y) (E <| .inr ·) (w398963 (W R p) ∘ x) (w398963 (W R p) θ) e N := by
    refine ⟨?_, ?_, w010263, w457948.pos, ?_⟩
    · have := image_mono (f := w398963 (W R p)) w457948.mem
      rwa [image_insert_eq, w499298, ← range_comp, ← range_comp] at this
    · rw [range_comp]; exact w504903.2 w457948.top
    · have := w191726 (W Ω p) (W R p) w457948.cert
      rwa [c1, c2, w915672, w850611, w905775, w638097] at this
  have w038366 : w199037 (W Ω p) (W R p) (w467740 Ω (D ·) x θ (Fintype.card κ + 2) 1) = w467740 (w452652 (W Ω p)) (E <| .inr ·) (w398963 (W R p) ∘ x) (w398963 (W R p) θ) (Fintype.card κ + 2) 1 := by
    rw [w467740, w383179, w850611, w550517, w548892, w638097, w606341 w885046, w467740]
  have hj : N + e * l + l + 1 < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have hJ' : J + e * l = e * (Fintype.card κ + 2) * j + 1 := by rw [w513829, hm, Nat.add_sub_cancel]
  have h1 : j ≤ (Fintype.card κ + 2) * j := Nat.le_mul_of_pos_left j (by omega)
  have h2 : j ≤ e * (Fintype.card κ + 2) * j := Nat.le_mul_of_pos_left j (Nat.mul_pos w457948.pos (by omega))
  beta_reduce
  rw [w038366]
  refine w863920 (key p (w452652 (W w687479 p)) (w452652 (W Ω p)) (w452652 (W R p)) τ κ _ _ E₀ E C pp f₀ f hC M _ _ e N _ m l j J (w398963 _ d) md' rfl hm hp hJ' (by omega) (by omega) (by omega)
    fun I h => hI I (by rwa [w784294])) (mul_le_mul' le_rfl ((span_singleton_le_iff_mem _ _).2 ?_))
  rw [← w606341 w885046, ← w485818 (pow_mem w885046 _) w401937]
  exact w841755 hK
end w803620.w230280
