import Mathlib
import P.M71941
import P.M95539
set_option autoImplicit false
noncomputable section
namespace w228282.w468798.w799655
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open MvPolynomial (eval monomial rename)

section
variable {X ι n : Type} {𝒩 : Subring (X → ℂ)}
theorem w841512 (s : Finset ι) {f : ι → X → ℂ} (h : ∀ i, f i ∈ 𝒩) : (fun w => ∑ i ∈ s, f i w) ∈ 𝒩 := by
  have h1 := 𝒩.sum_mem (t := s) fun i _ => h i
  rwa [Finset.sum_fn] at h1
theorem v952861 [Fintype ι] {K : Subfield ℂ} (hK : ∀ t ∈ K, (fun _ => t) ∈ 𝒩) {φ : X → ι → ℂ}
    (h : ∀ i, (fun w => φ w i) ∈ 𝒩) {R : MvPolynomial ι ℂ} (hR : Over K R) : (fun w => eval (φ w) R) ∈ 𝒩 := by
  simp only [MvPolynomial.eval_eq']
  refine w841512 _ fun α => 𝒩.mul_mem (hK _ (hR α)) ?_
  have h1 := 𝒩.prod_mem (t := Finset.univ) fun i _ => 𝒩.pow_mem (h i) (α i)
  rwa [Finset.prod_fn] at h1
theorem w182028 [Fintype n] [DecidableEq n] {N : X → Matrix n n ℂ} (h : ∀ i j, (fun x => N x i j) ∈ 𝒩) :
    (fun x => (N x).det) ∈ 𝒩 ∧ ∀ i j, (fun x => (N x).adjugate i j) ∈ 𝒩 := by
  let N' : Matrix n n 𝒩 := of fun i j => ⟨_, h i j⟩
  let φ : X → 𝒩 →+* ℂ := fun x => (Pi.evalRingHom _ x).comp 𝒩.subtype
  refine ⟨?_, fun i j => ?_⟩
  · convert N'.det.2 using 1
    exact funext fun x => ((φ x).map_det N').symm
  · convert (N'.adjugate i j).2 using 1
    exact funext fun x => (congrFun (congrFun ((φ x).map_adjugate N') i) j).symm
end

theorem w272286 {d : Type} {K : Subfield ℂ} {a : d → ℂ} (ha : AlgebraicIndependent K a) {h : MvPolynomial d ℂ}
    (hK : Over K h) (h0 : h ≠ 0) : eval a h ≠ 0 := fun e => by
  have e1 : MvPolynomial.map (algebraMap K ℂ) (∑ α ∈ h.support, monomial α (⟨_, hK α⟩ : K)) = h := by
    simp only [map_sum, MvPolynomial.map_monomial]
    exact h.as_sum.symm
  rw [← e1, MvPolynomial.eval_map] at e
  rw [algebraicIndependent_iff.1 ha _ e, map_zero] at e1
  exact h0 e1.symm

theorem w951557 {d1 d2 : Type} {K : Subfield ℂ} {a : d1 ⊕ d2 → ℂ} {t : ℂ} (h : w715725 K (a ∘ .inl) t) : w715725 K a t := by
  obtain ⟨P, h0, h1, h2⟩ := h
  refine ⟨P.map (rename (R := ℂ) Sum.inl).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 h0, fun k α => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    change (rename Sum.inl (P.coeff k)).coeff α ∈ K
    by_cases e : (rename Sum.inl (P.coeff k)).coeff α = 0
    · rw [e]; exact K.zero_mem
    obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ e
    rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
    exact h1 k u
  · rw [← h2, w634623, w634623, Polynomial.map_map]
    congr 2
    exact RingHom.ext fun R => MvPolynomial.eval_rename _ _ R

theorem w993937 {d : Type} [Fintype d] {K : Subfield ℂ} {a : d → ℂ} {ψ ψ' : (d → ℂ) → ℂ} (h : w180107 K a ψ)
    (e : ∀ᶠ w in 𝓝 a, ψ w = ψ' w) : w180107 K a ψ' :=
  let ⟨h1, P, h2, h3, h4⟩ := h
  ⟨h1.congr e, P, h2, h3, (h4.and e).mono fun _ hw => hw.2 ▸ hw.1⟩

theorem w680777 (c0 : w810138.w468798.v458626) (w708151 : w135584) {d ι : Type} [Fintype d] [Fintype ι] {K : Subfield ℂ} {a : d → ℂ}
    (ha : AlgebraicIndependent K a) (t : ι → ℂ) (ht : ∀ j, w715725 K a (t j)) :
    ∃ (Q : w273579 d ι) (φ : (d → ℂ) → ι → ℂ), eval a Q.h ≠ 0 ∧ φ a = t ∧ ∀ j, w269166 K (Q.P j) ∧
      w180107 K a (fun w => φ w j) ∧ ∀ᶠ w in 𝓝 a, w634623 (Q.P j) w (φ w j) = 0 := by
  choose P h0 h1 h2 using ht
  obtain ⟨Q, w087246, w105579⟩ := w708151 d ι K P fun j => ⟨h0 j, h1 j⟩
  have w358612 := w272286 ha w087246 Q.ne
  have r1 : ∀ j, w634623 (Q.P j) a (t j) = 0 := fun j => by
    obtain ⟨n, -, R, e⟩ := (w105579 j).2.1
    have e1 := congrArg (fun S => w634623 S a (t j)) e
    have e2 : (Polynomial.map (eval a) (P j)).eval (t j) = 0 := h2 j
    simp only [w634623, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul, e2,
      zero_mul] at e1
    exact pow_eq_zero_iff'.1 e1 |>.1
  have r2 : ∀ j, w634623 (Polynomial.derivative (Q.P j)) a (t j) ≠ 0 := fun j e => by
    obtain ⟨u, v, e0⟩ := Q.sep j
    have e1 := congrArg (fun S => w634623 S a (t j)) e0
    have e2 := r1 j
    unfold w634623 at e e1 e2
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul, e, e2, mul_zero,
      add_zero, Polynomial.map_C, Polynomial.eval_C] at e1
    exact w358612 e1.symm
  choose φ p1 p2 w042049 _ using fun j => c0 d _ a _ (r1 j) (r2 j)
  exact ⟨Q, fun w j => φ j w, w358612, funext p2, fun j => ⟨(w105579 j).1, ⟨p1 j, _, fun e => r2 j (by simp [e, w634623]), (w105579 j).1,
    w042049 j⟩, w042049 j⟩⟩

theorem w298366 : w283148 := by
  intro u1 w780697 c0 w809400 w615340 w708151 w183657 w881948 G m d1 d2 _ _ _ _ _ U v1 C K 𝒢 a σ y v w573381 sep full fin w628036 w131620 ha hσ hx hy w557112 flag
  obtain ⟨𝒩, hN, hK, hX, h⟩ := w183657 _ K a ha
  have w464246 : ∀ φ ∈ 𝒩, AnalyticAt ℂ φ a := fun φ hφ => ((hN φ).1 hφ).1
  have flat : ∀ ψ ∈ 𝒩, w715725 K (a ∘ .inl) (ψ a) → ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ ψ a z = 0 := by
    intro ψ hψ ⟨P, p0, p1, p2⟩
    have h1 : (fun w : d1 ⊕ d2 → ℂ => w634623 P (fun i => w (.inl i)) (ψ w)) ∈ 𝒩 := by
      simp only [w634623, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact w841512 _ fun k => 𝒩.mul_mem (v952861 hK (fun i => hX _) (p1 k)) (𝒩.pow_mem hψ k)
    obtain ⟨D, d1, d2, d3⟩ := _root_.eventually_nhds_iff.1
      (((h _ h1).2.2.1 p2).and (w464246 ψ hψ).eventually_analyticAt)
    exact w809400.2 _ _ D ψ d2 (fun w hw => (d1 w hw).2) ⟨P, p0, fun w hw => (d1 w hw).1⟩ a d3
  obtain ⟨Q, φ, w087246, w105579, w358612⟩ := w680777 c0 w708151 ha (Sum.elim (U.x v) fun x : w768082 G × w768082 G => y x.1 x.2)
    (by rintro (j | j); exacts [w951557 (hx j), hy _ _])
  obtain ⟨Q', τ, -, t2, w823203⟩ := w680777 c0 w708151 ha σ fun p => w951557 (hσ p)
  have w581514 : ∀ p, (fun w => τ w p) ∈ 𝒩 := fun p => (hN _).2 (w823203 p).2.1
  obtain ⟨ξ, hξ⟩ : ∃ ξ : (d1 ⊕ d2 → ℂ) → m → ℂ, ∀ w j, ξ w j = φ w (.inl j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨w656176, hgm⟩ : ∃ w656176 : (d1 ⊕ d2 → ℂ) → v460876 G ℂ, ∀ w i j, w656176 w i j = φ w (.inr (i, j)) :=
    ⟨fun w => of fun i j => φ w (.inr (i, j)), fun _ _ _ => rfl⟩
  have w844367 : ∀ j, (fun w => ξ w j) ∈ 𝒩 := fun j => by simp only [hξ]; exact (hN _).2 (w358612 _).2.1
  have w571971 : ∀ i j, (fun w => w656176 w i j) ∈ 𝒩 := fun i j => by simp only [hgm]; exact (hN _).2 (w358612 _).2.1
  have w471388 : ξ a = U.x v := funext fun j => by rw [hξ, w105579]; rfl
  have ga : w656176 a = y := Matrix.ext fun i j => by rw [hgm, w105579]; rfl
  obtain ⟨hW, hμ⟩ := full.all
  obtain ⟨ψ, l1, w079641, w166225⟩ := w881948 G m U C.f sep v w573381 (C.w667821 v (hW ▸ w573381))
  rw [← w471388] at l1 w079641 w166225
  have w397484 : AnalyticAt ℂ ξ a := analyticAt_pi_iff.2 fun j => w464246 _ (w844367 j)
  have w567294 : AnalyticAt ℂ (fun w => ξ w ∘ C.f) a := analyticAt_pi_iff.2 fun p => w464246 _ (w844367 (C.f p))
  obtain ⟨s, hs⟩ : ∃ s : (d1 ⊕ d2 → ℂ) → w541248 G, s = ψ ∘ fun w => ξ w ∘ C.f := ⟨_, rfl⟩
  have as : AnalyticAt ℂ s a := hs ▸ l1.comp (f := fun w => ξ w ∘ C.f) w567294
  have w537118 : s a = v := by rw [hs]; exact w079641
  have w512847 : ∀ z, z ∈ U.x '' U.Ω ↔ ∀ P ∈ 𝒢, eval z P = 0 := fun z => by
    rw [← w131620.2, MvPolynomial.zeroLocus_span]; rfl
  have e1 : ∀ᶠ w in 𝓝 a, U.x (s w) = ξ w := by
    filter_upwards [w397484.continuousAt.eventually w166225, fin.eventually_all.2 fun P hP =>
      (h _ (v952861 hK w844367 (w628036 P hP))).2.2.1 ((w512847 _).1 ⟨v, w573381, w471388.symm⟩ P hP)] with w w456038 w475049
    rw [hs]
    exact w456038 ((w512847 _).2 w475049)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (show ∀ᶠ w in 𝓝 a, U.x (s w) = ξ w ∧ s w ∈ U.Ω ∧
      AnalyticAt ℂ s w ∧ (∀ x : w768082 G × w768082 G, AnalyticAt ℂ (fun w => w656176 w x.1 x.2) w) ∧ eval w Q.h ≠ 0 ∧
      (w656176 w).det ≠ 0 ∧ ∀ j, w634623 (Q.P j) w (φ w j) = 0 from
    e1.and ((as.continuousAt.eventually (U.isOpen.mem_nhds (w537118 ▸ w573381))).and (as.eventually_analyticAt.and
      ((eventually_all.2 fun x : w768082 G × w768082 G => (w464246 _ (w571971 x.1 x.2)).eventually_analyticAt).and
        (((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne w087246).and
          (((w464246 _ (w182028 w571971).1).continuousAt.eventually_ne (ga ▸ w557112)).and (eventually_all.2 fun j => (w358612 j).2.2)))))))
  choose n hn using full.w074208
  obtain ⟨E, hE⟩ : ∃ E : (d1 ⊕ d2 → ℂ) → (d1 ⊕ d2 → ℂ) → v460876 G ℂ, ∀ w z, E w z = w069117 ℂ w656176 w z -
    w656176 w * ∑ k, fderiv ℂ (fun w => ξ w (C.f k)) w z • (of fun i j => ξ w (n k i j) : v460876 G ℂ) := ⟨_, fun _ _ => rfl⟩
  have key : ∀ w ∈ ball a ε, (∀ z, w069117 ℂ (fun w => w656176 w * (C.w517287 (s w))⁻¹) w z = E w z * (C.w517287 (s w))⁻¹) ∧
      ∀ i, v407895 (fun w => w656176 w * (C.w517287 (s w))⁻¹) i w = E w (Pi.single i 1) * (w656176 w)⁻¹ := by
    intro w hw
    obtain ⟨w456038, w475049, w303567, w824431, -⟩ := hb w hw
    have w586492 := (C.ne _ (hW ▸ w475049)).2
    have u := isUnit_iff_ne_zero.2 w586492
    have g1 : w906474 ℂ (fun w => C.w517287 (s w)) {w} := fun i j x hx => by
      rw [hx]
      exact AnalyticAt.comp (g := fun v => C.w517287 v i j) (f := s) (C.w681595 i j _ w475049) w303567
    have g2 : w906474 ℂ w656176 {w} := fun i j x hx => by rw [hx]; exact w824431 (i, j)
    have w731638 : ∀ z, w069117 ℂ (fun w => w656176 w * (C.w517287 (s w))⁻¹) w z = E w z * (C.w517287 (s w))⁻¹ := fun z => by
      have c1 := C.conn _ (hW ▸ w475049) (fderiv ℂ s w z)
      simp only [hμ, Pi.one_apply, inv_one, one_smul] at c1
      have c2 : ∀ k, fderiv ℂ (fun y => U.x y (C.f k)) (s w) (fderiv ℂ s w z) • C.B k (s w) =
          fderiv ℂ (fun w => ξ w (C.f k)) w z • (of fun i j => ξ w (n k i j) : v460876 G ℂ) := fun k => by
        have w915672 : (fun w => ξ w (C.f k)) =ᶠ[𝓝 w] (fun y => U.x y (C.f k)) ∘ s :=
          (isOpen_ball.eventually_mem hw).mono fun x hx => (congrFun (hb x hx).1 _).symm
        rw [w915672.fderiv_eq, fderiv_comp w (analyticAt_pi_iff.1 (U.w464246 _ w475049) _).differentiableAt w303567.differentiableAt]
        congr 1
        exact Matrix.ext fun i j => by rw [hn k i j _ w475049, w456038]; rfl
      rw [((u1 ℂ _ {w}).1 _ _ _ _ _ g2 (((u1 ℂ _ {w}).2.2 _ _ g1).2.2 fun x hx => by rw [hx]; exact w586492)).2 w rfl,
        (w780697 ℂ _ _ _ w z g1 w586492).1, w716633 (f := C.w517287) (fun i j => (C.w681595 i j _ w475049).differentiableAt)
          w303567.differentiableAt, c1, Matrix.nonsing_inv_mul_cancel_left _ _ u, hE, Matrix.sub_mul, Matrix.mul_neg,
        ← sub_eq_add_neg, Matrix.mul_assoc]
      simp only [c2]
    exact ⟨w731638, fun i => by
      rw [v407895, w731638, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ u, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ u]⟩
  have w798017 : ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → ∀ j, fderiv ℂ (fun w => ξ w j) a z = 0 :=
    fun z hz j => flat _ (w844367 j) (by simpa only [w471388] using hx j) z hz
  have w488808 := key a (mem_ball_self hε)
  refine ⟨Q, ball a ε, s, w656176, ⟨⟨isOpen_ball, convex_ball a ε, mem_ball_self hε⟩,
    ⟨fun w hw => (hb w hw).2.2.1, fun i j w hw => (hb w hw).2.2.2.1 (i, j)⟩, fun w hw => ?_, ?_⟩, w537118, ga,
    fun j => (w358612 j).1, fun j => w993937 ((hN _).1 (w844367 j)) (e1.mono fun w hw => (congrFun hw j).symm),
    fun z hz => ?_, fun i p q => ?_, fun i => ?_, fun δ hδ e => ?_⟩
  · obtain ⟨w456038, w475049, -, -, w353047, w629055, w839076⟩ := hb w hw
    refine ⟨⟨w353047, w475049, ?_⟩, w629055⟩
    rintro (j | j)
    · rw [← w839076 (.inl j), ← hξ, ← w456038]; rfl
    · rw [← w839076 (.inr j), ← hgm]; rfl
  · rw [ga, w537118, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 w557112)]
  · have h1 : fderiv ℂ (fun w => ξ w ∘ C.f) a z = 0 := by
      rw [show (fun w => ξ w ∘ C.f) = fun w p => ξ w (C.f p) from rfl,
        fderiv_pi fun p => (w464246 _ (w844367 (C.f p))).differentiableAt]
      exact funext fun p => w798017 z hz _
    rw [hs, fderiv_comp a l1.differentiableAt w567294.differentiableAt, ContinuousLinearMap.comp_apply, h1, map_zero]
  · refine w993937 (ψ := fun w => (E w (Pi.single i 1) * (w656176 w)⁻¹) p q) ((hN _).1 ?_)
      (Filter.mem_of_superset (ball_mem_nhds a hε) fun w hw => congrFun (congrFun ((key w hw).2 i).symm p) q)
    simp only [hE, Matrix.mul_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.inv_def,
      Ring.inverse_eq_inv, smul_eq_mul, of_apply, w069117]
    exact w841512 _ fun l => 𝒩.mul_mem (𝒩.sub_mem ((h _ (w571971 p l)).1 i) (w841512 _ fun l' => 𝒩.mul_mem (w571971 p l')
      (w841512 _ fun k => 𝒩.mul_mem ((h _ (w844367 _)).1 i) (w844367 _))))
      (𝒩.mul_mem ((h _ (w182028 w571971).1).2.1 (ga ▸ w557112)) ((w182028 w571971).2 l q))
  · have hz : ∀ j, (Pi.single (.inr i) 1 : d1 ⊕ d2 → ℂ) (.inl j) = 0 := fun j => Pi.single_eq_of_ne Sum.inl_ne_inr 1
    have w131407 : ∀ p q, (fun w => sym (τ w) p q) ∈ 𝒩 := fun p q => by
      by_cases e : p ≤ q
      · simp only [sym, of_apply, dif_pos e]; exact w581514 _
      · simp only [sym, of_apply, dif_neg e]; exact w581514 _
    rw [w488808.2, hE, ← t2]
    simp only [w798017 _ hz, zero_smul, Finset.sum_const_zero, Matrix.mul_zero, sub_zero]
    refine w615340 G _ w656176 τ a _ (fun p q x hx => by rw [hx]; exact w464246 _ (w571971 p q))
      (analyticAt_pi_iff.2 fun p => w464246 _ (w581514 p)) ?_ (ga ▸ w557112) ?_
    · refine (eventually_all.2 fun x : Fin G × Fin G => (h _ (𝒩.sub_mem (w571971 (.inl x.1) (.inr x.2))
        (w841512 Finset.univ fun l => 𝒩.mul_mem (w131407 x.1 l) (w571971 (.inr l) (.inr x.2))))).2.2.1 ?_).mono fun w hw =>
          Matrix.ext fun p q => sub_eq_zero.1 (hw (p, q))
      rw [← ga, ← t2] at flag
      exact sub_eq_zero.2 (congrFun (congrFun flag x.1) x.2)
    · rw [fderiv_pi fun p => (w464246 _ (w581514 p)).differentiableAt]
      exact funext fun p => flat _ (w581514 p) (by simpa only [t2] using hσ p) _ hz
  · have h1 : w069117 ℂ w656176 a (fun i => δ (a i)) = y.map δ :=
      Matrix.ext fun i j => ((h _ (w571971 i j)).2.2.2 δ hδ).symm.trans (by rw [← ga]; rfl)
    have h2 : ∀ k, fderiv ℂ (fun w => ξ w (C.f k)) a (fun i => δ (a i)) • (of fun i j => ξ a (n k i j) : v460876 G ℂ) =
        δ (U.x v (C.f k)) • C.B k v := fun k => by
      rw [← (h _ (w844367 (C.f k))).2.2.2 δ hδ, w471388]
      congr 1
      exact Matrix.ext fun i j => (hn k i j v w573381).symm
    rw [w488808.1, hE, h1, ga]
    simp only [h2]
    rw [← e, sub_self, Matrix.zero_mul]

end w228282.w468798.w799655
