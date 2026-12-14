import P.M65086
import P.M25467
import P.M53412
import P.M81649

set_option autoImplicit false
noncomputable section
namespace w581521.w568236
open Matrix Filter w581521.w380013 w581521.w380013.w559729
open w692049 (w555103)
variable {n l m p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {t : Fin m → R} {η : R →+* S} {h : R} {M N : w427199 n A}

theorem w682062.w368920 (r : w682062 p t) : w862183 p t := fun B _ I c w584435 x τ s =>
  by simpa only [RingHom.ext_iff, RingHom.comp_apply, Ideal.Quotient.eq] using
    w726954.w895915 p m R t r.1 r.2.2 B I c w584435 ((Ideal.Quotient.mk I).comp x) τ fun i => Ideal.Quotient.eq.2 (s i)
theorem w682062.v113605 (r : w682062 p t) : Prime (p : R) :=
  have := r.2.1
  have := (Ideal.Quotient.mk (Ideal.span {(p : R)})).domain_nontrivial
  (Ideal.span_singleton_prime r.1.1.ne_zero).1 ((Ideal.Quotient.isDomain_iff_prime _).1 r.2.1)
theorem w682062.v042246 (r : w682062 p t) (hp : p.Prime) : CharP (R ⧸ Ideal.span {(p : R)}) p :=
  have := r.2.1
  (CharP.charP_iff_prime_eq_zero hp).2 ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 dvd_rfl)
theorem w859874.v164908 (P : Prime (p : R)) (c : w859874 p η h) : ¬ (p : R) ∣ h := fun d => P.not_dvd_one (c.2.2.1 1
  ((map_natCast η p ▸ map_dvd η d).trans c.2.1.dvd))
theorem w691110 : w820100 := fun p m R _ t hp r => by
  have := Fact.mk hp
  have := r.v042246 hp
  obtain ⟨pa, _, f, w621253, w785716⟩ := id r
  obtain ⟨_, _, -⟩ := w717594 w621253 w785716
  have := pa.2
  obtain ⟨φ, ⟨e, -⟩, -⟩ := w726954.w895915 p m R t pa r.2.2 R _ this (Ideal.mem_span_singleton_self _)
    ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => t i ^ p) fun i => rfl
  refine ⟨r.v113605, (w276991 r.v113605 pa.1).1, (w276991 r.v113605 pa.1).2, r.w368920, ⟨φ, fun f => Ideal.Quotient.eq.1
    (DFunLike.congr_fun e f)⟩, fun S _ η h c => ?_⟩
  obtain ⟨w674330, w399631⟩ := w308106 c.2.1 c.2.2.1 c.2.2.2
  let _ := (Ideal.quotientMap _ η (w729517 (p := p) η)).toAlgebra
  have r' : w682062 p (η ∘ t) := ⟨c.1, IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors
    (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (c.v164908 r.v113605))), _, RingHom.Etale.stableUnderComposition _ _ w621253
      (Algebra.Etale.of_isLocalizationAway (Ideal.Quotient.mk _ h)), fun i => congrArg (Ideal.quotientMap _ η (w729517 η)) (w785716 i)⟩
  refine ⟨r', (injective_iff_map_eq_zero _).2 fun z e => (w962166 (π := (p : R))).1 z fun k =>
    w054314 c.1.1 c.2.2.1 k z (e ▸ dvd_zero _), fun A _ I x _ w584435 u => existsUnique_of_exists_of_unique ?_ fun y y' a b => ?_⟩
  · have u' : IsUnit (Ideal.quotientMap (I := .span {(p : R)}) I x ((Ideal.span_singleton_le_iff_mem _).2 (by simpa))
      (Ideal.Quotient.mk _ h)) := u.map (Ideal.Quotient.mk I)
    have k := fun z => IsLocalization.Away.lift_eq (S := S ⧸ Ideal.span {(p : S)}) _ u' (Ideal.Quotient.mk _ z)
    obtain ⟨y, ⟨w223984, y2⟩, -⟩ := w726954.w895915 p m S _ c.1 r'.2.2 A I ‹_› w584435 ((IsLocalization.Away.lift _ u').comp
      (Ideal.Quotient.mk (.span {(p : S)}))) (fun i => x (t i)) fun i => (k _).symm
    exact ⟨y, r.w368920.ext w584435 (fun z => Ideal.Quotient.eq.1 ((DFunLike.congr_fun w223984 _).trans (k z))) y2⟩
  · have a : ∀ z, y (η z) = x z := DFunLike.congr_fun a
    have b : ∀ z, y' (η z) = x z := DFunLike.congr_fun b
    refine r'.w368920.ext w584435 (fun s => ?_) fun i => (a _).trans (b _).symm
    obtain ⟨k, z, w, e⟩ := c.2.2.2 s
    have e1 := congrArg y e
    have e2 := congrArg y' e
    simp only [map_sub, map_mul, map_pow, map_natCast, a, b] at e1 e2
    rw [← I.unit_mul_mem_iff_mem (u.pow k), show x h ^ k * (y s - y' s) = p * (y w - y' w) by linear_combination e1 - e2]
    exact I.mul_mem_right _ w584435
theorem v220345 (hp : p.Prime) {t' : Fin m → S} (r : w682062 p t') (e : w862183 p t) (e' : w862183 p (η ∘ t)) {φ : R →+* R} (c : Lift p φ) :
    ∃ φ', Lift p φ' ∧ φ'.comp η = η.comp φ := by
  obtain ⟨ψ, k⟩ := (w691110 p m S t' hp r).2.2.2.2.1
  have := r.1.2
  obtain ⟨φ', ⟨a, b⟩, -⟩ := e' S _ this (Ideal.mem_span_singleton_self _) ψ (fun i => η (φ (t i))) fun i => by
    simpa using neg_mem (w411717 (x := η) k c (t i))
  have k' : Lift p φ' := fun f => by simpa using add_mem (a f) (k f)
  exact ⟨φ', k', e.ext (Ideal.mem_span_singleton_self _) (w411717 k' c) b⟩
theorem w051284 (d : w927134 A) (a : w925180 H μ M) : w925180 H μ (M.map d) := fun i j c => (congrArg d (a i j c)).trans (map_zero d)
theorem w729893 : w880304 := fun _ _ H s => (v392561 s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R S _ _ a b η o _ r k o' ⟨e, he⟩ r' w109143 w379032 fl => by
  have := o'.pad.2
  have := Fact.mk hp
  have G := (g.2 p μ hp l w).2 S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have J : IsUnit (of fun i j => b.d i (η (a.t j))).det := by
    refine isUnit_of_mul_isUnit_left (y := (of fun i j => (k⁻¹ *ᵥ fun c => η (a.A i c)) (e j).1).det) ?_
    rw [← det_mul]
    convert he using 2
    ext i j
    have q : ∀ v, (v139598 H μ S *ᵥ ad H.L S v *ᵥ G.h) (e j).1 = v (e j).1 := fun v => by
      rw [L.w605519 _ G.h, G.w371642]; simp [v139598, w601201, mulVec_diagonal, (e j).2.1]
    have := congrArg (fun M => (v139598 H μ S *ᵥ (k⁻¹ * M) *ᵥ G.h) (e j).1) (fl i)
    simp only [mul_add, nonsing_inv_mul_cancel_left _ _ (w433939 w109143), ← mul_assoc k⁻¹ _ k, (w860305 w109143).1.2,
      nonsing_inv_mul_cancel_right _ _ (w433939 w109143), add_mulVec, mulVec_add, G.w767007 (w318516 (v165967 w379032 (w433939 w109143)) (w051284 _ w379032)),
      zero_add, q] at this
    simpa [o'.dt, mulVec_sum, mulVec_smul, mul_apply, ite_apply] using this.symm
  have e' : w862183 p (η ∘ a.t) := o'.w368920.w683317 o'.dt J
  obtain ⟨-, _, f, w621253, w785716⟩ := id r
  obtain ⟨-, _, f', w202723, ft'⟩ := id r'
  have := r'.v042246 hp
  refine ⟨J, fun z d => by_contra fun c => ?_, fun φ => v220345 hp r' o.w368920 e', fun V _ _ x x' _ u v =>
    (w717594 w202723 ft').2.2.1.elim fun _ y => e'.v807956 y u fun i => DFunLike.congr_fun v _⟩
  obtain ⟨Q, q, y⟩ := (w717594 w621253 w785716).2.2.2 z c
  obtain ⟨u, v, y⟩ := Ideal.mem_span_pair.1 y
  refine e'.v255836 (Ideal.Quotient.mk (.span {(p : S)})) q ?_
  rw [show MvPolynomial.aeval (η ∘ a.t) Q = η (MvPolynomial.aeval a.t Q) from
    ((MvPolynomial.map_aeval _ η Q).trans (MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl)).symm, ← y, map_add, map_mul, map_mul, map_natCast]
  exact dvd_add (d.mul_left _) (dvd_mul_left _ _)⟩

theorem w830815 (τ : A →+* S) : τ (w380013.w644965 H μ M) = w380013.w644965 H μ (M.map τ) := τ.map_det _
theorem w620528 (c : ∀ i j k, H.wt i ⬝ᵥ μ = 1 → H.wt j ⬝ᵥ μ = 1 → H.wt k ⬝ᵥ μ ≠ 1 → M i k * N k j = 0) :
    w380013.w644965 H μ (M * N) = w380013.w644965 H μ M * w380013.w644965 H μ N := (congrArg det (Matrix.ext fun i j => by
  rw [submatrix_apply, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (H.wt · ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := .univ) fun (k : {k // ¬ H.wt k ⬝ᵥ μ = 1}) _ => c _ _ _ i.2 j.2 k.2, add_zero]; rfl)).trans (det_mul _ _)
theorem w688766 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (f : w925180 H μ N) : w380013.w644965 H μ (M * N) = w380013.w644965 H μ M * w380013.w644965 H μ N :=
  w620528 fun _ j k _ a b => mul_eq_zero_of_right _ (f k j (by have := abs_le.1 (w k); omega))
theorem w581500 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (a : w231902 H Λ M) (f : w925180 H μ M) : IsUnit (w380013.w644965 H μ M) :=
  isUnit_of_mul_isUnit_right (x := w380013.w644965 H μ M⁻¹) (by
    rw [← w688766 w f, nonsing_inv_mul _ (w433939 a), w380013.w644965, submatrix_one _ Subtype.val_injective, det_one]; exact isUnit_one)
theorem w274223 {a : w151962 n m R} {I : Ideal A} {x : R →+* A} : w568236 H a I x x 1 := by
  refine ⟨fun _ => by simp, fun J => if J = 0 then 1 else 0, fun J => ?_, fun j => (eventually_gt_atTop 0).mono fun N z r c => ?_⟩
  · by_cases c : J = 0
    · simp [c]
    · simp only [if_neg c, sub_self, smul_zero]; exact (w727035.w785770 c).symm
  · rw [Finset.sum_eq_single_of_mem 0 (by simpa using fun _ => z) fun J _ c => by simp only [if_neg c, zero_smul],
      show ((List.finRange m).flatMap fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] from
        List.flatMap_eq_nil_iff.2 fun _ _ => rfl]
    simp [w380013.w324956]
theorem v745273 : w809085 := fun _ _ H s => (v392561 s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ => by
  have o := w254398 ok
  have p2 : p ≠ 2 := by have := (g.2 p μ hp l w).1; omega
  obtain ⟨k, w456038, w475049⟩ := ok.wn
  refine ⟨?_, fun φ x e => ⟨1, e ▸ w274223, (one_mul _).symm⟩, ?_, fun f => ?_, fun u => ?_⟩
  · rintro m' b η k _ w557745 fl ⟨Y₀, t₀, rfl⟩ cm B _ ψ x _ _ pa w384715 ⟨Y₁, t₁, rfl⟩ ⟨Y₂, t₂, rfl⟩
    have h := w206300 hp p2 pa
    obtain ⟨Y₃, t₃, -⟩ := o.w649965 hp h (x := (x.comp b.φ).comp η) (x' := (ψ.comp x).comp η) fun f => t₁.1 (η f)
    have z := w660661 x (v011502 x) t₀
    rw [w697109, (o.w649965 hp h t₂.1).unique t₂ (o.w948337 hp h z.1 z t₃.1 t₃), show a.G.map (x.comp η) = (a.G.map η).map x from rfl,
      mul_assoc Y₃, mul_assoc Y₃, ← Matrix.map_mul, ← Matrix.map_mul, cm, Matrix.map_mul, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) ((w254398 w557745).w812350 hp h t₁.1 t₁ o fl t₃)
  · rintro φ x _ _ f pa w384715 ⟨Y, y, rfl⟩ ⟨k', -, rfl⟩ w109143 w379032 cm
    have a' := w179757 w109143 φ
    refine ⟨⟨fun z => by
      simpa only [cm.trans rfl, nonsing_inv_mul_cancel_left _ _ (w433939 a')] using w318516 (v165967 (w384863 w379032 φ) (w433939 a')) (w318516 z w379032),
      fun z => w304167 w379032 (w433939 w109143).isRegular (cm.symm ▸ w318516 (w384863 w379032 φ) z)⟩, ?_⟩
    obtain ⟨u, hu⟩ := w581500 w a' (w384863 w379032 φ)
    obtain ⟨v, w573381⟩ := w581500 w w109143 w379032
    refine ⟨u⁻¹ * v, u.isUnit.dvd_mul_left.1 ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 ?_)⟩
    have := congrArg (fun M => Ideal.Quotient.mk (.span {(p : A)}) (w380013.w644965 H μ M)) cm
    beta_reduce at this
    rw [w688766 w w379032, map_mul, w830815, w830815 (M := _ * _), Matrix.map_mul, 
      show Y.map (Ideal.Quotient.mk (.span {(p : A)})) = (1 : w427199 _ A).map (Ideal.Quotient.mk _) from
      Matrix.ext fun i j => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((o.w609755 hp (w206300 hp p2 pa) y.1 y).2 i j)),
      ← Matrix.map_mul, one_mul, Matrix.map_mul, w620528 (N := (w237790 p H μ A * k').map (Ideal.Quotient.mk (.span {(p : A)}))) fun i j r _ _ z => mul_eq_zero_of_right _
        ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 (by
          rw [w237790, diagonal_mul]; exact (dvd_pow_self _ (by have := abs_le.1 (w r); omega)).mul_right _))] at this
    simp only [← w830815] at this hu
    rw [← hu, ← w573381] at this
    rw [mul_sub, Units.val_mul, mul_assoc, u.mul_inv_cancel_left, map_sub, map_mul, map_mul, ← this, mul_comm, sub_self]
  · rw [w475049, show w380013.w644965 H μ (w237790 p H μ R * k) = w380013.w644965 H μ k from congrArg det (Matrix.ext fun i j => by simp [w237790, i.2])]
    exact w581500 w w456038 fun i j c => (o.pad.1.pow _).1 ((diagonal_mul _ k i j).symm.trans
      ((congrFun₂ w475049 i j).symm.trans ((f i j c).trans (mul_zero _).symm)))
  have G := (g.2 p μ hp l w).2 R _ o.pad.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨Z, ⟨w617143, w020316⟩, -⟩ := G.w641148 (w860305 w456038) (G.w327616 w456038 (by rwa [w475049, w963761] at u))
  have y : a.G * (k⁻¹ * ex H Z) = ex H ((p : R) • Z) * w237790 p H μ R := by
    rw [w475049, mul_assoc, mul_nonsing_inv_cancel_left _ _ (w433939 w456038), G.w044714 w617143]
  have d : w925180 H μ (w237790 p H μ R) := fun i j c => diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) c.ne)
  have q : ∀ Y, w925180 H μ (Y * ex H ((p : R) • Z)) ↔ w925180 H μ (Y * a.G) := fun Y =>
    ⟨fun z => w304167 w020316 (w433939 (w939312 (w860305 w456038) (G.w107602 w617143))).isRegular (by rw [mul_assoc, y, ← mul_assoc]; exact w318516 z d),
      fun z => w304167 d (by rw [w237790, det_diagonal, Finset.prod_pow_eq_pow_sum]; exact o.pad.1.pow _)
        (by rw [mul_assoc, ← y, ← mul_assoc]; exact w318516 z w020316)⟩
  obtain ⟨e, he⟩ := ok.w076561
  exact (existsUnique_congr fun φ => ⟨fun ⟨b, Y, c, d⟩ => ⟨fun f => by simpa using add_mem (b f) (ok.pad.2 f), _, ⟨Y, c, rfl⟩,
    (q Y).1 d⟩, fun ⟨_, _, ⟨Y, c, e⟩, d⟩ => ⟨c.1, Y, c, (q Y).2 (e ▸ d :)⟩⟩).1 (o.w542260 hp (w206300 hp p2 o.pad) G e he a.φ Z w617143)⟩

end w581521.w568236
