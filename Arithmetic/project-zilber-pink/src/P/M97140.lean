import P.M83764
import P.M83045

set_option autoImplicit false
noncomputable section
namespace w581521.w568236
open Matrix Filter w581521.w380013 w581521.w380013.w559729
open w692049 (w555103)
variable {n l m p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {R S : Type} [CommRing R] [CommRing S] {η : R →+* S}

theorem v762676 : w283504 := fun p _ _ _ _ _ _ _ _ _ V _ hp pa P w119351 w379032 _ w368920 n d u =>
  have := pa.2
  w103319 hp pa.1 P (fun c => w119351.ne (by simpa using (V.valuation_eq_one_iff _).1 c)) w379032 w368920 n d u
theorem w093769 (G : w161820 H μ S) (i : Function.Injective η) {g : w427199 n R} (a : w231902 H Λ (g.map η)) : w231902 H Λ g := by
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (.of_mul_eq_one g.det (i ?_)), fun x => Matrix.map_injective i ?_⟩,
    fun r c e => a.2 r c ((map_ne_zero_iff _ i).2 e)⟩
  · have := congrArg (fun M => (M * g.map η).det) (w771572 a)
    simp only [nonsing_inv_mul_cancel_right _ _ (w433939 a), det_mul, det_transpose] at this
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply]
    exact G.k.mul_left_cancel (by linear_combination this)
  · simpa only [Matrix.map_mul, ← w600122, ← w045393] using a.1.2 (η ∘ x)
theorem w585327 (G : w161820 H μ S) (r : IsRegular (p : S)) (sat : ∀ z, (p : S) ∣ η z → (p : R) ∣ z) (i : Function.Injective η)
    {M : w427199 n R} (a : w102026 p H μ Λ (M.map η)) : w102026 p H μ Λ M := by
  obtain ⟨k, w456038, w475049⟩ := a
  choose g hg using fun i j => w054314 r sat _ (M i j) ⟨k i j, (congrFun₂ w475049 i j).trans (diagonal_mul _ k i j)⟩
  have e : M = w237790 p H μ R * of g := Matrix.ext fun i j => by rw [w237790, diagonal_mul]; exact hg i j
  rw [e, Matrix.map_mul, w449680] at w475049
  exact ⟨_, w093769 G i (w771491 r w475049 ▸ w456038), e⟩
theorem w423441 : w745613 := fun _ _ H s => by
  obtain ⟨c, c0, g⟩ := v392561 s
  obtain ⟨c', -, g'⟩ := v795964 _ _ H s
  refine ⟨c + c', by omega, fun Λ p μ hp l w m R S _ _ a b η o w076561 r h w557745 lc e => ?_⟩
  have o' := w254398 w557745
  have := o.pad.2
  have := o'.pad.2
  have := Fact.mk hp
  obtain ⟨w042049, G⟩ := g p μ hp (by omega) w
  replace G := G S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have p2 : p ≠ 2 := by omega
  have T := w054633 hp p2 o.pad.1
  have T' := w054633 hp p2 o'.pad.1
  obtain ⟨P, -, -, -, -, w962180⟩ := w691110 p m R a.t hp r
  obtain ⟨r', inj, -⟩ := w962180 S η h lc
  have pS := Ideal.mem_span_singleton_self (p : S)
  have hd : ∀ i f, b.d i (η f) = η (a.d i f) := fun i f => (o.v113546 pS (b.d i) f).trans (by simp [(e _).1, o'.dt])
  have hB : ∀ i, ad H.L S (b.A i) = (ad H.L R (a.A i)).map η := fun i => (congrArg _ (funext (e i).2).symm).trans (w600122 η _)
  have hj : ∀ u, o'.v990159.w324956 u = (o.v990159.w324956 u).map η := fun u => by
    induction u with
    | nil => exact (Matrix.map_one _ (map_zero η) (map_one η)).symm
    | cons i u ih =>
      rw [w915899.w324956, w915899.w324956, ih, Matrix.map_add _ (map_add η), Matrix.map_mul]
      exact congrArg₂ _ (Matrix.ext fun _ _ => hd _ _) (congrArg _ (hB i))
  obtain ⟨k, w456038, w475049⟩ := w557745.wn
  have w293067 : ∀ E, 0 < E → ∀ j, o.v990159.w732326 p j (8 * E + j / E) := fun E w465394 j I y u v =>
    (w570589 T' o'.v990159 o'.w368920 o'.dt (fun f => Ideal.mem_span_singleton.1 (w557745.pad.2 f)) (fun i => o'.v113546 pS (b.d i))
      (fun i => (w557745.flat i).trans (congrArg (· * b.G) (w954568 _))) (G' := k⁻¹ * w237790 p H (-μ) S) (by
        have := G.v480196.w020439 (p := p)
        rw [neg_neg] at this
        rw [w475049, mul_assoc, ← mul_assoc _ _ k, this, smul_mul_assoc, one_mul, mul_smul_comm, nonsing_inv_mul _ (w433939 w456038),
          ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]) E w465394 j I y u v).elim fun Q q => v467982 hp o'.pad.1 lc.2.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => (I i).factorial_ne_zero) (by rw [← q, hj, map_nsmul]; rfl)
  refine ⟨fun E w465394 => ⟨8 * E, fun I => ?_⟩, fun a1 a2 φ w384715 => ?_⟩
  · choose Q q using w293067 E w465394 _ I rfl
    exact ⟨of Q, o.w197430 _ ▸ Matrix.ext q⟩
  obtain ⟨φ', w952638, cm⟩ := v220345 hp r' o.w368920 r'.w368920 w384715
  have w738687 : ∀ f, φ' (η f) = η (φ f) := DFunLike.congr_fun cm
  obtain ⟨⟨G', w551588, -⟩, f2⟩ := g' Λ p μ hp (by omega) w m S b w557745 S φ' (.id S) o'.pad w952638
  obtain ⟨wn, fl, -⟩ := f2 G' w551588
  replace fl : ∀ i, G'.map (b.d i) + G' * ad H.L S (b.A i) =
      ad H.L S (∑ j, b.d i (η (φ (a.t j))) • fun c => η.comp φ (a.A j c)) * G' := fun i => by
    have := fl (b.d i)
    simp only [w373940, RingHom.id_apply, o'.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    simpa only [RingHom.comp_apply, RingHom.id_apply, ← w738687, (e _).1, (e _).2] using this
  have : IsAddTorsionFree R := ⟨fun k z x y t => (T.w589363 k z).1 (by simpa only [nsmul_eq_mul] using t)⟩
  have w138154 : ∀ y, w851393 η y → w634662 p η y := fun y ⟨_, q0, q⟩ =>
    w679671 P o'.pad.1 lc.2.2.1 inj w962166.1 (lc.v164908 P) lc.2.1 lc.2.2.2 q0 q
  have pd := w206300 hp p2 o'.pad
  obtain ⟨-, _, f, w621253, w785716⟩ := id r
  obtain ⟨_, _, -, al⟩ := w717594 w621253 w785716
  have w836701 : ∀ i j, w634662 p η (G' i j) := by
    obtain ⟨Y, y, rfl⟩ := w551588
    obtain ⟨v, w747348, w583709, -⟩ := o.w415429 hp pd (x := η.comp φ) (x' := b.φ.comp η) (w411717 w557745.pad.2 w384715)
    simp only [RingHom.comp_apply, (e _).1] at w747348
    rw [((o'.v233583 hp pd y.1 (u := -v) fun i => show φ' (b.t i) = b.φ (b.t i) + p * -v i by
      rw [w747348, ← (e i).1, w738687]; ring).2 _).1 y, ← (v163401 o.v990159 o'.v990159 o.dt hd hB _ _ _).2,
      show ((RingHom.id S).comp b.φ).comp η = _ from w583709.symm]
    exact w846755 hp p2 P (v662648 hp pd) rfl (fun _ _ => w189615.1) o.v990159 φ (fun i => w634662.v964276 P o'.pad.1 lc.2.2.1 (w747348 i ▸ w138154 _ (a1 i)))
      fun i j => w138154 _ (a2 i j)
  choose G₀ hG using w585816 hp o'.pad.1 lc.2.2.1 P v974137.T.w038255 al (lc.v164908 P) lc.2.1 lc.2.2.2 w836701 (w644965 T T' o.v990159 o'.v990159 o.w368920 r'.w368920 o.dt
    hd hB (fun f => Ideal.mem_span_singleton.1 (w384715 f)) (fun i => o.v113546 (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => (fl i).trans (congrArg (· * G') (w954568 _))) w293067)
  obtain rfl : (of G₀).map η = G' := Matrix.ext hG
  refine ⟨of G₀, φ', ⟨⟨o.pad, w384715⟩, o.w368920, o.dt, o.sub, o.w642268, w076561, fun i => Matrix.map_injective inj ?_,
    w585327 G o'.pad.1 lc.2.2.1 inj wn⟩, w952638, cm, w551588⟩
  beta_reduce
  rw [Matrix.map_add _ (map_add η), Matrix.map_mul, Matrix.map_mul, ← hB, ← w600122]
  refine Eq.trans (congrArg (· + _) (Matrix.ext fun _ _ => (hd _ _).symm)) ((fl i).trans ?_)
  congr 2; ext; simp [hd]

end w581521.w568236
