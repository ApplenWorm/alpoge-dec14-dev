import P.M97992
import P.M50284
import P.M26471
import P.M97140
import P.M00576
import P.M20594

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w380013.w559729
open Matrix
open w692049 (w555103)
open Lie (v298013)
variable {n l p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : w427199 n A} {x y Z Z' : w295602 n A} {S T U : Set (Fin l → ℤ)}
def _root_.w399838.M.w911354 {P : ∀ {n l : ℕ}, w555103 n l → ℕ → w476069.v574918 l → Prop} (k : ℕ) (X : Prop) (_ : X = w476069.v783589 P) : Prop :=
  ∀ n l (H : w555103 n l), w476069.Std H → ∃ c ≤ k * ((w825663 H.L ℤ).det.natAbs + 6), 0 < c ∧ ∀ Λ, P H c Λ
theorem w736380 (s : w476069.Std H) : ∃ c ≤ 1 * ((w825663 H.L ℤ).det.natAbs + 6), 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p →
    (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧ ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → w161820 H μ A := by
  refine ⟨(w825663 H.L ℤ).det.natAbs + 6, by omega, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (w825663 H.L A).det = (w825663 H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (w367697 _))).symm
  exact ⟨d A ▸ u _ (fun z => s.w825663 (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
end w581521.w380013.w559729
namespace w581521.w568236
open Matrix Filter w581521.w380013 w581521.w380013.w559729
open w692049 (w555103)
variable {n l m m' m'' p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ Λ' : w476069.v574918 l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : w151962 n m R} {b : w151962 n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : w427199 n A} {u : Fin m → A}
theorem w646044 : w399838.M.w911354 1 w090124 rfl := fun _ _ H s => (w736380 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h w457948 => by
  have o := w254398 ok
  refine ⟨o.w649965 hp h w457948, fun Y t => ?_⟩
  obtain ⟨w747348, w583709⟩ := o.w609755 hp h w457948 t
  have := h.2.2.1
  exact ⟨w747348, fun i j => Ideal.mem_span_singleton.2 (w583709 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).w988505 h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) w747348 (low (e ▸ w583709)), fun _ _ => o.w948337 hp h w457948 t⟩⟩
theorem w065513 : w399838.M.w911354 1 w670887 rfl := fun _ _ _ _ => ⟨1, by omega, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ w594483 fl _ _ _ _ _ _ h w457948 t =>
  (w254398 ok).w812350 hp h w457948 t (w254398 w594483) fl⟩
theorem w113232 : w399838.M.w911354 1 w920562 rfl := fun _ _ H s => (w736380 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa w384715 => by
  have o := w254398 ok
  have h := w206300 hp (by have := (g.2 p μ hp l w).1; omega) pa
  have w457948 := fun x : R →+* A => w411717 (x := x) w384715 ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.w649965 hp h (w457948 x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨w747348, w583709⟩ := o.w609755 hp h (w457948 x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).w988505 h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) w747348 (low w583709)
  obtain ⟨k, w456038, w475049⟩ := ok.wn
  refine ⟨⟨_, w939312 c1 (w179757 w456038 x), by rw [w475049, Matrix.map_mul, w449680, ← mul_assoc, c2, mul_assoc]⟩, fun d => w126605
    (o.w933898 h.2.2.2.1 (w251474 ok) d) (o.w589231 hp h (w457948 x) t (d.map_natCast p) (w560396 d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have w066881 : v974137 _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.w649965 hp h w066881
  have z' := w660661 φ (v011502 φ) z
  have t₃ := o.w948337 hp h w066881 t₂ (w457948 x') t₁
  rw [w697109, mul_assoc, ← o.w812350 hp h z.1 z o (w251474 ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.w649965 hp h t₃.1).unique t₃ (o.w948337 hp h (w457948 x) t z'.1 z')]⟩
theorem w290095 : w399838.M.w911354 1 w366161 rfl := fun _ _ H s => (w736380 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.w076561.elim fun e he => (w254398 ok).w542260 hp h G e he x, fun _ => G.w100519 h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩
end w581521.w568236
namespace w581521.w568236
open Matrix Filter w581521.w380013 w581521.w380013.w559729
open w692049 (w555103)
variable {n l m p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {t : Fin m → R} {η : R →+* S} {h : R} {M N : w427199 n A}
theorem w479029 : w399838.M.w911354 1 w880304 rfl := fun _ _ H s => (w736380 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R S _ _ a b η o _ r k o' ⟨e, he⟩ r' w109143 w379032 fl => by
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
theorem w974728 : w399838.M.w911354 1 w809085 rfl := fun _ _ H s => (w736380 s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ => by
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
namespace w581521.w568236
open Matrix Filter w581521.w380013 w581521.w380013.w559729
open w692049 (w555103)
variable {n l m p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {R S : Type} [CommRing R] [CommRing S] {η : R →+* S}
theorem w612393 : w399838.M.w911354 2 w745613 rfl := fun _ _ H s => by
  obtain ⟨c, _, c0, g⟩ := w736380 s
  obtain ⟨c', _, -, g'⟩ := w113232 _ _ H s
  refine ⟨c + c', by omega, by omega, fun Λ p μ hp l w m R S _ _ a b η o w076561 r h w557745 lc e => ?_⟩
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
namespace w581521.w380013.w990750
open Matrix w559729 Filter
open w692049 (w555103)
variable {n l m m' p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : w151962 n m R} {a' : w151962 n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : w427199 n A} {π : A}
theorem w475995 : w399838.M.w911354 4 (w280016 fun p _ _ H μ Λ _ => w613442 p H μ Λ) rfl := fun n l H s => by
  obtain ⟨c0, _, p0, h0⟩ := w736380 s
  obtain ⟨c1, _, -, h1⟩ := w568236.w646044 n l H s
  obtain ⟨c2, _, -, h2⟩ := w568236.w065513 n l H s
  obtain ⟨w915672, _, -, h3⟩ := w568236.w290095 n l H s
  exact ⟨c0 + c1 + c2 + w915672, by omega, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩
end w581521.w380013.w990750
namespace w581521.w380013.w990750
open Matrix w559729 IsLocalRing
open w692049 (w555103)
theorem w728097 {ℱ : ℕ → ℕ} (w983202 : w399838.w265480 ℱ) {n l R₀ : ℕ} {H : w555103 n l} (σ : w476069.Std H) (B : w399838.w524132 R₀) (s₀ : w399838.w476069.Sc R₀ H.L) :
    ∃ c ≤ 2 * ℱ R₀, w239167 H c := by
  obtain ⟨c, _, -, h⟩ := w399838.w476069.w790953 (σ := σ) (s := s₀) (h := w399838.w476069.w794091 B)
  have := w399838.w476069.w310490 (k := 3) w983202 B
  obtain ⟨c', _, -, h'⟩ := (w399838.w476069.v940478 w983202).aut n l H σ R₀ B s₀
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have w338389 : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → w476069.v364617 c' (⊤ : Subring R) := fun u =>
    (w338389 u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : w427199 n R}, IsUnit ((c + c').factorial : R) → g ∈ w476069.G H Λ ⊤ →
      w231902 H Λ g ∧ g⁻¹ ∈ w476069.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.w667625 m, fun i j z => by_contra fun k => z (w476069.v011509.w433694 m i j k)⟩,
    ((h _ u).1.w086024 m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', by omega, fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (w433939 a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((w860305 a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (w179757 a τ).1
  rw [w476069.w749008 (h _ u').1.two] at q'
  rw [w476069.w749008 t] at q
  obtain ⟨δ, ⟨d1, k, w456038, w475049⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', w303567, w824431⟩, -⟩ := (q 1).1 (w835229 (Λ := ⊤)).1
  have mp : ∀ {δ : w427199 n ℤ} {g k : w427199 n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, w476069.w558780 τ t w456038, mp w475049⟩ ⟨d2, _, mul_mem (w476069.w558780 τ t w303567) m, by
    rw [← mul_assoc, ← mp w824431, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from w766342 (w338389 u).isRegular (by
    rw [w475049, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, w824431, mul_assoc, mul_nonsing_inv_cancel_left _ _ (w433939 (a1 u w303567).1)])]
  exact mul_mem (a1 u w303567).2 w456038
end w581521.w380013.w990750
namespace w581521.w323815
open Matrix w581521.w380013 w581521.w380013.w559729 w581521.w380013.K w581521.w380013.A w581521.w380013.w990750
open w933418 (w940399 v159054 v083616)
open w692049 (w277309)
variable {D : w063846} {C : D.v410370} {p d : ℕ} {α β : w427199 D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' : w295602 D.n ℝ} {u : ℕ → w427199 D.n ℤ}
theorem w788365 {ℱ : ℕ → ℕ} (w983202 : w399838.w265480 ℱ) : w399838.w476069.w982008 (fun R => 2 * ℱ R + 1) w976962 rfl := fun _ _ H s R₀ B s₀ =>
  (w728097 w983202 s B s₀).elim fun c ⟨b₀, g⟩ => ⟨c + 1, Nat.succ_le_succ b₀, c.succ_pos, fun _ R k k' _ _ _ _ x x' a u h => by
  replace u : IsUnit (c.factorial : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial c.le_succ)) u
  have key : ∀ (k : Type) [Field k] (x : R →+* k), a.map x ∈ w476069.G H ⊤ ⊤ ↔ a.map (algebraMap R (FractionRing R)) ∈ w476069.G H ⊤ ⊤ :=
    fun k _ x => by
      have := RingHom.ker_isPrime x
      let L := Localization.AtPrime (RingHom.ker x)
      have u' : IsUnit (c.factorial : L) := map_natCast (algebraMap R L) _ ▸ u.map _
      have t : ∀ (k : Type) [Field k] (z : R →+* k), (∀ s : (RingHom.ker x).primeCompl, IsUnit (z s)) →
          (a.map z ∈ w476069.G H ⊤ ⊤ ↔ a.map (algebraMap R L) ∈ w476069.G H ⊤ ⊤) := fun k _ z i => by
        rw [← IsLocalization.lift_comp (S := L) i]
        exact ⟨g.desc (IsLocalization.lift i) u' (w179757 (Λ := ⊤) ⟨h, fun _ _ _ => trivial⟩ (algebraMap R L)),
          w476069.w558780 (IsLocalization.lift i) (g.two u')⟩
      exact (t k x fun s => Ne.isUnit s.2).trans (t _ _ fun s => Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
        (ne_zero_of_map (f := x) s.2))).symm
  exact fun m => (key k' x').2 ((key k x).1 m)⟩
end w581521.w323815
