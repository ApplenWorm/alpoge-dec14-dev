import P.M79516
import P.M90463
import P.M72776

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.T
open Matrix w581521.w380013 w581521.w380013.w559729 w990750 Filter Topology
open w692049 (w555103)

variable {n l m p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A R R' : Type} [CommRing A] [CommRing R] [CommRing R']
  {a : w151962 n m R} {b : w151962 n m R'} {I : Ideal A} {π : A} {x x' : R →+* A} {Z : w295602 n A} {g k Y : w427199 n A}
theorem w237472 (G : w161820 H μ A) (t : ad H.L A Z ^ 3 = 0) : ex H (-Z) * ex H Z = 1 := by
  rw [pow_three] at t
  simp only [ex, L.w846479, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, neg_mul, mul_neg,
    neg_neg, t, mul_zero, smul_zero, neg_zero, add_zero]
  linear_combination (norm := module) G.v224196 • (ad H.L A Z * ad H.L A Z)
theorem w321692 (G : w161820 H μ A) (t : ad H.L A Z ^ 3 = 0) (z : w734571 H Λ Z) : w231902 H Λ (ex H Z) := by
  have s : w467740 H Λ (ad H.L A Z) := z.ad
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (w237472 G t)), fun x => ?_⟩,
    ((w752984 (H := H) (S := Λ) Λ.zero_mem _).add s).add (w467740.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  rw [pow_three] at t
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.w343292, zero_mulVec, L.w611040] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.w512220, L.w758509, L.w343292]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := w766342 G.w042391.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.v224196 • (a * (b * a) - b * (a * a))
theorem w777485 (t : ad H.L A Z ^ 3 = 0) (c : A) : ad H.L A (c • Z) ^ 3 = 0 := by rw [L.w758509, smul_pow, t, smul_zero]
theorem w089824 (t : ad H.L A Z ^ 3 = 0) : ad H.L A (-Z) ^ 3 = 0 := neg_one_smul A Z ▸ w777485 t _
theorem w093170 {B : Type} [CommRing B] (τ : A →+* B) : ad H.L B (τ ∘ Z) ^ 3 = (ad H.L A Z ^ 3).map τ := by
  rw [w600122]; exact (map_pow τ.mapMatrix _ _).symm
theorem w378686 (u : w231902 H Λ k) (t : ad H.L A Z ^ 3 = 0) : ad H.L A (k *ᵥ Z) ^ 3 = 0 := u.1.1.mul_left_eq_zero.1 (by
  rw [← show SemiconjBy k _ _ from SemiconjBy.pow_right (u.1.2 Z) 3, t, mul_zero])
theorem w635649 (u : w231902 H Λ k) (Z : w295602 n A) : k * ex H Z = ex H (k *ᵥ Z) * k := by
  simp only [ex, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, u.1.2 Z,
    (SemiconjBy.pow_right (u.1.2 Z) 2).eq]
theorem w415937 (f : w925180 H μ k) (i j : Fin n) (h : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : π ∣ (ex H (-(π • Z)) * k) i j := by
  rw [← smul_neg]
  simp only [ex, add_mul, one_mul, L.w758509, smul_pow, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply, f i j h, smul_eq_mul]
  exact dvd_add (dvd_add (dvd_zero _) (dvd_mul_right _ _)) (((dvd_pow_self π two_ne_zero).mul_right _).mul_left _)
theorem w603278 (f : w925180 H μ (g * k)) (f' : w925180 H μ (Y * k)) (u : IsUnit Y.det) (v : IsUnit k.det) : w925180 H μ (g * Y⁻¹) := by
  have := w318516 f (v165967 f' (det_mul Y k ▸ u.mul v))
  rwa [Matrix.mul_inv_rev, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ v] at this
theorem o097893 (K : w613442 p H μ Λ) (o : a.v364617 p H μ Λ) (d : w544874 p I π) (x : R →+* A) (u : w231902 H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) :
    ∃ x' Y, v974137 (Ideal.span {π}) x x' ∧ w568236 H a I x x' Y ∧ w231902 H Λ Y ∧ w925180 H μ (g * Y⁻¹) := by
  obtain ⟨Z, ⟨z, f⟩, -⟩ := (K.w656176 _ _ a o A I π x d).2 g u h
  obtain ⟨x', ⟨c, Y, y, f'⟩, -⟩ := (K.w656176 _ _ a o A I π x d).1 Z z
  have v := ((K.ty _ _ a o A I π x x' d c).2 Y y).1
  exact ⟨x', Y, c, y, v, w603278 f f' (w433939 v) (w433939 ((K.w113447 A I d.2.2.1 d.2.2.2.1).w107602 (Λ := Λ) fun i e =>
    z i (right_ne_zero_of_mul e)))⟩
theorem w901015 (hp : p.Prime) (h3 : 3 < p) (h : w590302 p A) (B : ℕ) : w544874 p (Ideal.span {(p : A)}) (p ^ (B + 1)) :=
  have m := Ideal.mem_span_singleton_self (p : A)
  w667433 hp h.1 (h.1.pow _) h.2 m (Ideal.pow_mem_of_mem _ m _ B.succ_pos) fun j v e =>
    have : 2 * v ≤ j := (Nat.mul_le_mul_right v (by omega)).trans e
    ⟨p ^ (B * j) * p ^ (j - v), Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow m _)), by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]; ring⟩

theorem w688743 (o : a.v364617 p H μ Λ) (c : (p : A) ∈ I) {k : ℕ} (h : v974137 I x x') (d : ∀ i, x' (a.t i) - x (a.t i) ∈ I ^ k) (f : R) :
    x' f - (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i))) ∈ I ^ (k + 1) := by
  let q := Ideal.Quotient.mk (I ^ (k + 1))
  let y : R →+* A ⧸ I ^ (k + 1) :=
    { toFun f := q (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i)))
      map_one' := by simp
      map_zero' := by simp
      map_add' f g := by simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
      map_mul' f g := (Ideal.Quotient.eq.2 (by
        convert w442963.w657277 (I.sum_mem fun i (_ : i ∈ Finset.univ) => I.mul_mem_left (x (a.d i f)) (h (a.t i)))
          (Ideal.sum_mem _ fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_left _ (x (a.d i g)) (d i)) using 1
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring)).symm }
  have e : ∀ z ∈ I, q z ∈ I.map q := fun _ => Ideal.mem_map_of_mem q
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun ((o.w368920 _ (I.map q) (w971575 (J := ⊥) (k := k + 1)
    inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 Ideal.mk_ker.ge))
    (map_natCast q p ▸ e _ c) (q.comp x) (fun i => q (x' (a.t i))) fun i => e _ (h _)).unique (y₁ := q.comp x') (y₂ := y)
      ⟨fun f => e _ (h f), fun _ => rfl⟩ ⟨fun f => e (x f + _ - x f) (by
        rw [add_sub_cancel_left]; exact I.sum_mem fun i _ => I.mul_mem_left _ (h _)), fun j => congrArg q (by simp [o.dt])⟩) f)
theorem lift (hp : p.Prime ∧ 3 < p) (o : a.v364617 p H μ Λ) (o' : b.v364617 p H μ Λ) {η : R' →+* R} (U : w650785 p η) (h : IsAdicComplete I A)
    (c : (p : A) ∈ I) (x : R →+* A) (y : R' →+* A) (e : v974137 I (x.comp η) y) : ∃ x', v974137 I x x' ∧ x'.comp η = y := by
  have mp := Ideal.mem_span_singleton_self (p : R)
  have : ∀ k, ∃ w : Fin m → R, ∀ j, (p : R) ∣ ∑ i, a.d i (η (b.t j)) * w i - (1 : w427199 m R) j k := fun k => by
    obtain ⟨y, ⟨w223984, y2⟩, -⟩ := o'.w368920 _ _ o.pad.1.2 mp η (fun j => η (b.t j) + p * (1 : w427199 m R) j k) fun j => by
      rw [add_sub_cancel_left]; exact Ideal.mul_mem_right _ _ mp
    obtain ⟨u, u1, rfl⟩ := U _ _ _ (.id R) y (w612098 hp.1 hp.2 o.pad.1) w223984
    have q := fun i => Ideal.mem_span_singleton.1 (u1 (a.t i))
    have := w590779 o mp u1 (Ideal.span_singleton_pow _ 2).le q
    choose w hw using q
    refine ⟨w, fun j => dvd_sub_comm.1 ?_⟩
    obtain ⟨s, hs⟩ := this (η (b.t j))
    refine ⟨s, o.pad.1.1.left ?_⟩
    rw [show u (η (b.t j)) = _ from y2 j] at hs
    simp only [RingHom.id_apply] at hs hw
    simp only [hw, mul_left_comm _ (p : R), ← Finset.mul_sum] at hs ⊢
    linear_combination hs
  choose w hw using this
  have st : ∀ k (z : {z // v974137 I x z ∧ ∀ j, y (b.t j) - z (η (b.t j)) ∈ I ^ (k + 1)}),
      ∃ z' : {z // v974137 I x z ∧ ∀ j, y (b.t j) - z (η (b.t j)) ∈ I ^ (k + 1 + 1)}, ∀ i, z'.1 (a.t i) - z.1 (a.t i) ∈ I ^ (k + 1) := by
    rintro k ⟨z, w617143, w020316⟩
    have q : ∀ i, z (a.t i) + ∑ r, z (w r i) * (y (b.t r) - z (η (b.t r))) - z (a.t i) ∈ I ^ (k + 1) := fun i => by
      rw [add_sub_cancel_left]; exact Ideal.sum_mem _ fun r _ => Ideal.mul_mem_left _ _ (w020316 r)
    obtain ⟨u, ⟨u1, w780697⟩, -⟩ := o.w368920 _ I h c z _ fun i => Ideal.pow_le_self k.succ_ne_zero (q i)
    refine ⟨⟨u, w141780 w617143 u1, fun j => ?_⟩, fun i => (w780697 i).symm ▸ q i⟩
    have := neg_mem (add_mem (w688743 o c u1 (fun i => (w780697 i).symm ▸ q i) (η (b.t j))) (Ideal.sum_mem _ fun r (_ : r ∈ Finset.univ) =>
      w442963.w657277 (I.mem_of_dvd (map_natCast z p ▸ map_dvd z (hw r j)) c) (w020316 r)))
    convert this using 1
    generalize hδ : (fun r => y (b.t r) - z (η (b.t r))) = δ
    simp only [w780697, add_sub_cancel_left, congrFun hδ, map_sub, map_sum, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum, mul_assoc, Matrix.one_apply, apply_ite z, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [Finset.sum_comm, ← congrFun hδ j]; ring
  choose s hs using st
  let z : ∀ k, {z // v974137 I x z ∧ ∀ j, y (b.t j) - z (η (b.t j)) ∈ I ^ (k + 1)} :=
    Nat.rec ⟨x, w233179 x, fun j => (pow_one I).ge (e _)⟩ s
  choose τ hτ using fun i => w442963.v950826 h (fun k => (z k).1 (a.t i)) fun k =>
    neg_sub _ ((z k).1 _) ▸ neg_mem (Ideal.pow_le_pow_right k.le_succ (hs k (z k) i))
  obtain ⟨u, ⟨u1, w780697⟩, -⟩ := o.w368920 _ I h c x τ fun i =>
    sub_sub_sub_cancel_left (x (a.t i)) (τ i) _ ▸ sub_mem ((z 1).2.1 _) ((pow_one I).le (hτ i 1))
  refine ⟨u, u1, (o'.w368920 _ I h c (x.comp η) _ fun j => e _).unique ⟨fun f => u1 _, fun j => (sub_eq_zero.1 (v750018 h fun k => ?_)).symm⟩
    ⟨e, fun _ => rfl⟩⟩
  have q : ∀ i, (z k).1 (a.t i) - u (a.t i) ∈ I ^ k := fun i => (w780697 i).symm ▸ hτ i k
  have := add_mem (Ideal.pow_le_pow_right k.le_succ (add_mem ((z k).2.2 j) (w688743 o c (w141780 (w988352 u1) (z k).2.1) q (η (b.t j)))))
    (Ideal.sum_mem _ fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_left _ (u (a.d i (η (b.t j)))) (q i))
  convert this using 1
  rw [RingHom.comp_apply]; ring

theorem w323419 {φ : R →+* R} (f : Lift p φ) (s : Function.Surjective φ) (h : w590302 p A) (c : v974137 (Ideal.span {(p : A)}) x x') : x' = x := by
  have : ∀ k r, (p : A) ^ (k + 1) ∣ x' r - x r := fun k => by
    induction k with
    | zero => exact fun r => (pow_one (p : A)).dvd.trans (Ideal.mem_span_singleton.1 (c r))
    | succ k ih =>
      intro r
      obtain ⟨r, rfl⟩ := s r
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (f r)
      obtain ⟨z, hz⟩ := ih r
      obtain ⟨w, hw⟩ := Polynomial.binomExpansion (.X ^ p) (x r) (p ^ (k + 1) * z)
      obtain ⟨v, w573381⟩ := ih y
      refine ⟨v + x r ^ (p - 1) * z + w * p ^ k * z ^ 2, ?_⟩
      simp only [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hw
      simp only [eq_add_of_sub_eq hy, map_add, map_mul, map_pow, map_natCast, eq_add_of_sub_eq' hz, hw]
      linear_combination p * w573381
  exact RingHom.ext fun r => sub_eq_zero.1 (v750018 h.2 fun k => by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact (pow_dvd_pow _ k.le_succ).trans (this k r))
theorem w769008 {σ : Type} (h : w590302 p A) : w590302 p (MvPowerSeries σ A) := by
  rw [w590302, ← map_natCast (MvPowerSeries.C : A →+* MvPowerSeries σ A) p]; exact ⟨w442963.w434653 h.1, w442963.w998815 h.2⟩
theorem w355225 {σ : Type} (ev : MvPowerSeries σ A →ₐ[A] A) [Nontrivial A] (G) : ¬ IsUnit (ev G - G.constantCoeff) := fun u => by
  obtain ⟨c, e⟩ := u.exists_left_inv
  have := (MvPowerSeries.isUnit_iff_constantCoeff.2 (show IsUnit (MvPowerSeries.constantCoeff
    (1 - .C c * (G - .C G.constantCoeff))) by simp)).map ev
  simp only [map_sub, map_one, map_mul, show ∀ a, ev (.C a) = a from ev.commutes, e, sub_self] at this
  exact not_isUnit_zero this
theorem w448947 (h : w590302 p A) (c : A) : ∃ ev : PowerSeries A →ₐ[A] A, ev .X = p * c :=
  let ⟨f, u, v⟩ := w442963.w380268 (σ := Unit) h.2 (.id A) (fun _ => p * c) fun _ => Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
  ⟨⟨f, u⟩, v ()⟩
theorem w979629 [IsDomain A] (h : w590302 p A) {G : PowerSeries A} (z : ∀ ev : PowerSeries A →ₐ[A] A, ev G = 0) : G = 0 := by
  have : ∀ k, PowerSeries.X ^ k ∣ G := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨U, rfl⟩ := ih
      refine pow_succ (PowerSeries.X : PowerSeries A) k ▸ mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 (by_contra fun c => ?_))
      obtain ⟨ev, e⟩ := w448947 h U.constantCoeff
      have := z ev
      rw [map_mul, map_pow, e, U.eq_X_mul_shift_add_const, map_add ev, map_mul ev, e, show ev (.C _) = _ from ev.commutes _,
        ← U.eq_X_mul_shift_add_const] at this
      exact (w424399 h.2 (z := p * ev _ + 1) (Ideal.mem_span_singleton.2 ⟨_, add_sub_cancel_right _ _⟩)).ne_zero (mul_left_cancel₀ c (by
        linear_combination (exp := 1) (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero h.1.ne_zero c))))
  exact PowerSeries.ext fun k => PowerSeries.X_pow_dvd_iff.1 (this (k + 1)) k k.lt_succ_self
variable (x) in
def w084172 (d : R →+ A) : Prop := ∀ f g, d (f * g) = x f * d g + x g * d f
def w084172.v779951 {d : R →+ A} (h : w084172 x d) : R →+* DualNumber A where
  toFun f := ⟨x f, d f⟩
  map_one' := TrivSqZeroExt.ext (map_one x) (by simpa using h 1 1)
  map_zero' := TrivSqZeroExt.ext (map_zero x) (map_zero d)
  map_add' f g := TrivSqZeroExt.ext (map_add x f g) (map_add d f g)
  map_mul' f g := TrivSqZeroExt.ext (map_mul x f g) ((h f g).trans (congrArg (x f * d g + ·) (mul_comm _ _)))
theorem w029721 (h : w590302 p A) : w590302 p (DualNumber A) := by
  have e : ∀ (k : ℕ) (z : DualNumber A), ((p : DualNumber A) ^ k * z).fst = p ^ k * z.fst ∧ ((p : DualNumber A) ^ k * z).snd = p ^ k * z.snd :=
    fun k z => by rw [← Nat.cast_pow, ← nsmul_eq_mul]; simp
  have m : ∀ k (z : DualNumber A), z ∈ Ideal.span {(p : DualNumber A)} ^ k ↔
      z.fst ∈ Ideal.span {(p : A)} ^ k ∧ z.snd ∈ Ideal.span {(p : A)} ^ k := fun k z => by
    simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨fun ⟨w, q⟩ => q ▸ ⟨⟨_, (e k w).1⟩, _, (e k w).2⟩, fun ⟨⟨u, q⟩, v, r⟩ => ⟨⟨u, v⟩,
      TrivSqZeroExt.ext (q.trans (e k ⟨u, v⟩).1.symm) (r.trans (e k ⟨u, v⟩).2.symm)⟩⟩
  refine ⟨isRegular_iff_eq_zero_of_mul.2 ⟨fun z q => ?_, fun z q => ?_⟩, { haus' := fun z q => ?_, prec' := fun f q => ?_ }⟩
  on_goal 2 => rw [mul_comm] at q
  iterate 2
    have := e 1 z
    rw [pow_one, pow_one, q] at this
    exact TrivSqZeroExt.ext (h.1.left.mul_left_eq_zero_iff.1 this.1.symm) (h.1.left.mul_left_eq_zero_iff.1 this.2.symm)
  · simp only [SModEq.zero, smul_eq_mul, Ideal.mul_top, m] at q
    exact TrivSqZeroExt.ext (v750018 h.2 fun k => (q k).1) (v750018 h.2 fun k => (q k).2)
  · simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, m] at q ⊢
    obtain ⟨u, hu⟩ := w442963.prec' h.2 (fun k => (f k).fst) fun l => (q l).1
    obtain ⟨v, w573381⟩ := w442963.prec' h.2 (fun k => (f k).snd) fun l => (q l).2
    exact ⟨⟨u, v⟩, fun k => ⟨hu k, w573381 k⟩⟩
theorem w420516 (h : w590302 p A) {ι : Type} {f : ι → R} (u : (R ⧸ Ideal.span {(p : R)})ˣ)
    (c : u.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)))
    (w368920 : (Subring.closure (insert u⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale)
    {d : R →+ A} (L : w084172 x d) (z : ∀ j, d (f j) = 0) (r : R) : d r = 0 := v750018 h.2 fun k => by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  induction k generalizing d r with
  | zero => simp
  | succ k ih =>
    let q := Ideal.Quotient.mk (Ideal.span {(p : A)})
    have p0 : (p : DualNumber (A ⧸ Ideal.span {(p : A)})) = 0 := (map_natCast ((algebraMap _ _).comp q) p).symm.trans
      ((congrArg (algebraMap _ _) (Ideal.Quotient.mk_singleton_self _)).trans (map_zero _))
    have v : ∀ y : R →+* DualNumber (A ⧸ Ideal.span {(p : A)}), ∀ s ∈ Ideal.span {(p : R)}, y s = 0 := fun y s m => by
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.1 m
      rw [map_mul, map_natCast, p0, zero_mul]
    have L1 : w084172 (q.comp x) (q.toAddMonoidHom.comp d) := fun f g => (congrArg q (L f g)).trans (by simp)
    have w763331 : w084172 (q.comp x) 0 := fun f g => by simp
    let w223984 := Ideal.Quotient.lift _ _ (v L1.v779951)
    let w253539 := Ideal.Quotient.lift _ _ (v w763331.v779951)
    have s0 : Set.range (fun j => Ideal.Quotient.mk (Ideal.span {(p : R)}) (f j)) ⊆ w223984.eqLocus w253539 := by
      rintro _ ⟨j, rfl⟩
      exact congrArg (Prod.mk (q (x (f j)))) ((congrArg q (z j)).trans (map_zero q))
    have s1 := Subring.closure_le.2 (Set.insert_subset (congrArg (fun v : (DualNumber _)ˣ => v⁻¹.1) (Units.ext
      (Subring.closure_le.2 s0 c) : Units.map w223984.toMonoidHom u = Units.map w253539.toMonoidHom u)) s0)
    generalize Subring.closure (insert u⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j))) = S at w368920 s1
    have : Algebra.Etale S (R ⧸ Ideal.span {(p : R)}) := w368920
    let _ := (w253539.comp S.subtype).toAlgebra
    have := Algebra.FormallyUnramified.ext' (R := S) (TrivSqZeroExt.fstHom ℤ _ _).toRingHom ⟨2, by
      rw [sq, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      exact fun a (ha : a.fst = 0) b (hb : b.fst = 0) => TrivSqZeroExt.ext (by simp [ha]) (by simp [ha, hb])⟩
      ⟨w223984, fun s => s1 s.2⟩ ⟨w253539, fun _ => rfl⟩ fun s => by obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s; rfl
    choose d' hd using fun s => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
      (show q (d s) = 0 from congrArg TrivSqZeroExt.snd (DFunLike.congr_fun this (Ideal.Quotient.mk _ s))))
    rw [hd, pow_succ']
    exact mul_dvd_mul_left _ (ih (d := .mk' d' fun a b => h.1.left (by simp only [mul_add, ← hd, map_add]))
      (fun a b => h.1.left (by simp only [AddMonoidHom.mk'_apply, mul_add, mul_left_comm (p : A), ← hd, L a b]))
      (fun j => h.1.left (by simp only [AddMonoidHom.mk'_apply, ← hd, z, mul_zero])) r)

theorem rel {κ ι : Type} [Algebra ℂ A] (S : Subalgebra ℂ (A × (κ → ℂ))) {ρ : ι → A} {r : κ → ι → ℂ} (h : ∀ j, (ρ j, (r · j)) ∈ S)
    {s : A} {u : κ → ℂ} (k : (s, u) ∈ S) (P : Polynomial (MvPolynomial ι ℂ)) :
    (P.eval₂ (MvPolynomial.aeval ρ).toRingHom s, fun z => P.eval₂ (MvPolynomial.eval (r z)) (u z)) ∈ S := by
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    induction a using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C]; exact S.algebraMap_mem a
    | add f g hf hg => simp only [map_add]; exact add_mem hf hg
    | mul_X f j hf => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; exact mul_mem hf (h j)
  | add f g hf hg => simp only [Polynomial.eval₂_add]; exact add_mem hf hg
  | monomial i a ih => simp only [pow_succ, ← mul_assoc, Polynomial.eval₂_mul_X]; exact mul_mem ih k
def w611102 : Subalgebra ℂ (PowerSeries ℂ × (ℂ → ℂ)) where
  carrier := {z | w169058 z.2 z.1}
  add_mem' h k := ⟨h.1.add k.1, fun i => by
    rw [Prod.fst_add, map_add, h.2, k.2, ← add_div, Prod.snd_add, iteratedDeriv_add h.1.contDiffAt k.1.contDiffAt]⟩
  mul_mem' h k := ⟨h.1.mul k.1, fun i => by
    rw [Prod.fst_mul, PowerSeries.coeff_mul, Prod.snd_mul, iteratedDeriv_mul h.1.contDiffAt k.1.contDiffAt,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun j m => ?_
    rw [h.2, k.2, Nat.cast_choose ℂ (Nat.lt_succ_iff.1 (Finset.mem_range.1 m))]
    have : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
    field_simp⟩
  algebraMap_mem' c := ⟨analyticAt_const, fun i => by
    change PowerSeries.coeff i (.C c) = iteratedDeriv i (fun _ => c) 0 / _
    rw [PowerSeries.coeff_C, iteratedDeriv_const]
    split_ifs with e <;> simp [e]⟩
theorem w286196 {φ ψ S} (h : w169058 φ S) (e : φ =ᶠ[𝓝 0] ψ) : w169058 ψ S := ⟨h.1.congr e, fun i => by rw [h.2, e.iteratedDeriv_eq]⟩
theorem w049501 {φ S} (h : w169058 φ S) : S.constantCoeff = φ 0 := by simpa using h.2 0
theorem w634571 {ι : Type} {ρ : ι → PowerSeries ℂ} {r : ℂ → ι → ℂ} (h : ∀ j, w169058 (r · j) (ρ j)) {φ : ℂ → ℂ} (w464246 : AnalyticAt ℂ φ 0)
    {P : Polynomial (MvPolynomial ι ℂ)} (e : ∀ᶠ z in 𝓝 0, P.eval₂ (MvPolynomial.eval (r z)) (φ z) = 0)
    (d : P.derivative.eval₂ (MvPolynomial.eval (r 0)) (φ 0) ≠ 0) {S : PowerSeries ℂ}
    (z : P.eval₂ (MvPolynomial.aeval ρ).toRingHom S = 0) (c : S.constantCoeff = φ 0) : w169058 φ S := by
  have t : w169058 φ (.mk _) := ⟨w464246, fun i => PowerSeries.coeff_mk i _⟩
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := P.map (MvPolynomial.aeval ρ).toRingHom) ?_
    ((Polynomial.eval_map _ _).trans z) ?_ ?_ ▸ t
  · exact (Polynomial.eval_map _ _).trans (PowerSeries.ext fun i => ((w286196 (rel w611102 h t P) e).2 i).trans ((w611102.zero_mem).2 i).symm)
  · rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, w049501 t, c, sub_self]; exact not_isUnit_zero
  · rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.derivative_map, Polynomial.eval_map]
    exact ((w049501 (rel w611102 h t P.derivative)).trans_ne d).isUnit
def w175482 (V : ValuationSubring ℂ) : Subalgebra ℂ (PowerSeries ℂ × ((PowerSeries V →ₐ[V] V) → ℂ)) where
  carrier := {z | ∃ (c : V) (G : PowerSeries V), c ≠ 0 ∧ .C c.1 * z.1 = G.map V.subtype ∧ ∀ ev, c * z.2 ev = ev G}
  add_mem' := fun ⟨c, G, c0, u, v⟩ ⟨d, F, d0, s, t⟩ => ⟨c * d, .C d * G + .C c * F, mul_ne_zero c0 d0, by
    simp only [map_add, map_mul, PowerSeries.map_C, ← u, ← s, MulMemClass.coe_mul, Prod.fst_add, ValuationSubring.subtype_apply]
    ring, fun ev => by
    simp only [map_add, map_mul, show ∀ a, ev (.C a) = a from ev.commutes, MulMemClass.coe_mul, AddMemClass.coe_add, ← v, ← t,
      Prod.snd_add, Pi.add_apply]
    ring⟩
  mul_mem' := fun ⟨c, G, c0, u, v⟩ ⟨d, F, d0, s, t⟩ => ⟨c * d, G * F, mul_ne_zero c0 d0, by
    simp only [map_mul, ← u, ← s, MulMemClass.coe_mul, Prod.fst_mul]; ring, fun ev => by
    simp only [map_mul, MulMemClass.coe_mul, ← v, ← t, Prod.snd_mul, Pi.mul_apply]; ring⟩
  algebraMap_mem' a := by
    obtain ⟨⟨b, c⟩, e⟩ := IsLocalization.surj (nonZeroDivisors V) a
    exact ⟨c, .C b, nonZeroDivisors.coe_ne_zero c, (map_mul _ _ a).symm.trans ((congrArg _ ((mul_comm _ _).trans e)).trans
      (PowerSeries.map_C _ b).symm), fun ev => ((mul_comm _ _).trans e).trans (congrArg _ (ev.commutes b).symm)⟩
theorem w757262 {V : ValuationSubring ℂ} (G : PowerSeries V) : (G.map V.subtype, fun ev => (ev G).1) ∈ w175482 V :=
  ⟨1, G, one_ne_zero, by simp, fun _ => one_mul _⟩
theorem w170662 {V : ValuationSubring ℂ} (h : w590302 p V) {S u} (m : (S, u) ∈ w175482 V) (z : ∀ ev, u ev = 0) : S = 0 := by
  obtain ⟨c, G, c0, s, t⟩ := m
  rw [w979629 h fun ev => Subtype.ext ((t ev).symm.trans (mul_eq_zero_of_right _ (z ev))), map_zero] at s
  exact (mul_eq_zero.1 s).resolve_left fun e => c0 (Subtype.ext (PowerSeries.C_injective (e.trans (map_zero _).symm)))

end w581521.w438664.T
