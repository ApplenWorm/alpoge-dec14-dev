import P.M01080

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix MvPowerSeries
open w692049 (w555103)
variable {n l p m : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A R : Type} [CommRing A] [CommRing R] {a : w151962 n m R}

variable (m A) in
abbrev w165267 : Ideal (w413510 m A) := Ideal.span (Set.range X)
theorem w703842 (r : ℕ) (f : w413510 m A) : f ∈ w165267 m A ^ r ↔ ∀ d : Fin m →₀ ℕ, ∑ i, d i < r → coeff d f = 0 := by
  classical
  have w040329 : ∀ i (g : w413510 m A) d, coeff d (X i * g) = if Finsupp.single i 1 ≤ d then coeff (d - Finsupp.single i 1) g else 0 :=
    fun i g d => by rw [X_def, coeff_monomial_mul, one_mul]
  have dg : ∀ i (d : Fin m →₀ ℕ), ∑ j, (d + Finsupp.single i 1 : Fin m →₀ ℕ) j = ∑ j, d j + 1 := fun i d => by
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [pow_succ']
    refine ⟨fun h => Submodule.mul_induction_on (C := fun f => ∀ d : Fin m →₀ ℕ, ∑ i, d i < r + 1 → coeff d f = 0) h
      (fun u hu v w573381 d e => ?_) fun u v a b d e => by rw [map_add, a d e, b d e, add_zero],
      fun h => ?_⟩
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hu
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_comm (c i), mul_assoc, w040329]
      split_ifs with q
      · refine (ih _).1 (Ideal.mul_mem_left _ _ w573381) _ ?_
        have := dg i (d - Finsupp.single i 1)
        rw [tsub_add_cancel_of_le q] at this
        omega
      · rfl
    obtain ⟨g, hg⟩ : ∃ g : Fin m → w413510 m A, ∀ i d, coeff d (g i) = if ∀ j < i, d j = 0 then coeff (d + Finsupp.single i 1) f else 0 :=
      ⟨fun i d => _, fun _ _ => rfl⟩
    have e : f = ∑ i, X i * g i := MvPowerSeries.ext fun d => by
      have t : ∀ i, coeff d (X i * g i) = if d i ≠ 0 ∧ ∀ j < i, d j = 0 then coeff d f else 0 := fun i => by
        rw [w040329, hg, ite_and]
        refine ite_congr (by rw [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]) (fun q => ite_congr (propext (forall₂_congr
          fun j c => by simp [c.ne])) (fun _ => ?_) fun _ => rfl) fun _ => rfl
        rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 q))]
      simp only [map_sum, t]
      by_cases z : ∃ i, d i ≠ 0
      · obtain ⟨i, w674330, w399631⟩ := (wellFounded_lt (α := Fin m)).has_min {i | d i ≠ 0} z
        have w514551 : ∀ j < i, d j = 0 := fun j c => by_contra fun q => w399631 j q c
        rw [Finset.sum_eq_single i (fun j _ c => ite_eq_right fun q => (lt_or_gt_of_ne c).elim (fun c => q.1 (w514551 j c))
          fun c => w674330 (q.2 i c)) (by simp), ite_eq_left ⟨w674330, w514551⟩]
      · simp [h d (by simp [fun i => not_not.1 (not_exists.1 z i)])]
    rw [e]
    refine sum_mem fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) ((ih _).2 fun d c => ?_)
    rw [hg, h _ (by rw [dg]; omega), ite_self]
theorem w884173 (f : w413510 m A) : f ∈ w165267 m A ↔ constantCoeff f = 0 := by
  rw [← pow_one (w165267 m A), w703842]
  refine ⟨fun h => h 0 (by simp), fun h d c => ?_⟩
  rwa [show d = 0 from Finsupp.ext fun i => Finset.sum_eq_zero_iff.1 (Nat.lt_one_iff.1 c) i (Finset.mem_univ i)]
theorem w662704 (P : w590302 p A) (r : ℕ) : w590302 p (w413510 m A ⧸ w165267 m A ^ r) := by
  classical
  refine w276370 (ι := {d : Fin m →₀ ℕ // ∑ i, d i < r}) (AddEquiv.ofBijective (QuotientAddGroup.lift (w165267 m A ^ r).toAddSubgroup
    (Pi.addMonoidHom fun d : {d : Fin m →₀ ℕ // ∑ i, d i < r} => (coeff d.1).toAddMonoidHom)
    fun f h => funext fun d => (w703842 r f).1 h d.1 d.2) ⟨?_, fun v => ?_⟩) P
  · refine (injective_iff_map_eq_zero _).2 fun f h => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((w703842 r f).2 fun d c => congrFun h ⟨d, c⟩)
  · exact ⟨Ideal.Quotient.mk _ fun d => if c : ∑ i, d i < r then v ⟨d, c⟩ else 0, funext fun d => dif_pos d.2⟩

variable (p H μ Λ a) in
def w349098 : Prop := ∀ (A : Type) [CommRing A] I (π : A) x x', w544874 p I π → v974137 (Ideal.span {π}) x x' →
  (∃! Y, w568236 H a I x x' Y) ∧ ∀ Y, w568236 H a I x x' Y → w231902 H Λ Y ∧ w476069.w095252 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', w231902 H Λ Y' ∧ Y * w237790 p H μ A = w237790 p H μ A * Y') ∧
    ∀ x'' Y', v974137 (Ideal.span {π}) x' x'' → w568236 H a I x' x'' Y' → w568236 H a I x x'' (Y' * Y)
variable (p H μ Λ a) in
def w923690 : Prop := ∀ (A : Type) [CommRing A] I (π : A) x, w544874 p I π →
  ∀ Z, w135607 H μ Λ Z → ∃! x', v974137 (Ideal.span {π}) x x' ∧ ∃ Y, w568236 H a I x x' Y ∧ w925180 H μ (Y * ex H (π • Z))
variable (p H μ Λ) in
structure w403676 : Prop where
  hp : p.Prime ∧ 3 < p
  w113447 : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → w161820 H μ A
  ch : ∀ m (R : Type) [CommRing R] (a : w151962 n m R), a.v364617 p H μ Λ → w349098 p H μ Λ a ∧ w833885 p H μ Λ a ∧ w923690 p H μ Λ a
theorem v008408 (ty : w090124) (fb : w920562) (w656176 : w366161) : w280016 fun p _ _ H μ Λ _ => w403676 p H μ Λ :=
  both ty (both fb (both w656176 (w524127 fun _ _ _ _ _ _ _ hp o E w656176 fb ty => ⟨⟨hp, o⟩, E, fun m R _ a k =>
    ⟨ty m R a k, fb m R a k, fun A _ I π x h => (w656176 m R a k A I π x h).1⟩⟩)))
namespace w403676
variable (W : w403676 p H μ Λ) (o : a.v364617 p H μ Λ)
include W
theorem v424036 (P : w590302 p A) : w161820 H μ A := W.w113447 A _ P.2 (Ideal.mem_span_singleton_self _)
include o
theorem w305471 {I : Ideal A} {π : A} (d : w544874 p I π) (x : R →+* A) {k : w427199 n A} (w456038 : w231902 H Λ k)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ k i j) : ∃! s : (R →+* A) × w427199 n A, v974137 (Ideal.span {π}) x s.1 ∧
      w568236 H a I x s.1 s.2 ∧ w925180 H μ (k * s.2⁻¹) := by
  obtain ⟨ty, -, w656176⟩ := W.ch _ _ a o
  have := d.2.2.1
  have E := W.w113447 A I this d.2.2.2.1
  obtain ⟨Z, ⟨z, f⟩, -⟩ := E.w100519 d.2.1 (IsAdicComplete.le_jacobson_bot I d.2.2.2.2.1) w456038 h
  obtain ⟨x', ⟨m1, Y, t, y⟩, u⟩ := w656176 A I π x d Z z
  have e := E.w107602 (w734571.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π)
  refine ⟨(x', Y), ⟨m1, t, ?_⟩, fun s ⟨w066881, t', y'⟩ => ?_⟩
  · have := w318516 f (v165967 y (w433939 (w939312 ((ty A I π x x' d m1).2 Y t).1 e)))
    rwa [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (w433939 e)] at this
  have b := ((ty A I π x _ d w066881).2 _ t').1
  have := w318516 (v165967 y' (w433939 (w939312 w456038 (w860305 b)))) f
  rw [Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ (w433939 w456038), nonsing_inv_nonsing_inv _ (w433939 b)] at this
  obtain rfl := u _ ⟨w066881, _, t', this⟩
  exact Prod.ext rfl ((ty A I π x _ d w066881).1.unique t' t)
theorem move {φ : A →+* A} (P : w590302 p A) (L' : Lift p φ) (r : w351772 p A) {x : R →+* A} {G₀ G k : w427199 n A} (b : w664428 p H a φ x G₀)
    (w : w102026 p H μ Λ G) (w456038 : w231902 H Λ k) (c : w697109 φ G₀ G k) : ∃! s : (R →+* A) × w427199 n A, w889322 p H μ Λ a φ G s.1 s.2 ∧
      ∃ Y, w568236 H a (Ideal.span {(p : A)}) x s.1 Y ∧ s.2 * Y = k := by
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  have d := v592540 W.hp.1 W.hp.2 P
  obtain ⟨⟨x', Y⟩, ⟨m1, t, y⟩, u⟩ := W.w305471 o d x w456038 fun i j h => v040221 L' r (by
    obtain ⟨g, -, rfl⟩ := w
    obtain ⟨g₀, g1, rfl⟩ := ((fb A φ x P L').2 _ b).1
    have e : w237790 p H μ A * (g * k * g₀⁻¹) = k.map φ * w237790 p H μ A := by
      rw [← mul_assoc, ← mul_assoc, c, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (w433939 g1)]
    have e := congrFun₂ e i j
    have := abs_le.1 ((W.v424036 P).w i); have := abs_le.1 ((W.v424036 P).w j)
    obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt i ⬝ᵥ μ).toNat = (1 - H.wt j ⬝ᵥ μ).toNat + (d + 1) :=
      ⟨(H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ - 1).toNat, by omega⟩
    rw [w237790, diagonal_mul, mul_diagonal, hd, pow_add, mul_assoc, mul_comm (k.map φ i j), pow_succ', mul_assoc] at e
    exact ⟨_, ((P.1.pow _).left e).symm⟩)
  have w223984 := ((ty A _ _ x _ d m1).2 _ t).1
  obtain ⟨G₁, w747348, -⟩ := (fb A φ x' P L').1
  refine ⟨(x', k * Y⁻¹), ⟨⟨w939312 w456038 (w860305 w223984), y, G₁, w747348, w040872 (w665366 (((fb A φ x P L').2 _ b).2.2 _ _ _ w747348 t) (w433939 w223984)) c⟩, Y, t,
    nonsing_inv_mul_cancel_right _ _ (w433939 w223984)⟩, ?_⟩
  rintro ⟨x₂, k₂⟩ ⟨f, Y₂, t₂, rfl⟩
  have e := mul_nonsing_inv_cancel_right Y₂ k₂ (w433939 ((ty A _ _ x _ d t₂.1).2 _ t₂).1)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (u (x₂, Y₂) ⟨t₂.1, t₂, e.symm ▸ f.2.1⟩)
  exact Prod.ext rfl e.symm
theorem w055653 (w603763 : w300258) {m' : ℕ} {φ₀ : A →+* A} {φ : w413510 m' A →+* w413510 m' A} (w : w090729 p φ₀ φ) {G : w427199 n (w413510 m' A)} (wn : w102026 p H μ Λ G)
    {x : R →+* A} {k : w427199 n A} (f : w889322 p H μ Λ a φ₀ (G.map constantCoeff) x k) : ∃! s : (R →+* w413510 m' A) × w427199 n (w413510 m' A),
      w889322 p H μ Λ a φ G s.1 s.2 ∧ constantCoeff.comp s.1 = x ∧ s.2.map constantCoeff = k := by
  obtain ⟨-, l', P, -, -, c1, c2, -⟩ := w603763 p m' A φ₀ W.hp.1 w.1 w.2.1
  obtain ⟨-, fb, -⟩ := W.ch _ _ a o
  obtain ⟨w456038, w475049, G₁, b, c⟩ := w407004 f C (RingHom.ext w.2.2.2)
  rw [Ideal.span_insert] at c2
  have j : w165267 m' A ≤ (w165267 m' A ^ 2).comap φ := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact show φ (X i) ∈ _ from w.2.2.1 i ▸ Ideal.pow_le_pow_right W.hp.1.two_le (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) p))
  refine (existsUnique_congr fun s => and_congr_right' (and_congr ?_ ?_)).1 (v537254 o fb (W.v424036 P) (w165267 m' A) c2 P
    (w662704 w.1) (l' φ w) (fun r => (Ideal.pow_right_mono j _).trans ((Ideal.le_comap_pow φ _).trans (Ideal.comap_mono (by
      rw [← pow_mul]; exact Ideal.pow_le_pow_right (by omega))))) wn (z₀ := C.comp x) w456038 w475049 fun G₂ b' => ?_)
  · exact (forall_congr' fun f => (w884173 _).trans (by rw [map_sub, sub_eq_zero]; rfl)).trans RingHom.ext_iff.symm
  · exact (forall₂_congr fun i j => (w884173 _).trans (by rw [Matrix.sub_apply, map_sub, sub_eq_zero]; rfl)).trans Matrix.ext_iff
  · rw [(fb _ φ _ P (l' φ w)).1.unique b' b, ← c, Matrix.map_mul, Matrix.map_mul]
    exact congrArg (· * _) (Matrix.ext fun i j => Ideal.Quotient.eq.2 (by rw [pow_one, w884173]; simp))
end w403676

theorem w005201 (ty : w090124) (fb : w920562) (w656176 : w366161) (w603763 : w300258) : w431382 := both (v008408 ty fb w656176) (w524127 fun p _ _ _ _ _ _ hp _ _ W _ _ _ a o
    A _ m' φ₀ φ x₀ G₀ G k₀ w r b wn w456038 c => by
  obtain ⟨s, ⟨f, t⟩, u⟩ := W.move o w.1 w.2.1 (fun a h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (IsReduced.eq_zero _ ⟨p, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩))) b (w215020 wn _) w456038 c
  obtain ⟨z, ⟨f', e1, e2⟩, u'⟩ := W.w055653 o w603763 w wn f
  refine ⟨z, ⟨f'.1, f'.2.1, f'.2.2, e1 ▸ e2 ▸ t⟩, fun y ⟨w223984, y2, w501625, w822701⟩ => ?_⟩
  have := Prod.ext_iff.1 (u (_, _) ⟨w407004 ⟨w223984, y2, w501625⟩ constantCoeff (w037702 w603763 hp w).symm, w822701⟩)
  exact u' y ⟨⟨w223984, y2, w501625⟩, this⟩)

end w581521.w380013.w559729
