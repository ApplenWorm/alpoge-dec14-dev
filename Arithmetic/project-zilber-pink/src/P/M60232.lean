import P.M29731
import P.M26734
import P.M63005
import P.M77761

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w926680
open Matrix w380013 w380013.w559729
open w581521.w568236 (w636364 w254398 w660661 w126605 w411717 v011502 w206300 w251474 w862183 w809764)
open w692049 (w555103)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ Λ' : w476069.v574918 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : w151962 n m R} {b : w151962 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : w427199 n A}
  {Z Z' : w295602 n A}

variable (p H μ) in
structure w613442 : Prop where
  hp : p.Prime
  o : p ≠ 2
  w113447 : ∀ {A : Type} [CommRing A], w590302 p A → w161820 H μ A
  w779923 : ∀ {A : Type} [CommRing A] {Λ} {g : w427199 n A}, w590302 p A → g ∈ w476069.G H Λ ⊤ → w231902 H Λ g
  wn : ∀ {Λ m} {R A : Type} [CommRing R] [CommRing A] {a : w151962 n m R} {φ : A →+* A} {x G}, a.v364617 p H μ Λ → w590302 p A → Lift p φ →
    w664428 p H a φ x G → w102026 p H μ Λ G ∧ ∀ d, w373940 H a a d x (φ.comp x) G
  w656176 : ∀ {Λ m} {R A : Type} [CommRing R] [CommRing A] {a : w151962 n m R} {Z}, a.v364617 p H μ Λ → w590302 p A → w135607 H μ Λ Z → ∀ x : R →+* A,
    ∃! x', v974137 (w584435 p A) x x' ∧ ∃ Y, w568236 H a (w584435 p A) x x' Y ∧ w925180 H μ (Y * ex H ((p : A) • Z))
theorem v457408 (s : w476069.Std H) : ∃ c, 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → w613442 p H μ := by
  obtain ⟨c, c0, h⟩ := v392561 s
  obtain ⟨c1, -, h1⟩ := w581521.w568236.v795964 _ _ H s
  obtain ⟨c2, -, h2⟩ := w581521.w568236.w656176 _ _ H s
  refine ⟨c + c1 + c2, by omega, fun p μ hp u w => ?_⟩
  obtain ⟨o, E⟩ := h p μ hp (by omega) w
  refine ⟨hp, by omega, fun P => E _ _ P.2 (mem_span_singleton_self _), fun {A _ Λ g} P h => ?_, fun ok P w384715 f =>
    (((h1 _ p μ hp (by omega) w _ _ _ ok _ _ _ P w384715).2 _ f).imp_right And.left), fun ok P z x =>
    (h2 _ p μ hp (by omega) w _ _ _ ok _ _ _ x (w206300 hp (by omega) P)).1 _ z⟩
  have E := E _ _ P.2 (mem_span_singleton_self _)
  have w042391 : IsUnit (2 * 3 : A) := by convert E.w042391 using 1; norm_num
  have γ : w476069.w161820 H A := ⟨isUnit_of_mul_isUnit_left w042391, isUnit_of_mul_isUnit_right w042391, E.k, fun i hi => by
    have := congrArg (Int.castRingHom A).mapMatrix (s.w778835 i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from w476069.w689330 i] at this
    rw [w476069.w689330]; exact this⟩
  obtain ⟨g', -, e⟩ := w476069.v011509.w086024 γ h
  exact ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse e), w476069.v011509.w165530 γ h⟩, fun i j z => by_contra fun c =>
    z (w476069.v011509.w433694 h i j c)⟩
theorem w539001 {Q : ∀ (_ : ℕ) {n l : ℕ}, w555103 n l → (Fin l → ℤ) → w476069.v574918 l → ℕ → Prop}
    (h : ∀ p n l (H : w555103 n l) μ Λ c, w613442 p H μ → Q p H μ Λ c) : w280016 Q :=
  fun n l H s => (v457408 s).imp fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c (a.2 p μ hp b w)⟩

theorem w013733 (h : w664428 p H a φ x G) (τ : A →+* B) {ψ : B →+* B} (e : ψ.comp τ = τ.comp φ) : w664428 p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, t, rfl⟩ := h
  refine ⟨Y.map τ, ?_, Matrix.map_mul⟩
  rw [← RingHom.comp_assoc x τ ψ, e]; exact w660661 τ (v011502 τ) t
theorem w286405 (d : w927134 A) : (1 : w427199 n A).map d = 0 := by
  ext i j; simp [one_apply, apply_ite d]
theorem w266029 {d : w927134 A} {y : R' →+* A} (h : w373940 H a b d x y g) (e : g' * g = 1) : w373940 H b a d y x g' := by
  have z := w581521.w568236.w915899.w759003 d g' g
  rw [e, w286405] at z
  rw [w373940, ← mul_one (_ + _), ← mul_eq_one_comm.1 e, ← mul_assoc, add_mul, mul_assoc g', ← h, mul_add, ← add_assoc, ← z, zero_add,
    ← mul_assoc, e, one_mul]
theorem w464676 {c : A} (r : IsRegular c) (e : g * g' = c • 1) : IsRegular g.det :=
  (isRegular_mul_iff.1 (by rw [← det_mul, e, det_smul, det_one, mul_one]; exact r.pow _)).1
theorem w165959 {c : A} (r : IsRegular c) (e : g * g' = c • 1) (h : G * g = G' * g) : G = G' :=
  w766342 r (by rw [← mul_one G, ← mul_one G', ← mul_smul_comm, ← mul_smul_comm, ← e, ← mul_assoc, h, mul_assoc])
theorem w782877 {I : Ideal A} [IsHausdorff I A] (u : (p : A) ∈ I) (s : ∀ w : R, ∃ a, (p : R) ∣ w - a ^ p) (h : v974137 I x x') : x' = x := by
  have : ∀ k w, x' w - x w ∈ I ^ (k + 1) := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact h
    | succ k ih =>
      intro w
      obtain ⟨a, b, e⟩ := s w
      obtain ⟨r, f⟩ := Polynomial.powAddExpansion (x a) (x' a - x a) p
      have : x' w - x w = (x' b - x b) * p + (x' a - x a) * (p * x a ^ (p - 1) + r * (x' a - x a)) := by
        rw [add_sub_cancel] at f
        rw [sub_eq_iff_eq_add.1 e]; simp only [map_add, map_mul, map_pow, map_natCast]
        linear_combination f
      rw [this, pow_succ]
      exact add_mem (Ideal.mul_mem_mul (ih b) u) (Ideal.mul_mem_mul (ih a) (add_mem (I.mul_mem_right _ u) (I.mul_mem_left _ (h a))))
  exact RingHom.ext fun w => sub_eq_zero.1 (w809764 (I := I) fun k => Ideal.pow_le_pow_right k.le_succ (this k w))
theorem w972394 (w : w371044 p W) (c : W) : ∃ a, (p : W) ∣ c - a ^ p := by
  have := Ideal.Quotient.nontrivial_iff.2 w.2.2.1.ne_top
  have := (Ideal.Quotient.mk (w584435 p W)).domain_nontrivial
  obtain ⟨a, e⟩ := w.2.2.2 _ (Polynomial.monic_X_pow_sub_C c w.1.ne_zero) (by
    rw [Polynomial.degree_X_pow_sub_C w.1.pos]; exact_mod_cast w.1.pos)
  exact ⟨a, dvd_sub_comm.1 (by simpa using e)⟩
theorem v599770 (h : Lie.v298013 H.L g) : w231902 H ⊤ g := ⟨h, fun _ _ _ => trivial⟩
theorem w499190 : w231902 H (w476069.w095070 ⊤ μ) g ↔ w231902 H ⊤ g ∧ w925180 H μ g ∧ w925180 H (-μ) g := by
  have z : ∀ i j, H.wt i - H.wt j ∈ w476069.w095070 ⊤ μ ↔ H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ := fun i j => by
    simp [w476069.w095070, sub_eq_zero]
  simp only [w231902, w925180, z, dotProduct_neg]
  exact ⟨fun h => ⟨⟨h.1, fun _ _ _ => trivial⟩, fun i j c => by_contra fun e => c.ne (h.2 i j e), fun i j c =>
    by_contra fun e => c.ne (by rw [h.2 i j e])⟩, fun h => ⟨h.1.1, fun i j e => by
      have := mt (h.2.1 i j) e; have := mt (h.2.2 i j) e; omega⟩⟩
theorem w531907 (h : w231902 H (w476069.w095070 ⊤ μ) g) : g * w237790 p H μ A = w237790 p H μ A * g := by
  ext i j
  rw [w237790, mul_diagonal, diagonal_mul, mul_comm]
  by_cases e : g i j = 0
  · rw [e, mul_zero, mul_zero]
  · have := mt ((w499190.1 h).2.1 i j) e
    have := mt ((w499190.1 h).2.2 i j) e
    rw [dotProduct_neg, dotProduct_neg] at this
    rw [show H.wt j ⬝ᵥ μ = H.wt i ⬝ᵥ μ by omega]
theorem w885129 (d : Fin n → A) : w925180 H μ (diagonal d) := w801746.2 (w752984 (v585129 μ).zero_mem d)
theorem w928654 (h : g * ad H.L A Z = ad H.L A Z' * g) : g * ex H Z = ex H Z' * g := by
  rw [ex, ex, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, sq, sq, ← mul_assoc, h,
    mul_assoc, h, mul_assoc]

namespace w613442
variable (K : w613442 p H μ) (ok : a.v364617 p H μ Λ) (P : w590302 p A)
include K ok P
theorem w649965 (h : v974137 (w584435 p A) x x') : ∃! Y, w568236 H a (w584435 p A) x x' Y := (w254398 ok).w649965 K.hp (w206300 K.hp K.o P) h
theorem w692588 {x'' Y'} (t : w568236 H a (w584435 p A) x x' Y) (t' : w568236 H a (w584435 p A) x' x'' Y') : w568236 H a (w584435 p A) x x'' (Y' * Y) :=
  (w254398 ok).w948337 K.hp (w206300 K.hp K.o P) t.1 t t'.1 t'
theorem w609755 (t : w568236 H a (w584435 p A) x x' Y) : w231902 H Λ Y ∧ ∀ i j, (p : A) ∣ (Y - 1) i j :=
  (w254398 ok).w609755 K.hp (w206300 K.hp K.o P) t.1 t
theorem w094964 (x : R →+* A) : w568236 H a (w584435 p A) x x 1 := by
  obtain ⟨Y, t, u⟩ := K.w649965 ok P (x := x) fun f => (sub_self (x f)).symm ▸ zero_mem _
  exact (K.w609755 ok P t).1.1.1.mul_eq_left.1 (u _ (K.w692588 ok P t t)) ▸ t
theorem w069961 (w384715 : Lift p φ) (x : R →+* A) : ∃! G, w664428 p H a φ x G := by
  obtain ⟨Y, t, u⟩ := K.w649965 ok P (w411717 (x := x) w384715 ok.pad.2)
  exact ⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => u Y' t' ▸ e⟩
theorem w999071 (e : φ.comp x = x.comp a.φ) : w664428 p H a φ x (a.G.map x) := ⟨1, e ▸ K.w094964 ok P _, (one_mul _).symm⟩
theorem w666010 (w594483 : b.v364617 p H μ Λ') {η : R' →+* R} {Γ G₀ : w427199 n R} (fl : ∀ i, w373940 H a b (a.d i) (.id R) η Γ)
    (f : w664428 p H b a.φ η G₀) (c : w697109 a.φ a.G G₀ Γ) (f1 : w664428 p H a φ x G) (f2 : w664428 p H b φ (x.comp η) G') :
    w697109 φ G G' (Γ.map x) := by
  obtain ⟨w279962, t0, rfl⟩ := f
  obtain ⟨w590009, t1, rfl⟩ := f1
  obtain ⟨w916073, t2, rfl⟩ := f2
  obtain ⟨Y, t, -⟩ := K.w649965 w594483 P (x := (x.comp a.φ).comp η) (x' := (φ.comp x).comp η) fun f => t1.1 (η f)
  have w694113 : w279962.map x * b.G.map (x.comp η) * Γ.map x = Γ.map (x.comp a.φ) * a.G.map x := by
    have := congrArg (·.map x) c
    simp only [Matrix.map_mul] at this
    exact this
  rw [w697109, (K.w649965 w594483 P t2.1).unique t2 (K.w692588 w594483 P (w660661 x (v011502 x) t0) t), mul_assoc Y, mul_assoc Y, w694113, ← mul_assoc,
    (w254398 ok).w812350 K.hp (w206300 K.hp K.o P) t1.1 t1 (w254398 w594483) fl t, mul_assoc]
  rfl
end w613442
theorem w666010 : w515952 := w539001 fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ _ _ _ _ _ _ _ _ w594483 fl f c _ _ _ _ P _ => K.w666010 ok P w594483 fl f c

end w581521.w556393.w926680
