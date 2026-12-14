import P.M53412
import P.M04601

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w990750
open Matrix w559729 Filter
open w692049 (w555103)
variable {n l m m' p : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : w151962 n m R} {a' : w151962 n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : w427199 n A} {π : A}

theorem w233179 (x : R →+* A) : v974137 I x x := fun _ => (sub_self (x _)).symm ▸ I.zero_mem
theorem w988352 (h : v974137 I x x') : v974137 I x' x := fun f => neg_sub (x' f) _ ▸ I.neg_mem (h f)
theorem w141780 (h : v974137 I x x') (k : v974137 I x' x'') : v974137 I x x'' := fun f => sub_add_sub_cancel (x'' f) (x' f) _ ▸ I.add_mem (k f) (h f)
theorem w076212 (h : w568236 H a I x x' Y) (m : v974137 J x x') {k : ℕ} (e : I ^ k ≤ J) : w568236 H a J x x' Y :=
  ⟨m, h.2.imp fun _ c => ⟨c.1, fun j => (c.2 (k * j)).mono fun _ c i i' => Ideal.pow_right_mono e j (pow_mul I k j ▸ c i i')⟩⟩
theorem w378780 {J : Ideal B} (τ : A →+* B) (h : w568236 H a I x x' Y) (e : I.map τ ≤ J) : w568236 H a J (τ.comp x) (τ.comp x') (Y.map τ) := by
  obtain ⟨h, q, c, d⟩ := h
  refine ⟨fun f => e (map_sub τ (x' f) _ ▸ Ideal.mem_map_of_mem τ (h f) :), τ ∘ q, fun K => by simpa using congrArg τ (c K),
    fun k => (d k).mono fun N c i j => ?_⟩
  have := Ideal.pow_right_mono e k (Ideal.map_pow τ I k ▸ Ideal.mem_map_of_mem τ (c i j))
  simpa [Matrix.sum_apply] using this
theorem w084451 (τ : A →+* B) : (Ideal.span {(p : A)}).map τ ≤ Ideal.span {(p : B)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
theorem w803677 (h : w568236 H a I x x' Y) (φ G) : w568236 H ⟨a.t, a.d, a.A, φ, G⟩ I x x' Y := by
  have : w324956 H ⟨a.t, a.d, a.A, φ, G⟩ = w324956 H a := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => simp only [w324956, ih]
  unfold w568236
  rw [this]
  exact h
theorem w971575 (h : IsAdicComplete J A) (l : J ≤ I) {k : ℕ} (e : I ^ k ≤ J) : IsAdicComplete I A := by
  have e' : ∀ j, I ^ ((k + 1) * j) ≤ J ^ j := fun j => pow_mul I _ j ▸ Ideal.pow_right_mono
    ((Ideal.pow_le_pow_right k.le_succ).trans e) j
  have : IsHausdorff I A := ⟨fun x c => h.haus x fun j => (c _).mono (Submodule.smul_mono_left (e' j))⟩
  have : IsPrecomplete I A := ⟨fun f c => (h.prec (f := fun j => f ((k + 1) * j)) fun u =>
    (c (Nat.mul_le_mul_left _ u)).mono (Submodule.smul_mono_left (e' _))).imp fun L u j =>
      (c (Nat.le_mul_of_pos_left j k.succ_pos)).trans ((u j).mono (Submodule.smul_mono_left (Ideal.pow_right_mono l j)))⟩
  constructor
theorem v750018 (h : IsAdicComplete I A) {z : A} (e : ∀ k, z ∈ I ^ k) : z = 0 := h.haus z fun k => by simpa [SModEq.zero] using e k
theorem w424399 (h : IsAdicComplete I A) {z : A} (e : z - 1 ∈ I) : IsUnit z := by
  simpa using Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I e) 1
theorem w667433 (hp : p.Prime) (r : IsRegular (p : A)) (r' : IsRegular π) (h : IsAdicComplete I A) (m : (p : A) ∈ I) (m' : π ∈ I)
    (e : ∀ j v, (p - 1) * v ≤ j → ∃ c ∈ I ^ ((j + 1) / 2), π ^ j = p ^ v * c) : w544874 p I π := by
  have : ∀ j, ∃ q ∈ I ^ ((j + 1) / 2), (j + 1).factorial • q = π ^ j := fun j => by
    have := Fact.mk hp
    obtain ⟨c, c1, c2⟩ := e j _ (Nat.le_of_lt_succ (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p j.succ_ne_zero))
    obtain ⟨s, t, st⟩ := (Nat.isCoprime_iff_coprime.2 (Nat.coprime_ordCompl hp (Nat.factorial_ne_zero (j + 1)))).intCast (R := A)
    obtain ⟨u, hu⟩ := (isUnit_of_mul_isUnit_right (w424399 h (z := t * _) (by
      rw [← st, sub_add_cancel_right, Int.cast_natCast]; exact I.neg_mem (I.mul_mem_left s m)))).exists_right_inv
    refine ⟨u * c, Ideal.mul_mem_left _ u c1, ?_⟩
    rw [c2, nsmul_eq_mul, ← Nat.factorization_def _ hp]
    nth_rw 1 [← Nat.ordProj_mul_ordCompl_eq_self (j + 1).factorial p]
    rw [Int.cast_natCast] at hu
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_assoc _ u, hu, one_mul]
  choose q h1 h2 using this
  exact ⟨r, r', h, m, m', q, h2, fun j => Ideal.pow_le_self (by omega) (h1 _), fun k => eventually_atTop.2 ⟨2 * k, fun j e =>
    Ideal.pow_le_pow_right (by omega) (h1 j)⟩⟩
theorem w612098 (hp : p.Prime) (h3 : 3 < p) (h : w590302 p A) : w544874 p (Ideal.span {(p : A)}) p :=
  have m := Ideal.mem_span_singleton_self (p : A)
  w667433 hp h.1 h.1 h.2 m m fun j v e => have : 2 * v ≤ j := (Nat.mul_le_mul_right v (by omega)).trans e
    ⟨p ^ (j - v), Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow m _), by rw [← pow_add, Nat.add_sub_cancel' (by omega)]⟩
theorem w939979 {φ : R →+* R} {ψ : A →+* A} (h : Lift p φ) (k : Lift p ψ) : v974137 (Ideal.span {(p : A)}) (x.comp φ) (ψ.comp x) := fun f => by
  have := sub_mem (k (x f)) (w084451 x (Ideal.mem_map_of_mem x (h f)))
  rwa [map_sub, map_pow, sub_sub_sub_cancel_right] at this
theorem w590779 (o : a.v364617 p H μ Λ) (m : (p : A) ∈ I) (h : v974137 I x x') {k : ℕ} (e : I ^ k ≤ Ideal.span {π ^ 2})
    (d : ∀ i, π ∣ x' (a.t i) - x (a.t i)) (f : R) : π ^ 2 ∣ x' f - (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i))) := by
  let q := Ideal.Quotient.mk (Ideal.span {π ^ 2})
  let y : R →+* A ⧸ Ideal.span {π ^ 2} :=
    { toFun f := q (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i)))
      map_one' := by simp
      map_zero' := by simp
      map_add' f g := by simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
      map_mul' f g := (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by
        convert sq π ▸ mul_dvd_mul (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (d i).mul_left (x (a.d i f)))
          (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (d i).mul_left (x (a.d i g))) using 1
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring))).symm }
  have c : ∀ z ∈ I, q z ∈ I.map q := fun _ => Ideal.mem_map_of_mem q
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun ((o.w368920 _ (I.map q) (w971575 (J := ⊥) (k := k)
    inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (e.trans Ideal.mk_ker.ge)))
    (map_natCast q p ▸ c _ m) (q.comp x) (fun i => q (x' (a.t i))) fun i => c _ (h _)).unique (y₁ := q.comp x') (y₂ := y)
      ⟨fun f => c _ (h f), fun _ => rfl⟩ ⟨fun f => c (x f + _ - x f) (by
        rw [add_sub_cancel_left]; exact I.sum_mem fun i _ => I.mul_mem_left _ (h _)), fun j => congrArg q (by simp [o.dt])⟩) f))

variable (p H μ Λ) in
structure w613442 : Prop where
  hp : p.Prime ∧ 3 < p
  w113447 : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → w161820 H μ A
  ty : ∀ m (R : Type) [CommRing R] (a : w151962 n m R), a.v364617 p H μ Λ → ∀ (A : Type) [CommRing A] I (π : A) x x', w544874 p I π →
    v974137 (Ideal.span {π}) x x' → (∃! Y, w568236 H a I x x' Y) ∧ ∀ Y, w568236 H a I x x' Y → w231902 H Λ Y ∧ w476069.w095252 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', w231902 H Λ Y' ∧ Y * w237790 p H μ A = w237790 p H μ A * Y') ∧
    ∀ x'' Y', v974137 (Ideal.span {π}) x' x'' → w568236 H a I x' x'' Y' → w568236 H a I x x'' (Y' * Y)
  nat : ∀ m (R : Type) [CommRing R] (a : w151962 n m R), a.v364617 p H μ Λ → ∀ (A : Type) [CommRing A] m' (R' : Type) [CommRing R']
    (a' : w151962 _ m' R') Λ' (η : R' →+* R) Γ, a'.v364617 p H μ Λ' → (∀ i, w373940 H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y',
    w544874 p I π → v974137 (Ideal.span {π}) x x' → w568236 H a I x x' Y → w568236 H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
  w656176 : ∀ m (R : Type) [CommRing R] (a : w151962 n m R), a.v364617 p H μ Λ → ∀ (A : Type) [CommRing A] I (π : A) x, w544874 p I π →
    (∀ Z, w135607 H μ Λ Z → ∃! x', v974137 (Ideal.span {π}) x x' ∧ ∃ Y, w568236 H a I x x' Y ∧ w925180 H μ (Y * ex H (π • Z))) ∧
    ∀ g : w427199 _ A, w231902 H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) → ∃! Z, w135607 H μ Λ Z ∧ w925180 H μ (g * ex H (π • Z))
theorem v457408 (ty : w090124) (nat : w670887) (w656176 : w366161) : w280016 fun p _ _ H μ Λ _ => w613442 p H μ Λ := fun n l H s => by
  obtain ⟨c0, p0, h0⟩ := v392561 s
  obtain ⟨c1, -, h1⟩ := ty n l H s
  obtain ⟨c2, -, h2⟩ := nat n l H s
  obtain ⟨w915672, -, h3⟩ := w656176 n l H s
  exact ⟨c0 + c1 + c2 + w915672, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩

theorem w906533 : w925180 H μ (1 : w427199 n A) := fun _ _ h => one_apply_ne fun e => h.ne (by rw [e])
variable (K : w613442 p H μ Λ) (o : a.v364617 p H μ Λ) (d : w544874 p I π)
include K o d
theorem w613442.v122109 (x : R →+* A) : w568236 H a I x x 1 := by
  obtain ⟨⟨Y, h, u⟩, c⟩ := K.ty _ _ a o A I π x x d (w233179 x)
  rwa [(c Y h).1.1.1.mul_right_cancel ((u _ ((c Y h).2.2.2 x Y (w233179 x) h)).trans (one_mul Y).symm)] at h
theorem w613442.w199536 (m : v974137 (Ideal.span {π}) x x') (h : w568236 H a I x x' Y) (f : w925180 H μ Y) : x = x' := by
  have := (K.w656176 _ _ a o A I π x d).1 0 fun i e => (e rfl).elim
  rw [smul_zero, show ex H (0 : w295602 n A) = 1 by simp [ex, L.w611040]] at this
  simp only [mul_one] at this
  exact this.unique ⟨w233179 x, 1, K.v122109 o d x, w906533⟩ ⟨m, Y, h, f⟩
theorem w613442.w448990 {η : R' →+* R} {Γ : w427199 n R} (o' : a'.v364617 p H μ Λ) (u : w231902 H Λ Γ) (f : w925180 H μ Γ)
    (fl : ∀ i, w373940 H a a' (a.d i) (RingHom.id R) η Γ) (x : R →+* A) (y : R' →+* A) (m : v974137 (Ideal.span {π}) (x.comp η) y) :
    ∃ x', v974137 (Ideal.span {π}) x x' ∧ x'.comp η = y := by
  obtain ⟨⟨Y, h, -⟩, c⟩ := K.ty _ _ a' o' A I π _ y d m
  obtain ⟨c1, c2, -, w915672⟩ := c Y h
  have u' := w939312 c1 (w179757 u x)
  obtain ⟨Z, ⟨w617143, w020316⟩, -⟩ := (K.w656176 _ _ a o A I π x d).2 _ u' fun i j e => by
    rw [← sub_add_cancel Y 1, add_mul, one_mul, Matrix.add_apply, w384863 f x i j e, add_zero, mul_apply]
    exact Finset.dvd_sum fun k _ => (Ideal.mem_span_singleton.1 (c2 i k)).mul_right _
  obtain ⟨x', ⟨m', Y₁, h₁, f₁⟩, -⟩ := (K.w656176 _ _ a o A I π x d).1 Z w617143
  have w066881 : v974137 _ y (x'.comp η) := w141780 (w988352 m) fun f => m' (η f)
  obtain ⟨⟨T, t, -⟩, -⟩ := K.ty _ _ a' o' A I π _ _ d w066881
  refine ⟨x', m', (K.w199536 o' d w066881 t (w304167 w020316 (w433939 (w939312 u' ((K.w113447 A I d.2.2.1 d.2.2.2.1).w107602 fun i e =>
    w617143 i (right_ne_zero_of_mul e)))).isRegular ?_)).symm⟩
  rw [← mul_assoc, ← mul_assoc, K.nat _ _ a o A _ _ a' Λ η Γ o' fl I π x x' _ _ d m' h₁ (w915672 _ T w066881 t), mul_assoc]
  exact w318516 (w384863 f x') f₁
omit K o d in
theorem w448990 : w237805 := fun _ _ ty nat w656176 n l H s => (v457408 ty nat w656176 n l H s).imp fun _ h => ⟨h.1,
  fun Λ p μ hp c w _ _ _ _ o _ _ _ _ _ _ _ _ o' u f fl _ _ x y d => (h.2 Λ p μ hp c w).w448990 o d o' u f fl x y⟩

omit K o d
theorem w569586 (s : w681938) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]
  omega
theorem w457416 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (r : IsRegular (p : A)) {g : w427199 n A}
    (h : ∀ v, (p : A) • (w237790 p H μ A * g * ad H.L A v) = ad H.L A ((w237790 p H μ A * g) *ᵥ v) * (w237790 p H μ A * g)) : L.w954675 H.L g := fun v => by
  refine w771491 (H := H) (μ := μ) r (w766342 r ?_)
  rw [← mul_assoc, h, ← mulVec_mulVec, ← mul_assoc, w237790, ← w454723 (μ := μ) (fun i => (p : A) * p ^ (1 - H.wt i ⬝ᵥ μ).toNat) _ _ fun q i j e => by
    have := abs_le.1 (w q); have := abs_le.1 (w i); have := abs_le.1 (w j)
    rw [← pow_succ', ← pow_add]; congr 1; omega, ← mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← diagonal_smul]
  rfl
variable {D : w063846} {C : D.v410370} [Fact p.Prime] (e : w579524 D C p) {M : ℕ} {c : w933418.w289150 e.w C e.s M}
theorem w219399 (h : c ∈ e.𝒜 M) {φ} (f : w933418.Lift c φ) : (e.v157470 c φ).v364617 p e.H e.μ ⊤ := by
  obtain ⟨f1, f2, g, w207706⟩ := (e.w369873.phi M c h).2.2 φ f
  have w := e.hH.2.2
  replace w207706 : e.Φ c φ = w237790 p e.H e.μ c.R * g := w207706.trans (congrArg (diagonal · * _) (funext fun i => congrArg _ (by
    have := w i; omega)))
  refine ⟨⟨⟨c.w589363, c.w619158⟩, f⟩, fun B _ I w151872 m x τ t => (existsUnique_congr fun y => and_congr_left' (show
    (Ideal.Quotient.mk I).comp y = _ ↔ v974137 I x y from DFunLike.ext_iff.trans (forall_congr' fun r => Ideal.Quotient.eq))).1 (w726954.w895915 p _ _ c.t ⟨c.w589363, c.w619158⟩ c.w368920 B I w151872 m ((Ideal.Quotient.mk I).comp x) τ
      fun i => Ideal.Quotient.eq.2 (t i)), c.dt, fun _ _ _ => trivial, e.hH.2.1 ▸ c.w642268,
    ⟨e.s.low.trans (Equiv.subtypeEquivRight fun i => ?_), c.w076561⟩, e.hH.2.1 ▸ f1, g, ⟨⟨g.isUnit, w457416 (w569586 e.tow681938) c.w589363 ?_⟩,
      fun _ _ _ => trivial⟩, w207706⟩
  · have := w i
    rw [Fin.ext_iff, and_iff_left (AddSubgroup.mem_top _)]
    change _ = 0 ↔ _
    omega
  · rw [← w207706, e.hH.2.1]
    exact f2
theorem w305302 (h : c ∈ e.𝒜 M) : ∃ φ, w933418.Lift c φ := by
  have := (e.w369873.phi M c h).1
  have m := Ideal.mem_span_singleton_self (p : c.R)
  have : CharP (c.R ⧸ Ideal.span {(p : c.R)}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 m)
  exact (w726954.w895915 p _ _ c.t ⟨c.w589363, c.w619158⟩ c.w368920 _ _ c.w619158 m ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => c.t i ^ p)
    fun i => rfl).exists.imp fun φ h f => Ideal.Quotient.eq.1 (DFunLike.congr_fun h.1 f)
theorem w280671 (K : w613442 p e.H e.μ ⊤) (h : c ∈ e.𝒜 M) {φ φ'} (f : w933418.Lift c φ) (f' : w933418.Lift c φ') {ψ : A →+* A} {x G} (d : w590302 p A)
    (k : Lift p ψ) (b : w664428 p e.H (e.v157470 c φ) ψ x G) : w664428 p e.H (e.v157470 c φ') ψ x G := by
  obtain ⟨Y, y, rfl⟩ := b
  have o := w219399 e h f
  obtain ⟨⟨Z, z, -⟩, -⟩ := K.ty _ _ _ o _ _ _ φ φ' (w612098 K.hp.1 K.hp.2 o.pad.1) fun r =>
    sub_sub_sub_cancel_right (φ' r) (φ r) (r ^ p) ▸ sub_mem (f' r) (f r)
  have j : w324956 e.H (e.v157470 c φ) = w933418.w324956 c := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [w324956, ih, e.hH.2.1]; rfl
  have z' : e.Φ c φ' = Z * e.Φ c φ := sub_eq_zero.1 (Matrix.ext fun i i' => v750018 c.w619158 fun k => by
    obtain ⟨-, q, w087246, w105579⟩ := z
    obtain ⟨N, ⟨Q, n1⟩, w570428⟩ := ((e.w369873.w786356 M c h φ φ' f f' q w087246 k).and (w105579 k)).exists
    rw [j] at w570428
    rw [← sub_sub_sub_cancel_right _ _ (_ * e.Φ c φ), n1, ← sub_mul, Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow,
      mul_apply]
    exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k))
      (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (w570428 i l)))
  have d' := w612098 K.hp.1 K.hp.2 d
  have m := w939979 (x := x) f' k
  obtain ⟨⟨T, t, -⟩, -⟩ := K.ty _ _ _ o _ _ _ _ _ d' m
  have w594299 := w378780 x z (w084451 x)
  exact ⟨T, w803677 t _ _, by
    rw [(K.ty _ _ _ o _ _ _ _ _ d' y.1).1.unique y (((K.ty _ _ _ o _ _ _ _ _ d' w594299.1).2 _ w594299).2.2.2 _ T m t), mul_assoc,
      ← Matrix.map_mul]
    exact congrArg (T * Matrix.map · x) z'.symm⟩
omit e in
theorem w213413 (ty : w090124) (nat : w670887) (w656176 : w366161) : w183076 := fun D C g _ => (v457408 ty nat w656176 _ _ g.H g.hH.1).imp fun _ h => ⟨h.1, by
  rintro p _ e rfl c M a m
  exact ⟨w305302 e m, fun φ f => ⟨w219399 e m f, fun φ' f' A _ ψ x G => w280671 e (h.2 ⊤ p _ Fact.out c (w569586 e.tow681938)) m f f'⟩⟩⟩

end w581521.w380013.w990750
