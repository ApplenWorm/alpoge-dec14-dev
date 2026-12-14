import P.M20525

set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix Finset Polynomial
open w692049 (w793557)
open Top.w959494

section
variable {p m : ℕ} {R A : Type} [CommRing R] [CommRing A]
def w264807 (p : ℕ) (t : Fin m → R) : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I →
  ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (t i) = τ i
def w084172 (y : R →+* A) (D : R →+ A) (J : Ideal A) : Prop := ∀ r, D r ∈ J ∧ ∀ s, D (r * s) = y r * D s + y s * D r
theorem w619158 {I : Ideal A} {N : ℕ} (h : I ^ N = ⊥) : IsAdicComplete I A where
  haus' x hx := by simpa [h] using hx N
  prec' f hf := ⟨f N, fun n => (le_total n N).elim hf fun l => by rw [show f N = f n by simpa [h] using hf l]⟩
def w084172.hom {y : R →+* A} {D : R →+ A} {J : Ideal A} (h : w084172 y D J) : R →+* A ⧸ J * J := RingHom.mk'
  ⟨⟨fun r => Ideal.Quotient.mk _ (y r + D r), by
    have := (h 1).2 1
    rw [mul_one, map_one y, one_mul, left_eq_add] at this
    rw [this, map_one, add_zero, map_one]⟩, fun r s => by
      rw [← map_mul, eq_comm, Ideal.Quotient.eq, map_mul, (h r).2]
      exact (congrArg (· ∈ J * J) (by ring)).mp (Ideal.mul_mem_mul (h r).1 (h s).1)⟩
  fun r s => (congrArg (Ideal.Quotient.mk _) (by rw [map_add, map_add, add_add_add_comm])).trans (map_add (Ideal.Quotient.mk _) _ _)
theorem w520274 {t : Fin m → R} (u : w264807 p t) {I J : Ideal A} {N : ℕ} (hp : (p : A) ∈ I) (hN : I ^ N ≤ J * J) (l : J ≤ I)
    {y y' : R →+* A} {D D' : R →+ A} (h : w084172 y D J) (h' : w084172 y' D' J) (c : ∀ r, y' r - y r ∈ I)
    (e : ∀ i, y' (t i) + D' (t i) = y (t i) + D (t i)) (r : R) : y' r + D' r - (y r + D r) ∈ J * J :=
  Ideal.Quotient.eq.1 (DFunLike.congr_fun ((u _ (I.map (Ideal.Quotient.mk (J * J))) (w619158 (N := N) (by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact hN))
    (map_natCast (Ideal.Quotient.mk (J * J)) p ▸ Ideal.mem_map_of_mem _ hp) _ _ fun _ => rfl).unique
    (y₁ := h'.hom) (y₂ := h.hom) ⟨RingHom.ext fun r => Ideal.Quotient.eq.2 (Ideal.mem_map_of_mem (Ideal.Quotient.mk _)
      ((congrArg (· ∈ I) (add_sub_add_comm _ _ _ _)).mpr (add_mem (c r) (l (sub_mem (h' r).1 (h r).1))))), fun i => congrArg (Ideal.Quotient.mk _) (e i)⟩
    ⟨rfl, fun _ => rfl⟩) r)
def w726233 (y : R →+* A) (d : Fin m → Derivation ℤ R R) (c : Fin m → A) : R →+ A :=
  AddMonoidHom.mk' (fun r => ∑ i, c i * y (d i r)) fun r s => by simp only [map_add, mul_add, sum_add_distrib]
theorem w533278 (y : R →+* A) (d : Fin m → Derivation ℤ R R) {c : Fin m → A} {J : Ideal A} (h : ∀ i, c i ∈ J) : w084172 y (w726233 y d c) J :=
  fun r => ⟨sum_mem (t := univ) fun i _ => J.mul_mem_right (y (d i r)) (h i), fun s => by
    simp only [w726233, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring⟩
variable {t : Fin m → R} {d : Fin m → Derivation ℤ R R} (u : w264807 p t) (dt : ∀ i j, d i (t j) = if i = j then 1 else 0)
include dt
theorem w569396 (y : R →+* A) (c : Fin m → A) (j : Fin m) : w726233 y d c (t j) = c j := by simp [w726233, dt, apply_ite y]
include u
theorem v113546 (w510753 : IsRegular (p : A)) (H : IsHausdorff (Ideal.span {(p : A)}) A) (η : R →+* A) (D : Derivation ℤ A A) (r : R) :
    D (η r) = ∑ j, D (η (t j)) * η (d j r) := sub_eq_zero.1 (H.haus _ fun n => by
  have k : ∀ x : A, p ^ (n + 1) * x ∈ Ideal.span {(p : A) ^ (n + 1)} := fun x => Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
  have := w520274 u (N := n + 1 + (n + 1)) (Ideal.mem_span_singleton_self _) (by rw [pow_add, Ideal.span_singleton_pow])
    (Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self _ n.succ_ne_zero)) (w533278 η d fun j => k (D (η (t j))))
    (D' := AddMonoidHom.mk' (fun r => p ^ (n + 1) * D (η r)) fun r s => by simp only [map_add, mul_add])
    (fun r => ⟨k _, fun s => by simp only [AddMonoidHom.mk'_apply, map_mul, Derivation.leibniz, smul_eq_mul]; ring⟩)
    (fun r => sub_self (η r) ▸ zero_mem _) (fun i => by rw [w569396 dt]; rfl) r
  simp only [add_sub_add_left_eq_sub, w726233, AddMonoidHom.mk'_apply, mul_assoc, ← mul_sum, ← mul_sub,
    Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at this
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ n.le_succ).trans ((w510753.pow _).left.dvd_cancel_left.1 this))
theorem w512300 {W : Type} [CommRing W] [IsLocalRing A] (ι : W →+* A) (w333408 : IsAdicComplete (Ideal.span {(p : W)}) W)
    (w398963 : Function.Surjective ((IsLocalRing.residue A).comp ι)) (ke : RingHom.ker ((IsLocalRing.residue A).comp ι) = .span {(p : W)})
    (un : ∀ a, IsUnit (ι a) → IsUnit a) {s : Finset R} (w785716 : ∀ T : Subring R, ↑s ⊆ (T : Set R) → (∀ r : R, p * r ∈ T) → ∀ r, r ∈ T)
    {x : R →+* A} {f : Fin m → R} (w513829 : IsUnit (x (of fun i j => d i (f j)).det)) (hf : ∀ j, x (f j) ∈ ι.range) :
    ∃ I : Ideal A, I.FG ∧ I ≤ IsLocalRing.maximalIdeal A ∧ ∀ n r, ∃ a, x r - ι a ∈ I ^ n := by
  classical
  let q := (Ideal.quotEquivOfEq ke.symm).trans (RingHom.quotientKerEquivOfSurjective w398963)
  have w384715 : ∀ τ : Fin m → W, (∀ i, x (t i) - ι (τ i) ∈ IsLocalRing.maximalIdeal A) → ∃ ξ : R →+* W,
      (∀ r, x r - ι (ξ r) ∈ IsLocalRing.maximalIdeal A) ∧ ∀ i, ξ (t i) = τ i := fun τ h =>
    (u W _ w333408 (Ideal.mem_span_singleton_self _) (q.symm.toRingHom.comp ((IsLocalRing.residue A).comp x)) τ fun i =>
      q.eq_symm_apply.2 (Ideal.Quotient.eq.2 (h i)).symm).exists.imp fun ξ k => ⟨fun r => Ideal.Quotient.eq.1
        (q.eq_symm_apply.1 (DFunLike.congr_fun k.1 r)).symm, k.2⟩
  choose τ hτ using fun i => w398963 (IsLocalRing.residue A (x (t i)))
  obtain ⟨w545084, h0, -⟩ := w384715 τ fun i => Ideal.Quotient.eq.1 (hτ i).symm
  have km : ∀ a, ι a ∈ IsLocalRing.maximalIdeal A ↔ (p : W) ∣ a := fun a =>
    Ideal.Quotient.eq_zero_iff_mem.symm.trans ((SetLike.ext_iff.1 ke a).trans Ideal.mem_span_singleton)
  obtain ⟨I, fg, l, hp, hs⟩ : ∃ I : Ideal A, I.FG ∧ I ≤ IsLocalRing.maximalIdeal A ∧ (p : A) ∈ I ∧ ∀ r ∈ s, x r - ι (w545084 r) ∈ I :=
    ⟨_, ⟨insert (p : A) (s.image fun r => x r - ι (w545084 r)), rfl⟩, Ideal.span_le.2 fun y h => (mem_insert.1 h).elim
      (fun e => e ▸ map_natCast ι p ▸ (km _).2 dvd_rfl) fun h => let ⟨r, _, e⟩ := mem_image.1 h; e ▸ h0 r,
      Ideal.subset_span (mem_insert_self _ _), fun r h => Ideal.subset_span (mem_insert_of_mem (mem_image_of_mem _ h))⟩
  have c : ∀ ξ : R →+* W, (∀ r, x r - ι (ξ r) ∈ IsLocalRing.maximalIdeal A) → ∀ r, x r - ι.comp ξ r ∈ I := fun ξ h r => by
    have := Ideal.Quotient.eq.1 (w785716 (((Ideal.Quotient.mk I).comp x).eqLocus ((Ideal.Quotient.mk I).comp (ι.comp w545084)))
      (fun r h => Ideal.Quotient.eq.2 (hs r h)) (fun r => Ideal.Quotient.eq.2 (by
        rw [map_mul, map_mul, map_natCast, map_natCast, ← mul_sub]; exact I.mul_mem_right _ hp)) r)
    obtain ⟨b, e⟩ := (km (w545084 r - ξ r)).1 (by rw [map_sub, ← sub_sub_sub_cancel_left _ _ (x r)]; exact sub_mem (h r) (h0 r))
    replace e := congrArg ι e
    rw [map_sub, map_mul, map_natCast] at e
    exact sub_add_sub_cancel (x r) _ _ ▸ add_mem this (e ▸ I.mul_mem_right (ι b) hp : ι (w545084 r) - ι (ξ r) ∈ I)
  have ty : ∀ n (ξ : R →+* W), (∀ r, x r - ι (ξ r) ∈ IsLocalRing.maximalIdeal A) → (∀ i, x (t i) - ι (ξ (t i)) ∈ I ^ (n + 1)) → ∀ r,
      x r - ι (ξ r) - ∑ i, (x (t i) - ι (ξ (t i))) * ι (ξ (d i r)) ∈ I ^ (n + 1 + 1) := fun n ξ h k r => by
    have := w520274 u hp (pow_add I _ _).le (Ideal.pow_le_self n.succ_ne_zero) (w533278 (ι.comp ξ) d k) (D' := 0)
      (fun r => ⟨zero_mem _, fun s => by simp⟩) (c ξ h) (fun i => by rw [w569396 dt]; simp) r
    rw [← pow_add, AddMonoidHom.zero_apply, add_zero, ← sub_sub] at this
    exact Ideal.pow_le_pow_right (by omega) this
  choose a ha using hf
  have st : ∀ n, ∃ ξ : R →+* W, (∀ r, x r - ι (ξ r) ∈ IsLocalRing.maximalIdeal A) ∧ ∀ i, x (t i) - ι (ξ (t i)) ∈ I ^ (n + 1) := fun n => by
    induction n with
    | zero => exact ⟨w545084, h0, fun i => (pow_one I).symm ▸ c w545084 h0 _⟩
    | succ n ih =>
      obtain ⟨ξ, h, k⟩ := ih
      obtain ⟨B, hB⟩ := ((isUnit_iff_isUnit_det (ξ.mapMatrix (of fun i j => d i (f j)))).2 (ξ.map_det (of fun i j => d i (f j)) ▸
        un _ (by_contra fun z =>
        (sub_add_cancel (x _) _ ▸ add_mem (h _) z : _ ∈ IsLocalRing.maximalIdeal A) w513829))).exists_right_inv
      have k' : ∀ i, x (t i) - ι (ξ (t i) + ∑ j, (a j - ξ (f j)) * B j i) ∈ I ^ (n + 1 + 1) := fun i => by
        have := neg_mem (sum_mem fun j (_ : j ∈ univ) => Ideal.mul_mem_right (ι (B j i)) _ (ty n ξ h k (f j)))
        have e : ∀ l, ∑ j, ι (ξ (d l (f j))) * ι (B j i) = if l = i then 1 else 0 := fun l => by
          simpa [mul_apply, one_apply, apply_ite ι] using congrArg ι (congrFun (congrFun hB l) i)
        simp only [sub_mul _ (∑ _, _), sum_sub_distrib, sum_mul, mul_assoc] at this
        rw [sum_comm] at this
        simpa [← mul_sum, e, ha, sub_sub] using this
      obtain ⟨w005195, h', e⟩ := w384715 _ fun i => l (Ideal.pow_le_self (Nat.succ_ne_zero _) (k' i))
      exact ⟨w005195, h', fun i => e i ▸ k' i⟩
  refine ⟨I, fg, l, fun n r => ?_⟩
  obtain ⟨ξ, h, k⟩ := st n
  exact ⟨ξ r, Ideal.pow_le_pow_right n.le_succ (sub_add_cancel (x r - ι (ξ r)) _ ▸ add_mem (Ideal.pow_le_pow_right (Nat.le_succ _)
    (ty n ξ h k r)) (sum_mem fun i _ => Ideal.mul_mem_right _ _ (k i)))⟩
omit u dt
theorem w632988 {f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}} (h : f.Etale) :
    ∃ s : Finset R, ∀ T : Subring R, ↑s ⊆ (T : Set R) → (∀ r : R, p * r ∈ T) → ∀ r, r ∈ T := by
  classical
  algebraize [f]
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (self := .trans (.trans (.of_surjective (Algebra.ofId ℤ (ZMod p)) (ZMod.ringHom_surjective _))
    inferInstance) (inferInstance : Algebra.FiniteType (MvPolynomial (Fin m) (ZMod p)) (R ⧸ Ideal.span {(p : R)})))
  choose g hg using Ideal.Quotient.mk_surjective (I := Ideal.span {(p : R)})
  refine ⟨s.image g, fun T l k r => ?_⟩
  obtain ⟨y, hy, e⟩ : Ideal.Quotient.mk _ r ∈ T.map (Ideal.Quotient.mk _) := Algebra.adjoin_le (S := subalgebraOfSubring (T.map _))
    (fun z m => Subring.mem_map.2 ⟨g z, l (mem_image_of_mem g m), hg z⟩) (hs.ge trivial)
  obtain ⟨b, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
  exact sub_sub_cancel y r ▸ sub_mem hy (e ▸ k b)
theorem w612098 (hp : p.Prime) (h4 : 4 < p) (c : IsAdicComplete (Ideal.span {(p : A)}) A) : ∃ q : ℕ → A,
    (∀ j, (j + 1).factorial • q j = p ^ j) ∧ (∀ j, q (j + 1) ∈ Ideal.span {(p : A)}) ∧
      ∀ k, ∀ᶠ j in Filter.atTop, q j ∈ Ideal.span {(p : A)} ^ k := by
  have : ∀ j : ℕ, ∃ q : A, (j + 1).factorial • q = p ^ j ∧ ∀ k, 4 * k + 1 ≤ 3 * j + 3 → q ∈ Ideal.span {(p : A)} ^ k := fun j => by
    have := Fact.mk hp
    obtain ⟨s, e⟩ := pow_padicValNat_dvd (p := p) (n := (j + 1).factorial)
    have l := (Nat.mul_le_mul_right _ (show 4 ≤ p - 1 by omega)).trans
      ((sub_one_mul_padicValNat_factorial (p := p) (j + 1)).trans_le (Nat.sub_le _ _))
    obtain ⟨a, b, x⟩ := Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 fun d : p ∣ s =>
      pow_succ_padicValNat_not_dvd (j + 1).factorial_ne_zero ((mul_dvd_mul_left _ d).trans e.symm.dvd))
    generalize padicValNat p _ = r at e l
    obtain ⟨y, hy⟩ := (Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self (p : A)))
      (-a)).exists_right_inv
    replace x := congrArg (Int.cast : ℤ → A) x
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ j by omega)
    refine ⟨p ^ j * (b * y), ?_, fun k h => Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega)
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) j))⟩
    rw [e, nsmul_eq_mul]
    push_cast at x ⊢
    linear_combination (p : A) ^ (r + j) * (hy + y * x)
  choose q a b using this
  exact ⟨q, a, fun j => pow_one (Ideal.span {(p : A)}) ▸ b _ 1 (by omega), fun k => Filter.eventually_atTop.2 ⟨2 * k, fun j h => b j k (by omega)⟩⟩
end

section
variable {N m : ℕ} {w : Fin N → Fin 3} {R : Type} [CommRing R] {A B : w427199 N R} {k : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ]
def w560912 (w : Fin N → Fin 3) (A : w427199 N R) : Prop := ∀ i j, w i < w j → A i j = 0
theorem w560912.mul (h : w560912 w A) (h' : w560912 w B) : w560912 w (A * B) := fun i j l => mul_apply.trans (sum_eq_zero fun c _ =>
  (lt_or_ge (w i) (w c)).elim (fun x => by rw [h i c x, zero_mul]) fun x => by rw [h' c j (x.trans_lt l), mul_zero])
theorem w560912.v308409 (h : w560912 w A) (e : B * A = 1) : w560912 w B := by
  let := invertibleOfLeftInverse A B e
  exact fun i j l => inv_eq_left_inv e ▸
    blockTriangular_inv_of_blockTriangular (b := fun i => OrderDual.toDual (w i)) (fun i j l => h i j l) l
theorem w560912.map {S : Type} [CommRing S] (h : w560912 w A) {f : R → S} (z : f 0 = 0) : w560912 w (A.map f) := fun i j l =>
  (congrArg f (h i j l)).trans z
def w683382 (e : κ ≃ {a // w a = k}) (A : w427199 N R) : Matrix κ κ R := A.submatrix (fun i => e i) fun i => e i
theorem w415553 (e : κ ≃ {a // w a = k}) (f : Fin N → R) (h : ∀ c, w c ≠ k → f c = 0) : ∑ c, f c = ∑ i, f (e i) :=
  (Fintype.sum_of_injective (fun i => (e i).1) (Subtype.val_injective.comp e.injective) _ _
    (fun c x => h c fun y => x ⟨e.symm ⟨c, y⟩, congrArg _ (e.apply_symm_apply _)⟩) fun _ => rfl).symm
theorem w687994 (e : κ ≃ {a // w a = k}) (h : w560912 w A) (h' : w560912 w B) : w683382 e (A * B) = w683382 e A * w683382 e B :=
  Matrix.ext fun i j => w415553 e (fun c => A (e i) c * B c (e j)) fun c x => x.lt_or_gt.elim
    (fun y => by rw [h' c _ (y.trans_eq (e j).2.symm), mul_zero])
    fun y => by rw [h _ c ((e i).2.trans_lt y), zero_mul]
theorem w051372 (e : κ ≃ {a // w a = k}) : w683382 e (1 : w427199 N R) = 1 := submatrix_one _ (Subtype.val_injective.comp e.injective)
theorem w935132 (e : κ ≃ {a // w a = k}) (h : w560912 w A) {z : w295602 N R} (z0 : ∀ c, w c < k → z c = 0) :
    w683382 e A *ᵥ (fun i => z (e i)) = fun i => (A *ᵥ z) (e i) :=
  _root_.funext fun i => (w415553 e (fun c => A (e i) c * z c) fun c x => x.lt_or_gt.elim
  (fun y => by rw [z0 c y, mul_zero]) fun y => by rw [h _ c ((e i).2.trans_lt y), zero_mul]).symm
def w420888 (w : Fin N → Fin 3) (h : w427199 N ℂ) : Prop := ∀ i j, w i ≤ w j → h i j = if i = j then 1 - ((w i : ℕ) : ℂ) else 0
theorem w420888.w392085 {h : w427199 N ℂ} (g : w420888 w h) : w560912 w h := fun i j l => (g i j l.le).trans (if_neg fun x => l.ne (congrArg w x))
theorem w420888.w683382 {h : w427199 N ℂ} (g : w420888 w h) (e : κ ≃ {a // w a = k}) : w683382 e h = (1 - ((k : ℕ) : ℂ)) • 1 := Matrix.ext fun i j =>
  (g _ _ ((e i).2.trans (e j).2.symm).le).trans (by simp [(e i).2, one_apply, Subtype.val_inj])
theorem w142278 {h h' G : w427199 N ℂ} (g : w420888 w h) (g' : w420888 w h') (e : G * h = h' * G) : w560912 w G := by
  suffices ∀ n i j, w i < w j → (w i : ℕ) + 3 ≤ w j + n → G i j = 0 from fun i j l => this 3 i j l (by omega)
  intro n
  induction n with
  | zero => exact fun i j _ x => by omega
  | succ n ih =>
    intro i j l x
    have := congrFun (congrFun e i) j
    rw [mul_apply, mul_apply, Fintype.sum_eq_single j fun c ne => (le_or_gt (w c) (w j)).elim
      (fun y => by rw [g c j y, if_neg ne, mul_zero]) fun y => by rw [ih i c (l.trans y) (by omega), zero_mul],
      Fintype.sum_eq_single i fun c ne => (le_or_gt (w i) (w c)).elim (fun y => by rw [g' i c y, if_neg ne.symm, zero_mul])
        fun y => by rw [ih c j (y.trans l) (by omega), mul_zero], g j j le_rfl, g' i i le_rfl, if_pos rfl, if_pos rfl, mul_comm] at this
    exact (mul_eq_mul_right_iff.1 this).resolve_left fun y => by
      have := Nat.cast_injective (sub_right_injective y); omega
theorem w056256 {A B B' : w427199 N ℂ} {f : ℂ[X]} (s : f.Separable) (h : aeval A f = 0)
    (e : ∀ b z, A *ᵥ z = b • z → f.eval b = 0 → B *ᵥ z = B' *ᵥ z) : B = B' := by
  have k : aeval (toLinAlgEquiv' A) f = 0 := by rw [aeval_algHom_apply, h, map_zero]
  refine toLin'.injective (LinearMap.ext fun z => (iSup_le (a := LinearMap.eqLocus (toLin' B) (toLin' B')) fun b z m => ?_)
    ((Module.End.isSemisimple_of_squarefree_aeval_eq_zero s.squarefree k).iSup_eigenspace_eq_top.ge trivial))
  by_cases z0 : z = 0
  · exact z0 ▸ zero_mem _
  exact e b z (Module.End.mem_eigenspace_iff.1 m) ((smul_eq_zero.1 ((Module.End.aeval_apply_of_hasEigenvector ⟨m, z0⟩).symm.trans
    (by rw [k]; rfl))).resolve_right z0)
theorem w344270 {A : Matrix κ κ ℂ} {z : κ → ℂ} {b : ℂ} (h : A *ᵥ z = b • z) (f : ℂ[X]) : aeval A f *ᵥ z = f.eval b • z := by
  induction f using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
  | add f g a b => simp [add_mulVec, add_smul, a, b]
  | monomial n a ih => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, eval_mul_X, smul_smul, mul_comm]
theorem w982358 {κ' : Type} [Fintype κ'] [DecidableEq κ'] {A : Matrix κ κ ℂ} {B : Matrix κ' κ' ℂ} {E : Matrix κ' κ ℂ}
    (h : E * A = B * E) (f : ℂ[X]) : E * aeval A f = aeval B f * E := by
  induction f using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add f g a b => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, b]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, Matrix.mul_assoc]

variable {p : ℕ} (v : w793557 p) {U U' : Matrix κ κ ℂ} {z : κ → ℂ} {a : ℂ}
def w779882 (U : Matrix κ κ ℂ) : Prop := ∀ i j, v.ν (U i j) ≤ 1
variable {v}
theorem w779882.mul (h : w779882 v U) (h' : w779882 v U') : w779882 v (U * U') := fun i j => sum_induction _ (fun x => v.ν x ≤ 1)
  (fun _ _ a b => (v.w173738 _ _).trans (max_le a b)) (by simp) fun c _ => (map_mul _ _ _).trans_le (mul_le_one₀ (h i c) (v.ν.nonneg _) (h' c j))
theorem w779882.v481252 (h : w779882 v U) {r : ℝ} (w575353 : 0 < r) (k : ∀ i, v.ν (z i) < r) (i : κ) : v.ν ((U *ᵥ z) i) < r :=
  sum_induction _ (fun x => v.ν x < r) (fun _ _ => w042047 v.w173738) (by simpa) fun c _ =>
    ((map_mul _ _ _).trans_le (mul_le_of_le_one_left (v.ν.nonneg _) (h i c))).trans_lt (k c)
theorem v418731 (v : w793557 p) (z0 : z ≠ 0) : ∃ (c : ℂ) (i : κ), (c • z) i = 1 ∧ ∀ j, v.ν ((c • z) j) ≤ 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 z0
  have : Nonempty κ := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => v.ν (z i)
  have := (v.ν.pos hj).trans_le (hi j)
  exact ⟨(z i)⁻¹, i, inv_mul_cancel₀ (v.ν.pos_iff.1 this), fun j => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j) this.le⟩
theorem w779882.w648953 (h : w779882 v U) (z0 : z ≠ 0) (e : U *ᵥ z = a • z) : v.ν a ≤ 1 := le_of_forall_gt fun r l => by
  obtain ⟨c, i, e1, k⟩ := v418731 v z0
  have := h.v481252 (one_pos.trans l) (fun j => (k j).trans_lt l) i
  rwa [mulVec_smul, e, smul_comm, Pi.smul_apply, e1, smul_eq_mul, mul_one] at this
theorem w779882.v791575 (h : w779882 v U) (h' : w779882 v U') (i : U' * U = 1) (z0 : z ≠ 0) (e : U *ᵥ z = a • z) : v.ν a = 1 := by
  have k : a • U' *ᵥ z = z := by rw [← mulVec_smul, ← e, mulVec_mulVec, i, one_mulVec]
  have a0 : a ≠ 0 := fun x => z0 (by rw [← k, x, zero_smul])
  exact (h.w648953 z0 e).antisymm ((inv_le_one₀ (v.ν.pos a0)).1 (map_inv₀ v.ν a ▸ h'.w648953 z0 ((eq_inv_smul_iff₀ a0).2 k)))
theorem w462018 (h : ∀ b z, z ≠ 0 → U *ᵥ z = b • z → 1 ≤ v.ν b) : 1 ≤ v.ν U.det := by
  rw [det_eq_prod_roots_charpoly]
  refine Multiset.prod_induction (fun x => 1 ≤ v.ν x) _ (fun _ _ a b => map_mul v.ν _ _ ▸ one_le_mul_of_one_le_of_one_le a b)
    v.ν.map_one.ge fun b m => ?_
  obtain ⟨z, z0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly U b).symm.trans (isRoot_of_mem_roots m))
  exact h b z z0 (by rw [sub_mulVec, sub_eq_zero] at e; rw [← e]; exact _root_.funext fun i => by simp [mulVec_diagonal])
end

end w581521.w851932
