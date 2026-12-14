import P.M35081

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w678882
open MvPowerSeries

theorem w910900 {B : Type} [CommRing B] {z : B} (h : IsAdicComplete (Ideal.span {z}) B) {p m : ℕ} (hp : p.Prime) (d : z ∣ p)
    (c : ¬ p ∣ m) : IsUnit (m : B) := by
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 c)).intCast (R := B)
  rw [Int.cast_natCast, Int.cast_natCast] at e
  exact isUnit_of_mul_isUnit_right (w329248 h (x := b * m) isUnit_one (by rw [← e, sub_add_cancel_right, dvd_neg]; exact d.mul_left a))
variable {p : ℕ} {e : Loc p}
theorem w180904 (wt : w460388) (c : e.W) : ¬ IsUnit c ↔ (p : e.W) ∣ c := by
  obtain ⟨-, h, q⟩ := (wt.2 p e).1
  rw [show (⟨e.ϖ.1, h⟩ : e.W) = p from Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm)] at q
  rw [← Ideal.mem_span_singleton, ← q]; rfl
theorem w413722 (wt : w460388) (c : e.W) (h : ¬ (p : e.W) ∣ c) : IsUnit c := not_not.1 (mt (w180904 wt c).1 h)
variable (r : w682062 e) {d j : ℕ} {y : r.O}
def w916375 (d : ℕ) : r.O := p * r.τ⁻¹.1 ^ d
theorem w664350 (d k : ℕ) : w916375 r (d + k) * r.τ.1 ^ k = w916375 r d := by
  rw [w916375, w916375, pow_add, mul_assoc, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
theorem up (d : ℕ) : w916375 r d * r.τ.1 ^ d = p := by rw [w916375, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
theorem w456816 (d : ℕ) : ∃ θ : w413510 1 (w413510 1 e.W) →+* r.O, (∀ s F, θ (C s + X 0 * F) = r.ι s + w916375 r d * θ F) ∧ r.A d = θ.range :=
  let ⟨θ, a, b, c⟩ := r.mem d; ⟨θ, fun s F => by rw [map_add, map_mul, b, ← a]; rfl, c⟩
theorem w595539 (d : ℕ) (s) : r.ι s ∈ r.A d := let ⟨_, a, b⟩ := w456816 r d; b ▸ ⟨_, (a s 0).trans (by simp)⟩
theorem w871664 (d : ℕ) : w916375 r d ∈ r.A d := let ⟨_, a, b⟩ := w456816 r d; b ▸ ⟨_, (a 0 1).trans (by simp)⟩
theorem w546603 (d k : ℕ) : r.τ.1 ^ k ∈ r.A d := pow_mem (r.w857491.2.2 ▸ w595539 r d _) k
theorem v651521 (h : y ∈ r.A d) : ∃ s, ∃ y' ∈ r.A d, y = r.ι s + w916375 r d * y' := by
  obtain ⟨θ, a, b⟩ := w456816 r d
  rw [b] at h ⊢
  obtain ⟨F, rfl⟩ := h
  obtain ⟨F', q⟩ := w686778 F
  exact ⟨_, _, ⟨F', rfl⟩, (congrArg θ q).trans (a _ _)⟩
theorem w501368 (T : Set r.O) (h : ∀ y ∈ T, ∃ s, ∃ y' ∈ T, y = r.ι s + w916375 r d * y') (m : y ∈ T) : y ∈ r.A d := by
  obtain ⟨θ, a, b⟩ := w456816 r d
  choose s n hn q using h
  let w733626 : T → T := fun y => ⟨n y y.2, hn y y.2⟩
  let F : T → w413510 1 (w413510 1 e.W) := fun y m => s _ (w733626^[m 0] y).2
  have cf : ∀ y k, coeff (Finsupp.single 0 k) (F y) = s _ (w733626^[k] y).2 := fun y k =>
    congrArg (fun k => s _ (w733626^[k] y).2) (Finsupp.single_eq_same (a := (0 : Fin 1)) (b := k))
  have w772004 : ∀ y, F y = C (s _ y.2) + X 0 * F (w733626 y) := fun y => MvPowerSeries.ext fun m => by
    rw [show m = Finsupp.single 0 (m 0) from Finsupp.unique_single m, cf]
    rcases m 0 with _ | k
    · simp
    · rw [shift, cf]; rfl
  exact b ▸ ⟨F ⟨y, m⟩, (sub_eq_zero.1 (w598952 r.w318654.1.2 (fun y : T => y.1 - θ (F y)) (fun y => ⟨r.τ⁻¹.1 ^ d, w733626 y, by
    have := q _ y.2
    rw [w772004 y, a]
    linear_combination (norm := (rw [w916375]; ring1)) this⟩) ⟨y, m⟩)).symm⟩
theorem mono : Monotone r.A := fun d d' l y => w501368 r (r.A d) fun y h => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨s, y', a, b⟩ := v651521 r h
  exact ⟨s, _, mul_mem (w546603 r d k) a, by rw [← mul_assoc, w664350, b]⟩
include r in
theorem v003294 (w603763 : w300258) (B : Type) [CommRing B] {z : B} (h : IsAdicComplete (Ideal.span {z}) B) (f : w413510 1 e.W →+* B) :
    ∃ g : w413510 1 (w413510 1 e.W) →+* B, ∀ s F, g (C s + X 0 * F) = f s + z * g F := by
  have a := w603763 p 1 e.W e.w836620 e.v.hp.1 r.w857491.1.1 r.w857491.1.2.1
  obtain ⟨g, ⟨b, c⟩, -⟩ := (w603763 p 1 _ r.φ₁ e.v.hp.1 a.2.2.1 (a.2.1 _ r.w857491.1)).2.2.2.2.1 B _ h f (fun _ => z)
    fun _ => Ideal.mem_span_singleton_self z
  exact ⟨g, fun s F => by rw [map_add, map_mul, c, ← b]; rfl⟩
theorem w160042 (w603763 : w300258) (h : y ∈ r.A 0) : ∃ s, y = r.ι s := by
  obtain ⟨θ, a, b⟩ := w456816 r 0
  obtain ⟨g, c⟩ := v003294 r w603763 _ (w603763 p 1 e.W e.w836620 e.v.hp.1 r.w857491.1.1 r.w857491.1.2.1).2.2.1.2 (RingHom.id _)
  obtain ⟨F, rfl⟩ := b.le h
  refine ⟨g F, sub_eq_zero.1 (w598952 r.w318654.1.2 (fun F => θ F - r.ι (g F)) (fun F => ?_) F)⟩
  obtain ⟨F', q⟩ := w686778 F
  exact ⟨1, F', by rw [q, a, c, map_add, map_mul, map_natCast, w916375, RingHom.id_apply]; ring⟩
theorem w929975 (d : ℕ) : IsAdicComplete (Ideal.span {(⟨w916375 r d, w871664 r d⟩ : r.A d)}) (r.A d) where
  haus' x h := Subtype.ext (v750018 r.w318654.1.2 fun n => (pow_dvd_pow_of_dvd (Dvd.intro _ rfl : (p : r.O) ∣ w916375 r d) n).trans (by
    simpa using map_dvd (r.A d).subtype ((w057660 n x 0).1 (h n))))
  toIsPrecomplete := by
    obtain ⟨θ, -, a, b⟩ := r.mem d
    letI := (θ.codRestrict (r.A d) fun F => b.ge ⟨F, rfl⟩).toAlgebra
    have sj : Function.Surjective (Algebra.linearMap (w413510 1 (w413510 1 e.W)) (r.A d)) := fun y => (b.le y.2).imp fun _ => Subtype.ext
    have := (IsPrecomplete.map_algebraMap_iff (S := r.A d)).2 ((AdicCompletion.of_surjective_iff (M := r.A d)
      (I := Ideal.span (Set.range (X : _ → w413510 1 (w413510 1 e.W))))).1 fun x => by
        obtain ⟨x, rfl⟩ := AdicCompletion.map_surjective _ sj x
        obtain ⟨x, rfl⟩ := AdicCompletion.of_surjective _ _ x
        exact ⟨_, rfl⟩)
    rwa [Set.range_unique, Ideal.map_span, Set.image_singleton, show algebraMap _ (r.A d) (X default) = ⟨w916375 r d, w871664 r d⟩ from
      Subtype.ext a] at this
theorem w619113 (h : ¬ (p : r.O) ∣ y) : IsUnit y := by
  obtain ⟨z, i, a, b⟩ := r.w318654.2.2.1.exists_inv (mt Ideal.mem_span_singleton.1 h)
  exact isUnit_of_mul_isUnit_right (w329248 r.w318654.1.2 (x := z * y) isUnit_one (by
    rw [← b, sub_add_cancel_left, dvd_neg]; exact Ideal.mem_span_singleton.1 a))
theorem v885041 (h : IsUnit y) : ¬ (p : r.O) ∣ y := fun d =>
  r.w318654.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton.2 d) h)
theorem v236714 (h : y ≠ 0) : ∃ a v, y = (p : r.O) ^ a * v ∧ ¬ (p : r.O) ∣ v :=
  ⟨_, FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd (by_contra fun n => h (v750018 r.w318654.1.2 (FiniteMultiplicity.not_iff_forall.1 n)))⟩
theorem v675756 (h : y ≠ 0) : IsRegular y := let ⟨a, _, b, c⟩ := v236714 r h; b ▸ (r.w318654.1.1.pow a).mul (w619113 r c).isRegular
theorem v202846 : IsDomain r.O :=
  have : Nontrivial r.O := ⟨1, 0, fun q => v885041 r isUnit_one (q ▸ dvd_zero _)⟩
  have : NoZeroDivisors r.O := ⟨fun {a b} q => or_iff_not_imp_left.2 fun n => (v675756 r n).left (q.trans (mul_zero a).symm)⟩
  NoZeroDivisors.to_isDomain _
theorem w750784 : CharZero r.O := charZero_of_inj_zero fun n q => by_contra fun n0 => by
  have := v202846 r
  obtain ⟨k, m, c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p e.v.hp.1.ne_one
  rw [Nat.cast_mul, Nat.cast_pow] at q
  exact ((r.w318654.1.1.pow k).mul (w910900 r.w318654.1.2 e.v.hp.1 dvd_rfl c).isRegular).ne_zero q
theorem v798554 (y : r.O) : ∃ j s, (p : r.O) ∣ r.τ.1 ^ j * y - r.ι s := by
  obtain ⟨j, f, q⟩ := IsLocalization.Away.surj (PowerSeries.X : PowerSeries (IsLocalRing.ResidueField e.W)) (r.ρ y)
  exact ⟨j, (r.res.2.2.2 _).1 ⟨f, q.symm.trans (by
    rw [map_mul, map_pow, r.res.2.2.1, ← HahnSeries.ofPowerSeries_X, mul_comm]; rfl)⟩⟩
theorem v609327 {s z} (h : r.ι s = p * z) : ∃ s', z = r.ι s' := by
  obtain ⟨s', rfl⟩ := r.w318654.2.2.2 s ⟨z, h⟩
  exact ⟨s', (r.w318654.1.1.left (by simpa only [map_mul, map_natCast] using h)).symm⟩
theorem v482476 {v : w413510 1 e.W} (h : IsUnit v) (m : y ∈ r.A d) : ∃ w : (r.A d)ˣ, w.1.1 = r.ι v + w916375 r d * y :=
  (w329248 (w929975 r d) (x := ⟨_, add_mem (w595539 r d v) (mul_mem (w871664 r d) m)⟩) (h.map (r.ι.codRestrict _ (w595539 r d)))
    ⟨⟨y, m⟩, Subtype.ext (add_sub_cancel_left _ _)⟩).imp fun _ => congrArg Subtype.val
theorem w627670 (wt : w460388) (m : y ∈ r.A d) (h : ¬ (p : r.O) ∣ y) : ∃ i, ∃ w : (r.A (d + i))ˣ, y = r.τ.1 ^ i * w.1.1 := by
  obtain ⟨s, z, a, rfl⟩ := v651521 r m
  obtain ⟨i, v, s', u, rfl⟩ := w008650 (w413722 wt) (s := s) fun q => h (dvd_add (by simpa only [map_natCast] using map_dvd r.ι q)
    ((Dvd.intro _ rfl : (p : r.O) ∣ w916375 r d).mul_right z))
  obtain ⟨w, q⟩ := v482476 r u (add_mem (mul_mem (w546603 r (d + i) d) (w595539 r _ s')) (mono r le_self_add a))
  refine ⟨i, w, ?_⟩
  rw [q, map_natCast, map_add, map_mul, map_mul, map_pow, map_natCast, ← r.w857491.2.2, ← up r d, ← w664350 r d i]
  ring
def v714144 (B : ℕ → Subring r.O) (m : Monotone B) (t : ∀ d, r.A d ≤ B d) : Subring r.O where
  carrier := {y | ∃ d j, r.τ.1 ^ j * y ∈ B d}
  mul_mem' := fun ⟨d, j, a⟩ ⟨d', j', b⟩ => ⟨d + d', j + j', by
    rw [pow_add, mul_mul_mul_comm]; exact mul_mem (m le_self_add a) (m le_add_self b)⟩
  one_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun {x y} ⟨d, j, a⟩ ⟨d', j', b⟩ => ⟨d + d', j + j', by
    rw [show r.τ.1 ^ (j + j') * (x + y) = r.τ.1 ^ j' * (r.τ.1 ^ j * x) + r.τ.1 ^ j * (r.τ.1 ^ j' * y) by ring]
    exact add_mem (mul_mem (t _ (w546603 r _ _)) (m le_self_add a)) (mul_mem (t _ (w546603 r _ _)) (m le_add_self b))⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨d, j, a⟩ => ⟨d, j, by rw [mul_neg]; exact neg_mem a⟩
def w617383 : Subring r.O := v714144 r r.A (mono r) fun _ => le_rfl
theorem w294170 (a : ℕ) (h : (p : r.O) ^ a * y ∈ w617383 r) : y ∈ w617383 r := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    obtain ⟨d, j, h⟩ := h
    obtain ⟨s, z, m, q⟩ := v651521 r h
    obtain ⟨s', t⟩ := v609327 r (s := s) (z := r.τ.1 ^ j * (p ^ a * y) - r.τ⁻¹.1 ^ d * z) (by
      linear_combination (norm := (rw [w916375]; ring1)) -q)
    refine ih ⟨d, d + j, ?_⟩
    rw [pow_add, mul_assoc, sub_eq_iff_eq_add.1 t, mul_add, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    exact add_mem (mul_mem (w546603 r d d) (w595539 r d _)) m
theorem w932212 (wt : w460388) (m : y ∈ w617383 r) (h : IsUnit y) : ∃ w ∈ w617383 r, w * y = 1 := by
  obtain ⟨d, j, m⟩ := m
  obtain ⟨i, w, q⟩ := w627670 r wt m (v885041 r ((r.τ.isUnit.pow j).mul h))
  obtain ⟨z, t⟩ := h.exists_left_inv
  have : w⁻¹.1.1 * w.1.1 = 1 := congrArg Subtype.val w.inv_mul
  exact ⟨z, ⟨d + i, i, (show r.τ.1 ^ i * z = r.τ.1 ^ j * w⁻¹.1.1 by
    linear_combination -(z * w⁻¹.1.1) * q + r.τ.1 ^ j * w⁻¹.1.1 * t - r.τ.1 ^ i * z * this) ▸ mul_mem (w546603 r _ j) w⁻¹.1.2⟩, t⟩
theorem v279909 (k : ℕ) (y : r.O) : ∃ y₀ ∈ w617383 r, ∃ w, y = y₀ + p ^ k * w := by
  induction k with
  | zero => exact ⟨0, zero_mem _, y, by simp⟩
  | succ k ih =>
    obtain ⟨y₀, m, w, rfl⟩ := ih
    obtain ⟨j, s, z, q⟩ := v798554 r w
    refine ⟨y₀ + p ^ k * (w - w916375 r j * z), add_mem m (mul_mem (pow_mem (natCast_mem _ p) k) ⟨0, j, ?_⟩), r.τ⁻¹.1 ^ j * z, by
      rw [w916375]; ring⟩
    exact (show r.τ.1 ^ j * (w - w916375 r j * z) = r.ι s by linear_combination q - z * up r j) ▸ w595539 r 0 s
theorem w629876 {α β : r.O} (a : α ∈ w617383 r) (b : β ∈ w617383 r ⊔ Subring.closure {y}) (q : y = α + p * β) : y ∈ w617383 r := by
  obtain ⟨d₀, j, a⟩ := a
  let B : ℕ → Subring r.O := fun d => r.A d ⊔ Subring.closure {r.τ.1 ^ j * y}
  have w734432 : Monotone B := fun _ _ l => sup_le_sup_right (mono r l) _
  have w158012 : ∀ d, r.A d ≤ B d := fun _ => le_sup_left
  have w201393 : ∀ d, r.τ.1 ^ j * y ∈ B d := fun _ => le_sup_right (α := Subring r.O) (Subring.subset_closure rfl)
  obtain ⟨d₁, J, b⟩ := (sup_le (c := v714144 r B w734432 w158012) (fun _ ⟨d, i, h⟩ => ⟨d, i, w158012 d h⟩)
    (Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨0, j, w201393 0⟩))) b
  generalize hd : d₀ + d₁ + J = d
  let Z : Subring r.O := {
    carrier := {x | ∃ a ∈ r.A d, ∃ z ∈ B d, x = a + w916375 r d * z}
    mul_mem' := by
      rintro _ _ ⟨a, m, z, n, rfl⟩ ⟨a', m', z', n', rfl⟩
      exact ⟨_, mul_mem m m', _, add_mem (add_mem (mul_mem (w158012 d m) n') (mul_mem n (w158012 d m')))
        (mul_mem (w158012 d (w871664 r d)) (mul_mem n n')), by ring⟩
    one_mem' := ⟨1, one_mem _, 0, zero_mem _, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a, m, z, n, rfl⟩ ⟨a', m', z', n', rfl⟩
      exact ⟨_, add_mem m m', _, add_mem n n', by ring⟩
    zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    neg_mem' := by
      rintro _ ⟨a, m, z, n, rfl⟩
      exact ⟨_, neg_mem m, _, neg_mem n, by ring⟩ }
  have le : B d ≤ Z := sup_le (fun x m => ⟨x, m, 0, zero_mem _, by simp⟩) (Subring.closure_le.2 (Set.singleton_subset_iff.2
    ⟨_, mono r (by omega) a, _, mul_mem (w158012 d (w546603 r d (d₀ + d₁ + j))) (w734432 (by omega) b), by
      have := up r d
      rw [← hd] at this ⊢
      linear_combination r.τ.1 ^ j * q - r.τ.1 ^ j * β * this⟩))
  refine ⟨d, j, w501368 r (B d) (fun x m => ?_) (w201393 d)⟩
  obtain ⟨a, k, z, n, rfl⟩ := le m
  obtain ⟨s, a', m', rfl⟩ := v651521 r k
  exact ⟨s, _, add_mem (w158012 d m') n, by ring⟩

end w581521.w380013.w678882
