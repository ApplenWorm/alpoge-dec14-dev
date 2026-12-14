import P.M67491
set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w524098
open Matrix Complex Filter Topology w581521.L w172291 w925456
def w599178 : Subalgebra ℚ (ℕ → ℚ) where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∀ m, ∃ z : ℤ, d * x m = z}
  mul_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * d', mul_pos a a', fun m => by
    obtain ⟨z, h⟩ := b m; obtain ⟨z', h'⟩ := b' m
    exact ⟨z * z', by push_cast; rw [← h, ← h', Pi.mul_apply]; ring⟩⟩
  add_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * d', mul_pos a a', fun m => by
    obtain ⟨z, h⟩ := b m; obtain ⟨z', h'⟩ := b' m
    exact ⟨d' * z + d * z', by push_cast; rw [← h, ← h', Pi.add_apply]; ring⟩⟩
  algebraMap_mem' := fun q => ⟨q.den, q.den_pos, fun _ => ⟨q.num, q.den_mul_eq_num⟩⟩
def w685173 : Ideal w599178 where
  carrier := {x | ∀ M : ℕ, 0 < M → ∀ᶠ m in atTop, ∃ z : ℤ, x.1 m = M * z}
  add_mem' := fun a b M h => ((a M h).and (b M h)).mono fun _ ⟨⟨z, u⟩, z', v⟩ =>
    ⟨z + z', (congrArg₂ (· + ·) u v).trans (by push_cast; ring)⟩
  zero_mem' := fun _ _ => .of_forall fun _ => ⟨0, by simp⟩
  smul_mem' := fun ⟨c, d, d0, hc⟩ x a M h => (a (M * d) (mul_pos h d0)).mono fun m ⟨z, u⟩ => by
    obtain ⟨w, v⟩ := hc m
    exact ⟨w * z, (congrArg (c m * ·) u).trans (by push_cast; rw [← v]; ring)⟩
abbrev v204123 := w599178 ⧸ w685173
abbrev mk : w599178 →+* v204123 := Ideal.Quotient.mk w685173
def ev (m : ℕ) : w599178 →+* ℚ := (Pi.evalRingHom _ m).comp w599178.val.toRingHom
def w662402 : (ℕ → ℤ) →+* w599178 := ((Int.castRingHom ℚ).compLeft ℕ).codRestrict w599178 fun x => ⟨1, one_pos, fun m => ⟨x m, by simp⟩⟩
def w744206 (N m : ℕ) : (ℕ → ℤ) →+* ZMod N := (Int.castRingHom _).comp (Pi.evalRingHom _ m)
def w399938 : (ℕ → ℤ) →+* v204123 := mk.comp w662402
abbrev w277309 {n : ℕ} (R : Type) [CommRing R] : w427199 n ℤ →+* w427199 n R := (Int.castRingHom R).mapMatrix
def w527848 {n : ℕ} (B : ℕ → w427199 n ℤ) : w427199 n (ℕ → ℤ) := of fun i j m => B m i j
variable {n : ℕ} {D : w063846} {e : w427199 D.n ℝ} {π : w427199 D.n ℚ}
theorem ext {A B : w427199 n w599178} (h : ∀ m, (ev m).mapMatrix A = (ev m).mapMatrix B) : A = B :=
  Matrix.ext fun i j => Subtype.ext (funext fun m => congrFun₂ (h m) i j)
theorem w683227 (B : ℕ → w427199 n ℤ) (m) : (ev m).mapMatrix (w662402.mapMatrix (w527848 B)) = w277309 ℚ (B m) := rfl
theorem w877267 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : w427199 n ℤ) : f.mapMatrix (w277309 R A) = w277309 S A :=
  Matrix.ext fun _ _ => map_intCast f _
theorem w271445 {x y} (h : w399938 x = w399938 y) {N} (w314287 : 0 < N) : ∀ᶠ m in atTop, w744206 N m x = w744206 N m y :=
  (Ideal.Quotient.eq.1 h N w314287).mono fun m ⟨z, u⟩ => ((ZMod.intCast_eq_intCast_iff_dvd_sub (y m) (x m) N).2 ⟨z, by
    have : (x m : ℚ) - y m = N * z := u
    exact_mod_cast this⟩).symm
theorem w630743 {A B : w427199 n (ℕ → ℤ)} (h : w399938.mapMatrix A = w399938.mapMatrix B) {N} (w314287 : 0 < N) :
    ∀ᶠ m in atTop, (w744206 N m).mapMatrix A = (w744206 N m).mapMatrix B := by
  simp only [← Matrix.ext_iff, eventually_all] at h ⊢
  exact fun i j => w271445 (h i j) w314287
theorem w545402 {N : ℕ} {A B : w427199 n ℤ} : w217210 N A B ↔ w277309 (ZMod N) A = w277309 (ZMod N) B :=
  (forall₂_congr fun i j => ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).symm.trans eq_comm)).trans Matrix.ext_iff
theorem w912113 {N N' : ℕ} (h : N ∣ N') : D.w499190 N' ≤ D.w499190 N := Subgroup.closure_mono fun _ a =>
  ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩
theorem w751940 {N : ℕ} {β} (h : β ∈ D.w499190 N) : w277309 (ZMod N) β.1 = 1 := (w545402.1 (((w229411 D N).1 β).1 h).2).trans (map_one _)
theorem w305471 {A B : w427199 D.n w599178} (h : ∀ N, 0 < N → 3 ∣ N → ∀ᶠ m in atTop, ∃ β ∈ D.w499190 N,
    (ev m).mapMatrix A = w430843 β * (ev m).mapMatrix B) : mk.mapMatrix A = mk.mapMatrix B := Matrix.ext fun i j =>
  Ideal.Quotient.eq.2 fun M M0 => by
    choose d d0 z hz using fun k => (B k j).2
    refine (h (3 * M * ∏ k, d k) (mul_pos (mul_pos three_pos M0) (Finset.prod_pos fun k _ => d0 k))
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mono fun m ⟨β, b, c⟩ => ?_
    choose t ht using (((w229411 D _).1 β).1 b).2 i
    choose s hs using fun k => Finset.dvd_prod_of_mem d (Finset.mem_univ k)
    refine ⟨∑ k, 3 * s k * t k * z k m, ?_⟩
    show ((ev m).mapMatrix A - (ev m).mapMatrix B) i j = _
    rw [c, ← sub_one_mul, show w430843 β - 1 = w277309 ℚ (β.1 - 1) by rw [map_sub, map_one]; rfl, mul_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    show (((β.1 - 1) i k : ℤ) : ℚ) * (B k j).1 m = _
    rw [ht, hs k, ← hz]; push_cast; ring
theorem w575314 {A : w427199 D.n w599178} (h : ∀ m, w954675 D.L ((ev m).mapMatrix A)) : w954675 D.L A := fun x => ext fun m => by
  rw [map_mul, map_mul, w600122, w600122, ← w101144, h m]
theorem w685149 (el : w159209) (κ : ℕ → w473129 D.n) (h : ∀ m, κ m ∈ D.w499190 3) : N.v298013 D (w662402.mapMatrix (w527848 fun m => (κ m).1)) :=
  ⟨isUnit_det_of_right_inverse (B := w662402.mapMatrix (w527848 fun m => (κ m)⁻¹.1)) (ext fun m => by
    rw [map_mul, map_one, w683227, w683227, ← map_mul, Units.mul_inv, map_one]), w575314 fun m => (w198575 el ((el D).2.2.1 _ (h m))).2⟩

theorem w391106 (f670928 : w612598) (w720830 : w348088) (el : w159209) (fx : w719271) (w731930 : w523965) (w485162 : F.w814132) (w059456 : F.w406020) (h : w071842 e π) {V} (t : D.v970510 V D.y₀)
    (s : D.v460018 V D.y₀ = D.X) (w510753 : ∀ v, π *ᵥ v ∈ V) {ν} (T : w534253 D e ν) (a : ℕ → ℕ) (a0 : ∀ m, 0 < a m ∧ 3 ∣ a m)
    (a1 : ∀ N, 0 < N → ∀ᶠ m in atTop, N ∣ a m) : ∃ u, N.v298013 D u ∧ u * (1 - w246276 v204123 π) = 1 - w246276 v204123 π ∧ ∀ g, w872068 D g →
      ∀ A : w427199 D.n w599178, (∀ m, (ev m).mapMatrix A = ν (a m) g) → mk.mapMatrix A * u = u * w246276 v204123 g := by
  have h0 : ∀ g, w872068 D g → ∃ A : w427199 D.n w599178, ∀ m, (ev m).mapMatrix A = ν (a m) g := fun g k => by
    choose β _ b using fun m => (T.mem 3 g k).2 (a m) (a0 m).1 dvd_rfl (a0 m).2
    exact ⟨w662402.mapMatrix (w527848 fun m => (β m).1) * w246276 w599178 (ν 3 g), fun m => by rw [map_mul, b, w310194]; rfl⟩
  choose! R hR using h0
  obtain ⟨c, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (w059456 D).2.2 ⊤ D.y₀ ⟨t.1.1, fun _ _ _ _ => trivial, w889875⟩⟩
  obtain ⟨e', i, -, w382967, -⟩ := f670928 D
  rw [← w980100.w939099 w720830 h.w140793 i] at w382967
  have w656176 : ∀ {g g'}, w872068 D g → w872068 D g' → w872068 D (g * g') := fun a b => ((el D).2.1 _ a).2.2.1 _ b
  have mu : ∀ g g', w872068 D g → w872068 D g' → mk.mapMatrix (R (g * g')) = mk.mapMatrix (R g) * mk.mapMatrix (R g') := fun g g' k k' => by
    rw [← map_mul]
    refine w305471 fun N w314287 w447294 => ?_
    obtain ⟨N', w277002, w747348, w583709⟩ := T.mul N g g' w314287 w447294 k k'
    refine (a1 N' w277002).mono fun m d => ?_
    obtain ⟨β, c1, c2⟩ := w583709 _ (a0 m).1 d
    obtain ⟨β₁, w915672, w905775⟩ := (T.mem N _ (w656176 k k')).2 _ (a0 m).1 w447294 (w747348.trans d)
    obtain ⟨β₂, w383179, w550517⟩ := (T.mem N _ k).2 _ (a0 m).1 w447294 (w747348.trans d)
    refine ⟨β₁ * β * β₂⁻¹, mul_mem (mul_mem w915672 c1) (inv_mem w383179), ?_⟩
    rw [map_mul, hR _ (w656176 k k'), hR _ k, hR _ k', w905775, c2, w550517, ← mul_assoc (w430843 (_ * _)), ← mul_assoc (w430843 (_ * _)),
      show w430843 (β₁ * β * β₂⁻¹) * w430843 β₂ = w430843 β₁ * w430843 β from (w283727 _ _).symm.trans (by rw [inv_mul_cancel_right, w283727]; rfl)]
    simp only [mul_assoc]
  have cp : ∀ (z : w427199 D.n ℚ) (A : w427199 D.n w599178), (∀ m, (ev m).mapMatrix A * z = z * (ev m).mapMatrix A) →
      mk.mapMatrix A * w246276 v204123 z = w246276 v204123 z * mk.mapMatrix A := fun z A k => by
    rw [← w310194 mk, ← map_mul, ← map_mul]
    exact congrArg _ (ext fun m => by rw [map_mul, map_mul, w310194]; exact k m)
  have w067778 : w823596 (w246276 v204123 π) := h.ce.map (algebraMap ℚ v204123)
  have G : ∀ g, w872068 D g → w246276 v204123 g * w246276 v204123 π = w246276 v204123 π * w246276 v204123 g := fun g k => by rw [← map_mul, h.w067924 el k, map_mul]
  have G' : ∀ g, w872068 D g → mk.mapMatrix (R g) * w246276 v204123 π = w246276 v204123 π * mk.mapMatrix (R g) := fun g k =>
    cp _ _ fun m => by rw [hR g k]; exact h.w067924 el (T.mem _ g k).1
  obtain ⟨u, u1, -, w991243, u4⟩ := w534697 (p := w246276 v204123 π) el w731930 fx t s h.ce (fun x => Submodule.subset_span ⟨_, w510753 x, rfl⟩) cm
    self_mem_nhdsWithin rfl G _ (h.v253188 f670928 w720830 w485162) (fun g => mk.mapMatrix (R g)) fun g k _ => ⟨⟨by
      choose β w747348 w583709 using fun m => (T.int _ (a0 m).1 (a0 m).2 1 (one_mem _)).1
      have g1 := (el D).2.2.1 1 (one_mem _)
      have := (w599469 mk (w685149 el β w747348)).1
      rw [← show R (w430843 1) = w662402.mapMatrix (w527848 fun m => (β m).1) from ext fun m => (hR _ g1 m).trans (w583709 m), show w430843 (1 : w473129 D.n) = g * g⁻¹ from
        w533388.trans (mul_nonsing_inv _ (w198575 el k).1).symm, mu _ _ k ((el D).2.1 g k).1, det_mul] at this
      exact isUnit_of_mul_isUnit_left this, (w174673 _ _).2 fun j => congrArg _ (w575314 (fun m => by
        rw [hR g k]; exact (w198575 el (T.mem _ g k).1).2) _)⟩, G' g k, fun g' k' _ _ => by rw [mu g g' k k'], fun q hq f => by
      obtain ⟨δ, η, d1, d2, d3, w485701, w531433⟩ := T.w282760 g q hq k f
      choose κ w456038 β w475049 w303567 using fun m => w531433 _ (a0 m).1 (a0 m).2
      have w617143 := w599469 mk (w685149 el κ w456038)
      have w020316 := cp π (w662402.mapMatrix (w527848 fun m => (κ m).1)) fun m => h.w067924 el ((el D).2.2.1 _ (w456038 m))
      have w209388 := fun l : ℝ →ₗ[ℚ] ℚ => cp (e.map l) (w662402.mapMatrix (w527848 fun m => (κ m).1)) fun m => (w942569 l _).symm.trans
        ((congrArg (·.map l) (w382967 _ ((el D).2.1 _ ((el D).2.2.1 _ (w456038 m))).2.1)).trans (w682389 l _))
      have w574720 := w305471 (A := R g * w662402.mapMatrix (w527848 fun m => (κ m).1)) (B := w662402.mapMatrix (w527848 fun m => (κ m).1) * w246276 w599178 δ)
        fun N w314287 _ => (a1 N w314287).mono fun m d => ⟨β m, w912113 d (w475049 m), by
          rw [map_mul, map_mul, hR g k, w303567, w310194, w683227, mul_assoc, show w430843 (κ m)⁻¹ * w277309 ℚ (κ m).1 = 1 from (w619373 _).2,
            mul_one, show w430843 (β m * κ m) = w430843 (β m) * w277309 ℚ (κ m).1 from w283727 _ _, mul_assoc]; rfl⟩
      rw [map_mul, map_mul, w310194] at w574720
      generalize mk.mapMatrix (w662402.mapMatrix (w527848 fun m => (κ m).1)) = w at w617143 w020316 w209388 w574720
      refine ⟨?_, fun x b => ?_⟩
      · rintro _ ⟨l, rfl⟩
        have t1 : (e * w343542 δ).trace = (e * w343542 g).trace := ofReal_injective (by
          have := congrArg (fun M => (M * η⁻¹).trace) w485701
          simp only [mul_nonsing_inv_cancel_right _ _ d2.1] at this
          rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ d2.1] at this
          exact (AddMonoidHom.map_trace ofRealHom _).trans (this.trans (AddMonoidHom.map_trace ofRealHom _).symm))
        show (w246276 v204123 (e.map l) * _).trace = algebraMap ℚ v204123 (e.map l * π * g).trace
        rw [← mul_nonsing_inv_cancel_right w (w246276 v204123 (e.map l) * _) w617143.1, mul_assoc _ _ w, mul_assoc _ _ w, ← w020316, ← mul_assoc _ w, w574720,
          mul_assoc w, ← mul_assoc _ w, ← w209388, trace_mul_comm, mul_assoc w, nonsing_inv_mul_cancel_left _ _ w617143.1, ← map_mul, ← map_mul,
          h.w067924 el d1, mul_assoc, w116290, w932100, ← mul_assoc e, h.f670928, ← t1, ← h.f670928, mul_assoc, ← w932100, ← w116290, h.f670928]
        exact (AddMonoidHom.map_trace (algebraMap ℚ v204123) _).symm
      · obtain ⟨x', c⟩ := h.v510590 f670928 w720830 el b d1 d2 d3 w485701
        exact ⟨_, w056596.conj w067778 w617143 w020316 (by rw [map_mul, mul_assoc, G δ d1]) (by rw [mul_assoc, G' g k]) (by
          rw [mul_assoc, w574720, map_mul, ← mul_assoc, ← w020316, mul_assoc]) (w083278 v204123 c)⟩⟩
  refine ⟨u, u1, w991243, fun g k A hA => ?_⟩
  obtain rfl : A = R g := ext fun m => (hA m).trans (hR g k m).symm
  have v1 := congrArg (w246276 v204123) (h.v062926 k)
  have v2 := congrArg mk.mapMatrix (ext (A := R g * w246276 w599178 (1 - π)) (B := w246276 w599178 (1 - π)) fun m => by
    rw [map_mul, w310194, hR g k]; exact h.v062926 (T.mem _ g k).1)
  rw [map_mul, w310194] at v2
  rw [map_mul] at v1
  rw [map_sub, map_one] at v1 v2
  rw [← mul_one (_ * u), ← mul_one (u * _), ← add_sub_cancel (w246276 v204123 π) 1, add_sub_assoc', add_sub_assoc, mul_add, mul_add,
    u4 g k self_mem_nhdsWithin, mul_assoc _ u (1 - _), w991243, v2, mul_assoc u _ (1 - _), v1, w991243]

end w581521.w240050.w524098
