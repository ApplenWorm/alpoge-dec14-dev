import P.M96394
import P.M94213

set_option autoImplicit false
noncomputable section
namespace w810138.w292825
open Matrix Complex w810138.w047994
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open w810138.w645496 (v511044 w792351 w914779 w033072 v212767)

theorem w979102 (A B : v460876 g ℤ) : v886128 (A + B) = v886128 A + v886128 B := by ext i j; simp [v886128]
theorem w087381 (A B : v460876 g ℤ) : v886128 (A - B) = v886128 A - v886128 B := by ext i j; simp [v886128]
theorem w260688 (n : ℤ) (A : v460876 g ℤ) : v886128 (n • A) = (n : ℚ) • v886128 A := by
  ext i j; simp only [v886128, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem w229953 (A B : v460876 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem w461544 (A B : v460876 g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem w646576 {𝔩 : Lie g} {A : v460876 g ℚ} (h : A ∈ 𝔩) : toR A ∈ w398963 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem w163262 (A : v460876 g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, Matrix.trace]
theorem w409909 (A : v460876 g ℤ) : (v886128 A).trace = (A.trace : ℤ) := by simp [v886128, Matrix.trace]
theorem w714013 (N : ℕ) (A : v460876 g ℤ) : (w293067 N A).trace = (A.trace : ℤ) := by simp [w293067, Matrix.trace]
theorem w905870 {τ : w300491 g} {Y : v460876 g ℝ} : Y ∈ v034485 τ ↔ w040329 τ * Y + Y * w040329 τ = 0 := Iff.rfl

theorem w697189 (l1 : v804937) (w924829 : w311857) (w497427 : w973823) (w285968 : w129794) (w811016 : w753698) {𝔥 𝔩 : Lie g} {τ : w300491 g}
    (a : w033072 𝔥 τ) (hl : v212767 𝔩 τ) {C : v460876 g ℚ} (hC : C ∈ 𝔥) (o : ∀ Y ∈ 𝔩, (C * Y).trace = 0) :
    w040329 τ * toR C = toR C * w040329 τ := by
  have w153466 := ((l1 g).1 τ a.1.1).1
  have am := ((w285968 g).2.2.2.2 τ a.1.1).1
  have w747348 : ∀ Z ∈ w398963 𝔥, Z * toR C - toR C * Z ∈ w398963 (v804134 τ) := fun Z w512847 => by
    induction w512847 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have := w646576 (a.2 A hA C hC)
      rwa [w461544, w229953, w229953] at this
    | zero => simp
    | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
    | smul c x _ hx => convert Submodule.smul_mem _ c hx using 1; rw [smul_sub, smul_mul_assoc, mul_smul_comm]
  have w583709 : w040329 τ * toR C - toR C * w040329 τ ∈ w398963 𝔩 := by
    refine (((w497427 g _ τ ((w811016 g τ).2.1 _ am).1).2.2.2.1 𝔩 hl.1.1).1.1 hl.2.2.ge) ⟨w747348 _ a.1.2.2, w905870.2 ?_⟩
    rw [mul_sub, sub_mul, ← mul_assoc, mul_assoc (toR C), w153466]; noncomm_ring
  have o' : ∀ Z ∈ w398963 𝔩, (toR C * Z).trace = 0 := fun Z w512847 => by
    induction w512847 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact (congrArg Matrix.trace (w229953 C A)).symm.trans (by rw [w163262, o A hA, Rat.cast_zero])
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  refine sub_eq_zero.1 ((w924829 g 𝔩 τ hl.1.1).2.1 _ w583709 fun Z w512847 => ?_)
  induction w512847 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := o' _ (hl.1.1.2.2 A hA)
    rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm (toR C * toR A), ← mul_assoc] at this
    rw [sub_mul, trace_sub, ← neg_sub, neg_eq_zero]
    exact this
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

theorem w747918 {D N : ℕ} (h : 0 < D) {A B : v460876 g ℤ} (c : w217070 (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    w217070 N A B := fun i j => by
  have := c i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (by positivity) this

theorem w390461 (l1 : v804937) (w285968 : w129794) (w924829 : w311857) (w497427 : w973823) (w811016 : w753698) (c0 : v458626) (g2 : v511044) (w731638 : w792351)
    (w002667 : w914779) {σ : ℂ ≃+* ℂ} {τ : w300491 g} {u : ℕ → v460876 g ℤ} (mk : w180751 σ τ τ u)
    (h4 : w217070 4 (u 4) 1 ∨ w217070 4 (u 4) (-1)) {𝔥 : Lie g} (a : w033072 𝔥 τ) : v743419 u 𝔥 𝔥 := by
  intro N w314287 A hA
  obtain ⟨𝔩, hl⟩ := (w002667 g τ mk.src).2.2.1
  have le : 𝔩 ≤ 𝔥 := hl.2.1.trans (((w285968 g).2.2.2.2 τ mk.src).2 𝔥 a.1.2.2)
  obtain ⟨D, w109557, hD⟩ := (w924829 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨B, hB, o⟩ := hD A
  have p : 0 < D * N := by positivity
  have w164545 : v886128 ((D : ℤ) • A - B) = (D : ℚ) • v886128 A - v886128 B := by rw [w087381, w260688, Int.cast_natCast]
  have w922812 : v886128 ((D : ℤ) • A - B) ∈ 𝔥 := w164545 ▸ sub_mem (𝔥.smul_mem _ hA) (le hB)
  have w591178 : w217070 (D * N) _ _ := g2 g σ τ u mk h4 _ p ((D : ℤ) • A - B) (by
    have := w697189 l1 w924829 w497427 w285968 w811016 a hl w922812 (w164545 ▸ o)
    rw [neg_mul, mul_neg]; exact congrArg Neg.neg this)
  obtain ⟨B', hB', w010438⟩ := (w731638 g σ τ u _ mk p).2 𝔩 hl B hB
  replace w010438 : w217070 (D * N) _ _ := w010438
  have c1 : w217070 (D * N) ((D : ℤ) • (u (D * N) * A)) ((B' + ((D : ℤ) • A - B)) * u (D * N)) := by
    rw [w343131] at w010438 w591178 ⊢
    rw [add_mul, map_add, ← w010438, ← w591178, ← map_add, ← mul_add, add_sub_cancel, mul_smul_comm]
  obtain ⟨u', -, hu⟩ := (c0 g σ τ τ u mk).1
  have c2 : ∀ i j, (D : ℤ) ∣ (B' + ((D : ℤ) • A - B)) i j := fun i j => by
    have e := w904567 (w696348 _ (B' + ((D : ℤ) • A - B))) (hu _ p).2.1
    rw [← mul_assoc] at e
    have := w628060 (Dvd.intro N rfl) (w944662 (w904567 c1 (w696348 _ (u' (D * N)))) e) i j
    rw [mul_one, smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact (dvd_sub_right (Dvd.intro _ rfl)).1 this
  choose E hE using c2
  have w038366 : B' + ((D : ℤ) • A - B) = (D : ℤ) • Matrix.of E := by ext i j; exact hE i j
  refine ⟨Matrix.of E, ?_, ?_⟩
  · have m : v886128 (B' + ((D : ℤ) • A - B)) ∈ 𝔥 := w979102 B' _ ▸ add_mem (le hB') w922812
    rw [w038366, w260688] at m
    have := 𝔥.smul_mem ((D : ℤ) : ℚ)⁻¹ m
    rwa [inv_smul_smul₀ (by positivity)] at this
  · rw [w038366, smul_mul_assoc] at c1
    have co := mk.w555095 N (D * N) p (Dvd.intro_left D rfl)
    exact w944662 (w904567 co (w696348 _ A))
      (w944662 (w747918 w109557 c1) (w904567 (w696348 _ _) (w828437 co)))

theorem w345557 {𝔥 : Lie g} {D : ℕ} {v : w662671 g ℤ} (p : v547096 𝔥 D v) (A : v460876 g ℤ) {Y : v460876 g ℤ} (h : v886128 Y ∈ 𝔥) :
    (v987712 v A * Y).trace = D * (A * Y).trace := by
  have := (p.2 A).2 _ h
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, ← w231131, ← w231131, w409909, w409909, sub_eq_zero,
    smul_eq_mul] at this
  exact_mod_cast this.symm
theorem w845297 {N : ℕ} (v : w662671 g ℤ) {A B : v460876 g ℤ} (h : w217070 N A B) : w217070 N (v987712 v A) (v987712 v B) := fun i j => by
  simp only [v987712, Matrix.sub_apply, Matrix.of_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun q _ => mul_sub (v _ q) _ _ ▸ (h q.1 q.2).mul_left _

theorem w227750 {u u' : ℕ → v460876 g ℤ} (w555095 : ∀ N N', 0 < N' → N ∣ N' → w217070 N (u N) (u N'))
    (inv : ∀ N, 0 < N → w217070 N (u' N * u N) 1 ∧ w217070 N (u N * u' N) 1) {𝔥 w643958 : Lie g} (k : v743419 u 𝔥 w643958)
    (k' : v743419 u' w643958 𝔥) {D : ℕ} {v v' : w662671 g ℤ} (p : v547096 𝔥 D v) (p' : v547096 w643958 D v') {N : ℕ} (w314287 : 0 < N)
    {A B : v460876 g ℤ} (h : w217070 N (u N * A) (B * u N)) : w217070 N (u N * v987712 v A) (v987712 v' B * u N) := by
  have q : 0 < D * N := Nat.mul_pos p.1 w314287
  have d : N ∣ D * N := Dvd.intro_left D rfl
  have co := w555095 N _ q d
  obtain ⟨w674330, w399631⟩ := inv _ q
  obtain ⟨E, hE, w879939⟩ := k _ q (v987712 v A) (p.2 A).1
  have w475049 := k' _ q
  generalize u (D * N) = U at *
  generalize u' (D * N) = U' at *
  have w010438 : w217070 N (U * A * U') B := by
    have a := w343131.1 h
    have b := w343131.1 (w628060 d w399631)
    rw [w343131] at co ⊢
    simp only [map_mul, map_one] at *
    rw [co] at a
    rw [a, mul_assoc, b, mul_one]
  have mZ : v886128 (E - v987712 v' (U * A * U')) ∈ w643958 := w087381 E _ ▸ sub_mem hE (p'.2 _).1
  have w519884 : w217070 N E (v987712 v' (U * A * U')) := fun i j => by
    obtain ⟨Y', hY', w234395⟩ := w475049 _ (p'.2 (single j i 1)).1
    have t1 := w345557 p' (single j i 1) mZ
    have t2 := w345557 p' (U * A * U') (p'.2 (single j i 1)).1
    have w823203 := w345557 p A hY'
    generalize v987712 v' (single j i 1) = Y at *
    have w748634 : ((D * N : ℕ) : ℤ) ∣ (Y * (E - v987712 v' (U * A * U'))).trace := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, trace_mul_comm, sub_mul, trace_sub, t2]
      have s : ∀ X : v460876 g ℤ, (((U * X * U' * Y).trace : ℤ) : ZMod (D * N)) = ((X * Y').trace : ℤ) := fun X => by
        rw [← w714013, ← w714013, mul_assoc, mul_assoc, map_mul, trace_mul_comm, map_mul, w343131.1 w234395, mul_assoc,
          map_mul, mul_assoc, ← map_mul _ U', w343131.1 w674330, map_one, mul_one, map_mul]
      have s2 : (((E * Y).trace : ℤ) : ZMod (D * N)) = ((U * v987712 v A * U' * Y).trace : ℤ) := by
        rw [← w714013, ← w714013, map_mul _ _ Y, map_mul _ _ Y, map_mul _ _ U', w343131.1 w879939, map_mul, mul_assoc _ (w293067 _ U),
          ← map_mul _ U, w343131.1 w399631, map_one, mul_one]
      rw [Int.cast_sub, Int.cast_mul, s2, s, s, w823203, Int.cast_mul, sub_self]
    rw [t1, trace_single_mul, one_smul, Nat.cast_mul] at w748634
    exact Int.dvd_of_mul_dvd_mul_left (by have := p.1; positivity) w748634
  exact w944662 (w904567 co (w696348 _ _)) (w944662 (w628060 d w879939)
    (w904567 (w944662 w519884 (w845297 v' w010438)) (w828437 co)))

theorem w072120 (l1 : v804937) (w285968 : w129794) (w924829 : w311857) (w497427 : w973823) (w811016 : w753698) (c0 : v458626) (g2 : v511044) (w731638 : w792351)
    (w002667 : w914779) {σ : ℂ ≃+* ℂ} {τ : w300491 g} {u : ℕ → v460876 g ℤ} (mk : w180751 σ τ τ u)
    (h4 : w217070 4 (u 4) 1 ∨ w217070 4 (u 4) (-1)) {𝔥 : Lie g} (a : w033072 𝔥 τ) {D : ℕ} {v : w662671 g ℤ} (p : v547096 𝔥 D v)
    {N : ℕ} (w314287 : 0 < N) {A B : v460876 g ℤ} (h : w217070 N (u N * A) (B * u N)) :
    w217070 N (u N * v987712 v A) (v987712 v B * u N) := by
  obtain ⟨u', mk', hu⟩ := (c0 g σ τ τ u mk).1
  refine w227750 mk.w555095 (fun N h => ⟨(hu N h).1, (hu N h).2.1⟩)
    (w390461 l1 w285968 w924829 w497427 w811016 c0 g2 w731638 w002667 mk h4 a)
    (w390461 l1 w285968 w924829 w497427 w811016 c0 g2 w731638 w002667 mk' (h4.imp (fun h => ?_) fun h => ?_) a) p p w314287 h
  all_goals
    have e := w343131.1 (hu 4 (by norm_num)).1
    rw [w343131] at h ⊢
    rw [map_mul, h] at e
    simpa [neg_eq_iff_eq_neg] using e

end w810138.w292825
