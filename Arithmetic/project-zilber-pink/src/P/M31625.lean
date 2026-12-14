import P.M35171
import P.M21107

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w300739
open Matrix w581521.L w581521.E.w590302 Finset
open w692049 (w277309 w962158 v080436)
open E (v734540)
open w209888 (w732326 w490593 w827376 v657442)
open w608183 (w682678 w476069 w872068 w733344 w858857)
open w608183.Ab (w399875)
open A (w791763 w051035 w550453 w312257 v142819 w815327)
open w172155 (w488112 w726870 w596272 w615437)
section
variable {n l : ℕ} [Fact l.Prime] {u x : w872068 n l} {α β : w476069 n} {q M : ℕ}
variable (n l) in
def w216463 : Subgroup (w872068 n l) := (v142819 n l).toSubmonoid.units
theorem w219224 : x ∈ w216463 n l ↔ ‖x.1‖ ≤ 1 ∧ ‖x⁻¹.1‖ ≤ 1 := Submonoid.mem_units_iff _ x
def w496364 (u : w872068 n l) : Prop := ‖u.1‖ ≤ l ^ n ∧ ‖u⁻¹.1‖ ≤ l ^ n
theorem w305471 (h : ‖x.1 - 1‖ < 1) : x ∈ w216463 n l := let ⟨_, a, b, c⟩ := w244725 h; w219224.2 ⟨b, Units.inv_eq_of_mul_eq_one_right a ▸ c⟩
theorem w985953 (h : w496364 u) {X : w427199 n ℚ_[l]} {r : ℝ} (e : ‖X‖ ≤ ‖(l : ℚ_[l])‖ ^ (2 * n) * r) : ‖u⁻¹.1 * X * u.1‖ ≤ r := by
  refine (norm_mul_le_of_le (norm_mul_le_of_le h.2 e) h.1).trans_eq ?_
  rw [Padic.norm_p, inv_pow, mul_right_comm, ← pow_add, ← two_mul, mul_inv_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))]
theorem w391923 (h : w496364 u) (d : l ^ (2 * n + 1) ∣ M) (e : ‖x.1 - 1‖ ≤ ‖(M : ℚ_[l])‖) : u⁻¹ * x * u ∈ w216463 n l := w305471 (by
  have := (w985953 h ((e.trans (w726870 d)).trans_eq (pow_succ _ _))).trans_lt v385814
  rwa [mul_sub, sub_mul, mul_one, Units.inv_mul] at this)
theorem v324100 {y : w872068 n l} (h : x ∈ w216463 n l) {r : ℝ} (e : ‖(x * y).1‖ ≤ r) : ‖y.1‖ ≤ r := by simpa using (w110838 (w219224.1 h).2 _).trans e
theorem w193343 {y : w872068 n l} (h : x ∈ w216463 n l) {r : ℝ} (e : ‖(y * x).1‖ ≤ r) : ‖y.1‖ ≤ r := by
  have := (w962180 (w219224.1 h).2 _).trans e
  rwa [← Units.val_mul, mul_inv_cancel_right] at this
theorem w449934 (c : ℕ) (X : w427199 n ℚ) : ‖(v734540 ((c : ℚ) • X) : w427199 n ℚ_[l])‖ = ‖(c : ℚ_[l])‖ * ‖(v734540 X : w427199 n ℚ_[l])‖ := by
  rw [← norm_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]; exact congrArg _ (map_nsmul (v083616 ℚ_[l]) _ _)
theorem w401602 (α : w476069 n) (X : w427199 n ℚ) : v734540 (α⁻¹.1 * X * α.1) = (w733344 l α)⁻¹.1 * v734540 X * (w733344 l α).1 :=
  (map_mul (v083616 ℚ_[l]) (α⁻¹.1 * X) α.1).trans (congrArg (· * (w733344 l α).1) (map_mul (v083616 ℚ_[l]) α⁻¹.1 X))
theorem w770535 {A : w427199 n ℤ} (e : (q : ℚ) • (α.1 - 1) = (M : ℚ) • w277309 A) (d : ¬ l ∣ q) : ‖(w733344 l α).1 - 1‖ ≤ ‖(M : ℚ_[l])‖ := by
  have := w449934 (l := l) q (α.1 - 1)
  rw [e, w449934, w172155.w873529 d, one_mul] at this
  rw [show (w733344 l α).1 - 1 = v734540 (α.1 - 1) from ((map_sub (v083616 ℚ_[l]) _ _).trans (congrArg _ (map_one _))).symm, ← this]
  exact mul_le_of_le_one_right (norm_nonneg _) (w488112 A)
theorem w466916 (h : w962158 q α.1) (d : ¬ l ∣ q) : w733344 l α ∈ w216463 n l := by
  obtain ⟨-, -, A, B, a, b⟩ := h
  have a' := w488112 (l := l) A
  have b' := w488112 (l := l) B
  rw [← coe_units_inv] at b
  simp only [a, b, w449934, w172155.w873529 d, one_mul] at a' b'
  exact w219224.2 ⟨a', b'⟩
theorem w478365 (h : w962158 q α.1) (h' : w962158 M β.1) : w962158 (q * M) (α * β).1 := by
  obtain ⟨p, -, A, B, a, b⟩ := h
  obtain ⟨p', -, A', B', a', b'⟩ := h'
  have z : ∀ A B : w427199 n ℤ, w277309 (A * B) = w277309 A * w277309 B := map_mul (v930430 ℚ)
  exact ⟨Nat.mul_pos p p', (α * β).det_ne_zero, A * A', B' * B, by rw [z, a, a', smul_mul_smul_comm, Nat.cast_mul, Units.val_mul],
    by rw [z, b, b', smul_mul_smul_comm, Nat.cast_mul, Units.val_mul, Matrix.mul_inv_rev, mul_comm]⟩
theorem w379001 {X : w427199 n ℚ} (h : ∀ l : w682678, ‖(v734540 X : w427199 n ℚ_[l])‖ ≤ 1) : ∃ A, w277309 A = X :=
  ⟨of fun i j => (X i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun p a =>
    haveI := Fact.mk a; a.coprime_iff_not_dvd.1 (w608183.w123324.w993876 ((w968726 zero_le_one).1 (h ⟨p, a⟩) i j)))⟩
theorem w204920 {p : ℕ} {w : ℕ → w473129 n} {W W' : w427199 n ℚ_[l]} (h : w119390 p w W) (h' : w119390 p w W') (pp : p.Prime) (w042049 : 3 < p) (ne : l ≠ p) : W = W' :=
  eq_of_forall_dist_le fun ε e => by
    obtain ⟨j, hj⟩ := (v952861 (l := l) 1 e).exists
    have lv := w172155.w043570 pp w042049 fun d : p ∣ l ^ j => ne ((Nat.prime_dvd_prime_iff_eq pp Fact.out).1 (pp.dvd_of_dvd_pow d)).symm
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right _ _ (v734540 (w277309 (w (3 * l ^ j)).1))]
    exact ((w312257 ((w791763 (norm_nonneg _)).1 (h _ lv)) ((w791763 (norm_nonneg _)).1 (h' _ lv))).trans (w726870 (dvd_mul_left _ _))).trans
      (by rw [mul_one] at hj; exact hj.le)
end
theorem w073250 {l : w682678} {T : Finset w682678} (h : l ∉ T) (k : ℕ) : (∏ a ∈ T, a.1 ^ k).Coprime l :=
  Nat.Coprime.prod_left fun a m => ((Nat.coprime_primes a.2 l.2).2 fun e => h (Subtype.ext e ▸ m)).pow_left k
variable {n : ℕ} (𝒢 : Submonoid (w476069 n)) (u : ∀ l : w682678, w872068 n l) (T : Finset w682678)
theorem v569708 (h : ∀ l ∈ T, w496364 (u l) ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, (u l)⁻¹ * w733344 l α ∈ w216463 n l ∧
      ∀ l' : w682678, l' ≠ l → w733344 l' α ∈ w216463 n l' ∧ ‖(w733344 l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) :
    ∃ g ∈ 𝒢, ∀ l, (l ∈ T → (u l)⁻¹ * w733344 l g ∈ w216463 n l) ∧ (l ∉ T → w733344 l g ∈ w216463 n l) := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨1, one_mem _, fun l => ⟨by simp, fun _ => by rw [map_one]; exact one_mem _⟩⟩
  | cons l T m i =>
    obtain ⟨g, g1, g2⟩ := i fun a b => h a (mem_cons_of_mem b)
    obtain ⟨α, a1, a2, a3⟩ := (h l (mem_cons_self _ _)).2 _ (prod_pos fun a _ => pow_pos a.2.pos _) (w073250 m (2 * n + 1))
    refine ⟨α * g, mul_mem a1 g1, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩ <;> rw [map_mul]
    · rcases mem_cons.1 b with rfl | c
      · rw [← mul_assoc]; exact mul_mem a2 ((g2 a).2 m)
      · simpa [mul_assoc] using mul_mem (w391923 (h a b).1 (dvd_prod_of_mem (fun a : w682678 => a.1 ^ (2 * n + 1)) c) (a3 a fun e => m (e ▸ c)).2) ((g2 a).1 c)
    · rw [mem_cons, not_or] at b
      exact mul_mem (a3 a b.1).1 ((g2 a).2 b.2)
theorem v896483 (h : ∀ l ∈ T, ∃ s ∈ 𝒢, ¬ ‖((u l)⁻¹ * w733344 l s * u l).1‖ ≤ 1 ∧ ∀ a ∈ T, a ≠ l → (u a)⁻¹ * w733344 a s * u a ∈ w216463 n a) (J : Finset w682678) :
    J ⊆ T → ∃ t ∈ 𝒢, ∀ l ∈ T, (l ∉ J → (u l)⁻¹ * w733344 l t * u l ∈ w216463 n l) ∧ (l ∈ J → ¬ ‖((u l)⁻¹ * w733344 l t * u l).1‖ ≤ 1) := by
  induction J using Finset.cons_induction with
  | empty => exact fun _ => ⟨1, one_mem _, fun l _ => ⟨by simp, by simp⟩⟩
  | cons l J m i =>
    intro e
    obtain ⟨t, t1, t2⟩ := i ((subset_cons m).trans e)
    obtain ⟨s, s1, s2, w624511⟩ := h l (e (mem_cons_self _ _))
    refine ⟨s * t, mul_mem s1 t1, fun a b => ?_⟩
    rw [show (u a)⁻¹ * w733344 a (s * t) * u a = (u a)⁻¹ * w733344 a s * u a * ((u a)⁻¹ * w733344 a t * u a) by simp [mul_assoc], mem_cons, not_or]
    refine ⟨fun c => mul_mem (w624511 a b c.1) ((t2 a b).1 c.2), ?_⟩
    rintro (rfl | c) k
    · exact s2 (w193343 ((t2 a b).1 m) k)
    · exact (t2 a b).2 c (v324100 (w624511 a b fun e => m (e ▸ c)) k)
end w581521.w248003.w300739
