import P.M42459
import P.M14437
import P.M15561
import P.M52004
import P.M29784
import P.M62452
import P.M66285
set_option autoImplicit false

namespace w249175.P.w789025
open w123946 Matrix
open w242173.K (w529675)
variable {n k : Type} [Fintype n] [DecidableEq n] [Field k] {r : ℕ} {e : ℚ → k} {θ : w811617 n → k} (h : w702885 r e θ)
theorem w182631 (b : w529675 n 4) : 4 • w837989 b ∈ w829584 n := w938414.w454351 (by norm_num) b
theorem v918797 : w837989 (0 : w529675 n 4) = 0 := by ext <;> simp [w837989]
theorem v356608 (x : w811617 n) : w419095 0 x = 0 := by simp [w419095]
include h
theorem ev {s t : ℚ} (z : ℤ) (q : s = t + 2 * z) : e s = e t := by rw [q, h.add, w136695.w289849 h, mul_one]
theorem w590779 (t : ℚ) : IsOfFinOrder (e t) := isOfFinOrder_iff_pow_eq_one.2 ⟨2 * t.den, Nat.mul_pos two_pos t.den_pos, by
  rw [← zpow_natCast, ← (w938414.w662204 h _ t).1, ← w136695.w289849 h t.num, Int.cast_natCast, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, Nat.cast_two]⟩
theorem shift {c : w811617 n} (m : 4 • c ∈ w829584 n) (a : w811617 n) (b : w529675 n 4) :
    w972854 4 e θ (a + c) b = e ((4 • c).1 ⬝ᵥ (4 • c).2 + w419095 (4 • a) (4 • c) + 2 * w419095 (w837989 b) (4 • c)) * w972854 4 e θ a b := by
  unfold w972854
  rw [smul_add, add_right_comm (4 • a), h.w443008 _ _ m, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  refine congrArg (fun t => e t * θ (4 • a + w837989 b)) ?_
  simp only [w136695.w584172, map_add, LinearMap.add_apply]
  ring
theorem w938532 {a : w811617 n} {N : ℕ} (u : N • a ∈ w829584 n) (m : ℕ) : w972854 4 e θ ((m + N) • a) = w972854 4 e θ (m • a) := funext fun b => by
  obtain ⟨z, hz⟩ := w938414.w361309 (w938414.v509008.1 u).1 (w938414.v509008.1 u).2
  obtain ⟨y, hy⟩ := w938414.w622947 (w182631 b) u
  have w := w136695.w403633 a a
  have q : (4 • N • a).1 ⬝ᵥ (4 • N • a).2 + w419095 (4 • m • a) (4 • N • a) + 2 * w419095 (w837989 b) (4 • N • a) = 0 + 2 * (8 * z + y : ℤ) := by
    simp only [w136695.w584172, map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul] at hz hy ⊢
    push_cast
    linear_combination 16 * hz + 2 * hy + 8 * m * N * w
  rw [add_smul, shift h (nsmul_mem u 4), ev h _ q, w136695.w265309 h, one_mul]
theorem v089970 {g : k → k} (w656176 : ∀ x y, g (x * y) = g x * g y) {N : ℕ} {U : w811617 n →ₗ[ℚ] w811617 n} (A : w239205.w140551 e θ g (32 * N) U)
    (f : ∀ a, 32 • a ∈ w829584 n → U a - a ∈ w829584 n) {a : w811617 n} (u : N • a ∈ w829584 n) : g ∘ w972854 4 e θ a = w972854 4 e θ (U a) := funext fun b => by
  have pb : (32 * N) • w837989 b ∈ w829584 n := w938414.up (Dvd.dvd.mul_right (by norm_num) N) (w182631 b)
  have pa : (32 * N) • 4 • a ∈ w829584 n := by
    rw [smul_comm]
    exact nsmul_mem (w938414.up (dvd_mul_left N 32) u) 4
  have pc : (32 * N) • (4 • a + w837989 b) ∈ w829584 n := by
    rw [smul_add]
    exact add_mem pa pb
  obtain ⟨l, m, q⟩ : ∃ l ∈ w829584 n, U (w837989 b) = w837989 b + 8 • l :=
    ⟨_, f ((8 : ℚ)⁻¹ • w837989 b) (by rw [show 32 • (8 : ℚ)⁻¹ • w837989 b = 4 • w837989 b by module]; exact w182631 b), by rw [map_smul]; module⟩
  obtain ⟨z, hz⟩ := w938414.w361309 (w938414.v509008.1 m).1 (w938414.v509008.1 m).2
  obtain ⟨y, hy⟩ := w938414.w622947 (w182631 b) m
  have w := w136695.w403633 l (U a)
  rw [Function.comp_apply]
  unfold w972854
  rw [w656176, (A.2 _ pb).2 _ pa, (A.2 _ pc).1, map_add U, map_nsmul U, q, ← add_assoc (4 • U a), h.w443008 _ _ (nsmul_mem m 8), ← mul_assoc, ← h.add]
  refine congrArg (· * θ (4 • U a + w837989 b)) (ev h (32 * z + y) ?_)
  · simp only [w136695.w584172, map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul] at hy ⊢
    push_cast
    linear_combination 64 * hz + 2 * hy + 32 * w
theorem w532367 [CharZero k] {i : w529675 n 4} (i0 : i ≠ 0) : ∑ j : w529675 n 4, e (2 * w419095 (w837989 i) (4 • w837989 j)) = 0 := by
  obtain ⟨j, q⟩ : ∃ j : w529675 n 4, e (2 * w419095 (w837989 i) (4 • w837989 j)) ≠ 1 := by
    by_contra! q
    have d := fun x => v580090 (w837989 i).1 (w837989 i).2 x (f := fun c y => ((c y : ℕ) : ℚ) / (4 : ℕ)) fun _ _ => rfl
    refine i0 (Prod.ext (funext fun x => not_not.1 fun m => w755921 h.add h.one m ?_) (funext fun x => not_not.1 fun m => w755921 h.add h.one m ?_))
    · exact (congrArg e ((d x).1.trans (w020806 _)).symm).trans (q (0, Pi.single x 1))
    · have a : e (-((i.2 x : ℕ) / 2)) = 1 := (congrArg e ((d x).2.trans (congrArg Neg.neg (w020806 _))).symm).trans (q (Pi.single x 1, 0))
      rw [← mul_one (e _), ← a, ← h.add, add_neg_cancel, w136695.w265309 h, a]
  refine w151132 (χ := fun j : w529675 n 4 => e (2 * w419095 (w837989 i) (4 • w837989 j))) (fun a b => ?_) q
  have m : w837989 (a + b) - (w837989 a + w837989 b) ∈ w829584 n := w938414.v509008.2 ⟨fun x => w905775 (a.1 x) (b.1 x), fun x => w905775 (a.2 x) (b.2 x)⟩
  obtain ⟨y, hy⟩ := w938414.w622947 (w182631 i) m
  refine (ev h y ?_).trans (h.add _ _)
  · simp only [w136695.w584172, map_add, map_sub, map_nsmul, LinearMap.smul_apply] at hy ⊢
    linear_combination 2 * hy
end w249175.P.w789025

open w249175.P.w789025 w123946 Matrix in
theorem w249175.P.w296462 (w715738 : w249175.w188430) : w249175.w828721 := by
  intro g e W c ε θ w457948 k lv
  have c0 : c ≠ 0 := fun z => w457948.sg.w937067 (m := 4) (by decide) (by norm_num) (v382633 0) (funext fun b => by rw [w357067.w173335.w038077 w457948, z, zero_mul]; rfl)
  have h : w702885 2 ε θ := w702885.v074346 e.injective (RingHom.id _) c0 (by simpa only [w457948.ex, ← w457948.w456816] using w603196 w457948.sg two_ne_zero)
  refine ⟨⟨(w715738 g e W c ε θ w457948).1, fun a => ?_, fun s a b => ?_, 0, _, fun j => w837989 ((Fintype.equivFin (w242173.K.w529675 (Fin g) 4)).symm j), Fintype.card_pos,
    by convert v811181 g, fun a i => ⟨a + (4 : ℚ)⁻¹ • w837989 i, _, w590779 h (w419095 (w837989 i) (4 • a)), ?_⟩, fun a => ?_⟩, fun s N U a _ A f u => v089970 h (map_mul s) A f u⟩
  · obtain ⟨N, n, u⟩ := w663529.w876982 a
    exact w789025.fin n (w938532 h u)
  · obtain ⟨N, n, u⟩ := w663529.w876982 a
    obtain ⟨M, m, v⟩ := w663529.w876982 b
    obtain ⟨U, A, f, -⟩ := lv s (N * M) (mul_ne_zero n m)
    refine ⟨U.toAddMonoidHom, fun x y => v089970 h (map_mul s) A f ?_⟩
    rw [smul_add, smul_comm _ x, smul_comm _ y]
    exact add_mem (zsmul_mem (w938414.up (dvd_mul_right N M) u) x) (zsmul_mem (w938414.up (dvd_mul_left M N) v) y)
  · unfold w972854
    rw [v918797, show 4 • (a + (4 : ℚ)⁻¹ • w837989 i) = 4 • a + w837989 i by module, add_zero, v356608, w136695.w265309 h, one_mul]
  · generalize (Fintype.equivFin (w242173.K.w529675 (Fin g) 4)).symm = E
    have key : ∀ i, ∑ j, ε (-((4 • w837989 (E j)).1 ⬝ᵥ (4 • w837989 (E j)).2 + w419095 (4 • a) (4 • w837989 (E j)))) * w972854 4 ε θ (a + w837989 (E j)) i =
        (∑ j : w242173.K.w529675 (Fin g) 4, ε (2 * w419095 (w837989 i) (4 • w837989 j))) * w972854 4 ε θ a i := fun i =>
      (Finset.sum_congr rfl fun j _ => by rw [shift h (w182631 _), ← mul_assoc, ← h.add, neg_add_cancel_left]).trans
        ((E.sum_comp fun j => ε (2 * w419095 (w837989 i) (4 • w837989 j)) * w972854 4 ε θ a i).trans (Finset.sum_mul _ _ _).symm)
    refine ⟨_, fun j => w590779 h _, (key 0).trans ?_, fun i n => (key i).trans (by rw [w532367 h n, zero_mul])⟩
    simp only [v918797, v356608, mul_zero, w136695.w265309 h, Finset.sum_const, Finset.card_univ, nsmul_one]
