import P.M29731
import P.M26734

set_option autoImplicit false
noncomputable section
namespace w581521.w725849
open Matrix w581521.w380013 w581521.w380013.w559729
open w692049 (w555103)
variable {n l p N : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {g g' u G' Γ : w427199 n A} {Z x : w295602 n A}
variable (H μ) in
def w779923 (g : w427199 n A) : w427199 n A := of fun i j => if H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ then g i j else 0
variable (H μ) in
def w265480 (g : w427199 n A) : Prop := ∀ i j, H.wt i ⬝ᵥ μ ≠ H.wt j ⬝ᵥ μ → g i j = 0
theorem w422725 : w925180 H (-μ) g ↔ ∀ i j, H.wt j ⬝ᵥ μ < H.wt i ⬝ᵥ μ → g i j = 0 := by simp only [w925180, dotProduct_neg, neg_lt_neg_iff]
theorem w156803 (a : w925180 H (-μ) g) (b : w925180 H (-μ) g') : w779923 H μ (g * g') = w779923 H μ g * w779923 H μ g' := by
  ext i j
  rw [w422725] at a b
  simp only [w779923, of_apply, Matrix.mul_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun m _ => ?_
    rcases lt_trichotomy (H.wt m ⬝ᵥ μ) (H.wt i ⬝ᵥ μ) with c | c | c
    · simp [a i m c]
    · rw [if_pos c.symm, if_pos (c.trans h)]
    · simp [b m j (h ▸ c)]
  · exact (Finset.sum_eq_zero fun m _ => by
      split_ifs with c d
      exacts [absurd (c.trans d) h, mul_zero _, zero_mul _, zero_mul _]).symm
theorem w265480.eq (a : w265480 H μ g) : w779923 H μ g = g := Matrix.ext fun i j => by
  rw [w779923, of_apply]; split_ifs with h
  exacts [rfl, (a i j h).symm]
theorem w265480.lo (a : w265480 H μ g) : w925180 H (-μ) g := w422725.2 fun i j h => a i j h.ne'
theorem w619240 : w265480 H μ (w779923 H μ g) := fun _ _ h => if_neg h
theorem w448640 (d : Fin n → A) : w265480 H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h (e ▸ rfl)
theorem w896025 : w779923 H μ (g.map φ) = (w779923 H μ g).map φ := Matrix.ext fun i j => by simp [w779923, apply_ite φ]
theorem w211088 : w265480 H μ g ↔ ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ w476069.w095070 ⊤ μ := forall₂_congr fun i j =>
  not_imp_comm.trans (imp_congr_right fun _ => by
    rw [← sub_eq_zero, ← sub_dotProduct]; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)
theorem w265480.w237790 (a : w265480 H μ g) : Commute g (w237790 p H μ A) := Matrix.ext fun i j => by
  rw [w380013.w237790, mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
  · rw [c]
  · rw [a i j c, mul_zero, mul_zero]
theorem w809078 {s : ℕ} (h : ∀ i, x i ≠ 0 → H.wt i ⬝ᵥ μ + s = 1) : (w237790 p H μ A ^ N) *ᵥ x = (p : A) ^ (s * N) • x := funext fun i => by
  rw [w237790, diagonal_pow, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, pow_mul]
  by_cases c : x i = 0
  · rw [c, mul_zero, mul_zero]
  · rw [show (1 - H.wt i ⬝ᵥ μ).toNat = s by have := h i c; omega]
variable (E : w559729.w161820 H μ A)
include E
omit E in
theorem w018129 (z : w135607 H μ ⊤ Z) : w925180 H (-μ) (ex H Z) ∧ w779923 H μ (ex H Z) = 1 := by
  have a := w559729.w161820.lo z
  have b := a.mul (U := {s | s ⬝ᵥ μ = -2}) a fun s (c : _ = _) t (d : _ = _) => by rw [Set.mem_setOf, add_dotProduct, c, d]; rfl
  have q : ∀ i j, H.wt j ⬝ᵥ μ ≤ H.wt i ⬝ᵥ μ → ex H Z i j = (1 : w427199 n A) i j := fun i j h => by
    rw [ex, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, pow_two,
      not_not.1 (mt (a i j) (by rw [Set.mem_setOf, sub_dotProduct]; omega)),
      not_not.1 (mt (b i j) (by rw [Set.mem_setOf, sub_dotProduct]; omega)), smul_zero, add_zero, add_zero]
  refine ⟨w422725.2 fun i j h => (q i j h.le).trans (one_apply_ne fun e => h.ne (e ▸ rfl)), Matrix.ext fun i j => ?_⟩
  rw [w779923, of_apply]; split_ifs with h
  exacts [q i j h.ge, (one_apply_ne fun e : i = j => h (e ▸ rfl)).symm]
variable (r : IsRegular (p : A))
include r
theorem w927146 (N : ℕ) : ∀ g, w231902 H ⊤ g → w925180 H (-μ) g → ∃ g', w231902 H ⊤ g' ∧ w237790 p H μ A ^ N * g = g' * w237790 p H μ A ^ N := by
  induction N with
  | zero => exact fun g a _ => ⟨g, a, by simp⟩
  | succ N ih =>
    intro g a b
    have e := E.v480196.w169585 (p := p) b
    obtain ⟨g', c, d⟩ := ih _ (E.v480196.w852985 r a e) (w801746.2 (w493196 (w801746.1 b)))
    have f : w237790 p H μ A * g = v156606 p H (-μ) g * w237790 p H μ A := w766342 (r.pow 2) (by
      have h := E.w020439 (p := p)
      have h' := (w448640 _).w237790.eq.trans h
      rw [← mul_one (_ * g), ← mul_smul_comm, ← h', ← one_mul (v156606 p H (-μ) g * _), ← smul_mul_assoc, ← h, mul_assoc, mul_assoc,
        ← mul_assoc g, ← mul_assoc (w237790 p H (-μ) A), ← e]
      rfl)
    exact ⟨g', c, by rw [pow_succ, mul_assoc, f, ← mul_assoc, d, mul_assoc]⟩
theorem w998315 (a : w231902 H ⊤ g) (b : w925180 H (-μ) g) (N : ℕ) : ∃ k, w231902 H ⊤ k ∧ w072818 φ (w237790 p H μ A * g) N = k * w237790 p H μ A ^ N := by
  induction N with
  | zero => exact ⟨1, w835229, by simp [w072818]⟩
  | succ N ih =>
    obtain ⟨k, c, d⟩ := ih
    obtain ⟨g', e, f⟩ := w927146 E r (N + 1) g a b
    exact ⟨_, w939312 (w179757 c φ) e, by
      rw [w072818, d, Matrix.map_mul, Matrix.map_pow, w449680, mul_assoc, ← mul_assoc _ _ g, ← pow_succ, f, mul_assoc]⟩
theorem split (a : w938593 p H ⊤ N Γ) (b : w925180 H (-μ) Γ) : w938593 p H (w476069.w095070 ⊤ μ) N (w779923 H μ Γ) ∧
    ∃ k, w231902 H ⊤ k ∧ w237790 p H μ A ^ N * Γ = k * (w237790 p H μ A ^ N * w779923 H μ Γ) := by
  have y := E.w928463 r a b
  generalize hY : Γ *ᵥ E.h - (p : A) ^ N • E.h = Y at y
  have y' : w135607 H μ ⊤ (-Y) := fun i h => y i (neg_ne_zero.1 h)
  have d : ∀ N, w938593 p H ⊤ N (w237790 p H μ A ^ N) := fun N => by
    induction N with
    | zero => exact w275190 w835229
    | succ N ih => exact pow_succ (w237790 p H μ A) N ▸ w262505 ih (E.w549671 ⟨1, w835229, (mul_one _).symm⟩)
  have dg : w265480 H μ (w237790 p H μ A ^ N) := by rw [w237790, diagonal_pow]; exact w448640 _
  have t := (w262505 (w275190 (p := p) (E.w107602 y')) (w262505 (d N) a)).1
  have t1 := t E.h
  rw [← mulVec_mulVec, ← mulVec_mulVec, eq_add_of_sub_eq hY, mulVec_add, mulVec_smul, w809078 (s := 2) fun i h => by rw [(y i h).1]; rfl,
    w809078 (s := 1) fun i h => by rw [show H.wt i = 0 from E.w337343 i h, zero_dotProduct]; rfl, smul_smul, ← pow_add, one_mul, two_mul,
    ← smul_add, mulVec_smul, mulVec_add, E.w018129 y' y, E.w587601 y', add_comm E.h, add_neg_cancel_left, L.w758509, smul_mul_assoc,
    zero_add, E.w371642] at t1
  have t2 : w265480 H μ (ex H (-Y) * (w237790 p H μ A ^ N * Γ)) := fun i j h => by
    have := congrFun (congrFun (w766342 (r.pow _) t1) i) j
    rw [w601201, mul_diagonal, diagonal_mul, mul_comm, ← sub_eq_zero, ← sub_mul, ← Int.cast_sub] at this
    refine (isUnit_of_dvd_unit ?_ E.w042391).mul_right_eq_zero.1 this
    have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
    have : H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ ∣ 6 := by
      generalize hz : H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ = z
      obtain rfl | rfl | rfl | rfl : z = -2 ∨ z = -1 ∨ z = 1 ∨ z = 2 := by omega
      all_goals decide
    exact_mod_cast Int.cast_dvd_cast (α := A) _ _ this
  have w823203 := t2.eq
  rw [w156803 (w018129 y').1 (w318516 dg.lo b), w156803 dg.lo b, (w018129 y').2, one_mul, dg.eq] at w823203
  obtain ⟨Γ', e⟩ := a.2.1
  have w510753 := isRegular_of_isLeftRegular_det (w499337 r a).left
  have s : w265480 H μ ((p : A) ^ (2 * N) • (1 : w427199 n A)) := by rw [smul_one_eq_diagonal]; exact w448640 _
  have b' : w925180 H (-μ) Γ' := w304167 b (w499337 r a) (by
    rw [show Γ' * Γ = (p : A) ^ (2 * N) • 1 from w510753.left (by
      dsimp only; rw [← mul_assoc, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])]
    exact s.lo)
  refine ⟨⟨fun x => (isRegular_of_isLeftRegular_det (w499337 r (d N)).left).left (w766342 (r.pow N) ?_),
    ⟨w779923 H μ Γ', by rw [← w156803 b b', e, s.eq]⟩, w211088.1 w619240⟩, _, E.w107602 y, by
      rw [w823203, ← mul_assoc, mul_eq_one_comm.1 (E.w881410 y), one_mul]⟩
  have := t x
  rw [← w823203, ← mulVec_mulVec, ← mul_assoc (ad _ _ _), ← (d N).1, zero_add, pow_add, mul_smul, mul_assoc, smul_mul_assoc, mul_assoc] at this
  dsimp only
  rw [mul_smul_comm, this]
omit r in
theorem v040221 (P : w590302 p A) (z : w135607 H μ ⊤ Z) (hu : w231902 H (w476069.w095070 ⊤ μ) u) (h : IsUnit (w644965 H μ G'))
    (q : Pair p H μ ⊤ φ N (w237790 p H μ A * ex H Z * u) G' Γ) : ∃ Γ₀ w k, w938593 p H (w476069.w095070 ⊤ μ) N Γ₀ ∧ Γ₀.map φ * u = w * Γ₀ ∧
      w231902 H ⊤ k ∧ w684781 φ (w237790 p H μ A * ex H Z * u) Γ N = k * (Γ₀ * w237790 p H μ A ^ N) := by
  rw [mul_assoc] at q ⊢
  obtain ⟨k, g, w456038, -, g1, g2, c⟩ := E.v386819 P φ q.wn.2 h
  have u1 := w211088.2 hu.2
  have c1 := w040872 q.w067924 c
  have w277002 := w318516 (w018129 z).1 u1.lo
  have b := E.v388482 P g1 w277002 g2 c1 (w433939 (w939312 (E.w107602 z) ⟨hu.1, fun _ _ _ => trivial⟩))
  obtain ⟨a, k', w475049, e⟩ := split E P.1 (N := N) (by simpa using w262505 (w275190 (p := p) w456038) q.up) b
  obtain ⟨k'', w303567, e'⟩ := w998315 (φ := φ) E P.1 g1 g2 N
  have dg : w265480 H μ (w237790 p H μ A) := w448640 _
  have c2 := congrArg (w779923 H μ) c1
  rw [w156803 (w318516 dg.lo g2) b, w156803 dg.lo g2, w156803 (w384863 b φ) (w318516 dg.lo w277002), w156803 dg.lo w277002, w156803 (w018129 z).1 u1.lo,
    (w018129 z).2, one_mul, dg.eq, u1.eq, ← mul_assoc (w779923 H μ _), w619240.w237790.eq, w896025, mul_assoc, mul_assoc] at c2
  have w824431 := w179757 w456038 (φ ^ N : A →+* A)
  refine ⟨_, _, _, a, (w771491 P.1 c2).symm, w939312 (w860305 w824431) (w939312 w303567 w475049), ?_⟩
  rw [(w619240.w237790.pow_right N).eq, mul_assoc, mul_assoc, ← e, ← mul_assoc k'', ← e', w755115 c1, Matrix.map_mul, mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (w433939 w824431), w684781]
end w581521.w725849
