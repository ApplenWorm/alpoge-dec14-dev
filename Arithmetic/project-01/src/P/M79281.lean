import P.M02337
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace

namespace w341306.w776185
namespace v575289
variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {U U' V V' W W' : Module.End ℂ S}

theorem v584265 (h : v393366 U V) (h' : v393366 U V') : V = V' :=
  LinearMap.ext fun v => ext_inner_left ℂ fun u => (h u v).symm.trans (h' u v)

theorem add (h : v393366 U U') (h' : v393366 V V') : v393366 (U + V) (U' + V') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h, h']

theorem v121055 (h : v393366 U U') (h' : v393366 V V') : v393366 (U - V) (U' - V') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h, h']

theorem smul (a : ℂ) (h : v393366 U U') : v393366 (a • U) (starRingEnd ℂ a • U') := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, h]

theorem mul (h : v393366 U U') (h' : v393366 V V') : v393366 (U * V) (V' * U') := fun u v => (h (V u) v).trans (h' u (U' v))

theorem w059037 (h : v393366 U U') (h' : v393366 V V') (h'' : v393366 W W') (e : U * V - V * U = W) : V' * U' - U' * V' = W' :=
  v584265 (e ▸ v121055 (mul h h') (mul h' h)) h''

theorem v473848 (h : v393366 U U') (h' : v393366 V V') (c : Commute U V) : Commute U' V' :=
  v584265 (mul h' h) (c.eq ▸ mul h h')

theorem w142498 (h : v393366 U U') (u : S) : ((‖U u‖ ^ 2 : ℝ) : ℂ) = ⟪u, (U' * U) u⟫_ℂ := by
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (U u)).symm.trans (h u (U u))

theorem v666667 (h : v393366 U U') (c : Commute U U') (u : S) : ‖U' u‖ = ‖U u‖ := by
  have e := w142498 h.symm u
  rw [c.eq, ← w142498 h u, Complex.ofReal_inj] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e

theorem v804236 (h : v393366 U U') (e : U * U' + U' * U = 1) (u : S) : ‖U u‖ ≤ ‖u‖ ∧ ‖U' u‖ ≤ ‖u‖ := by
  have a : ‖U' u‖ ^ 2 + ‖U u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_add, w142498 h u, w142498 h.symm u, ← inner_add_right, ← LinearMap.add_apply, e, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖U' u‖]) (norm_nonneg u) |>.2, abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖U u‖]) (norm_nonneg u) |>.2⟩

theorem w107538 (m : w704041 n →ₐ[ℂ] Module.End ℂ S) (i : Fin n) (h : ∀ j, U * m (X j) - m (X j) * U = if i = j then 1 else 0) (g : w704041 n) :
    U * m g - m g * U = m (pderiv i g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, algHom_C, Algebra.commutes, sub_self]
  | add p q hp hq => rw [map_add, map_add, map_add, ← hp, ← hq]; noncomm_ring
  | mul_X p j hp =>
    have e : m (pderiv i (X j)) = U * m (X j) - m (X j) * U := by
      rw [h]
      split_ifs with q
      · rw [q, pderiv_X_self, map_one]
      · rw [pderiv_X_of_ne (Ne.symm q), map_zero]
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, ← hp, e]
    noncomm_ring

theorem w067924 (m : w704041 n →ₐ[ℂ] Module.End ℂ S) (h : ∀ j, Commute U (m (X j))) (g : w704041 n) : Commute U (m g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [algHom_C]; exact (Algebra.commutes a U).symm
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | mul_X p j hp => rw [map_mul]; exact hp.mul_right (h j)
end v575289

open v575289 in
theorem w838999 : v602443 := by
  intro n S _ _ M
  have ad := M.alg.adj
  have w845128 := M.w818296
  have w797567 : ∀ i j, Commute (M.c (.inl i)) (M.c' (.inr j)) := fun i j => sub_eq_zero.1 ((M.alg.w038574 _ _).trans (by simp))
  have w072722 : ∀ i j, Commute (M.c (.inr i)) (M.c' (.inl j)) := fun i j => sub_eq_zero.1 ((M.alg.w038574 _ _).trans (by simp))
  have w446746 : ∀ i j, M.c (.inl i) * M.c' (.inl j) - M.c' (.inl j) * M.c (.inl i) = if i = j then 1 else 0 := fun i j => (M.alg.w038574 _ _).trans (by simp)
  have rr : ∀ i j, M.c (.inr j) * M.c' (.inr i) - M.c' (.inr i) * M.c (.inr j) = if i = j then 1 else 0 := fun i j => (M.alg.w038574 _ _).trans (by simp [eq_comm])
  have pa : ∀ i, v393366 (M.p i) (M.p' i) := fun i => by
    have := smul (1 / 2 : ℂ) (v121055 (ad (.inl i)) (ad (.inr i)).symm)
    rwa [map_div₀, map_one, map_ofNat] at this
  have mm : ∀ g h, Commute (M.m g) (M.m h) := fun g h => (Commute.all g h).map M.m
  have c1 : ∀ i g, M.c (.inl i) * M.m g - M.m g * M.c (.inl i) = M.m (pderiv i g) := fun i => w107538 M.m i fun j => by
    rw [M.w593980, ← w446746, mul_add, add_mul, (M.alg.comm _ _).eq]
    abel
  have c2 : ∀ i g, Commute (M.c (.inr i)) (M.m g) := fun i => w067924 M.m fun j => M.w593980 j ▸ (w072722 i j).add_right (M.alg.comm _ _)
  have w915672 : ∀ i g, Commute (M.c' (.inl i)) (M.m g) := fun i => w067924 M.m fun j => M.w593980 j ▸ (M.alg.comm' _ _).add_right (w072722 j i).symm
  have w905775 : ∀ i g, M.m g * M.c' (.inr i) - M.c' (.inr i) * M.m g = M.m (pderiv i g) := fun i g => by
    rw [← w107538 (U := -M.c' (.inr i)) M.m i (fun j => by
      rw [M.w593980, ← rr, neg_mul, mul_neg, mul_add, add_mul, (M.alg.comm' _ _).eq]
      abel) g]
    noncomm_ring
  have d1 := fun i g => w059037 (w845128 g) (ad (.inr i)).symm (w845128 _) (w905775 i g)
  have w485701 := fun i g => w059037 (ad (.inl i)) (w845128 g) (w845128 _) (c1 i g)
  have w066881 : ∀ g h, Commute (M.m g) (M.m' h) := fun g h => (w067924 M.m (fun j => sub_eq_zero.1 (by
    rw [M.w593980, ← sub_self (M.m' (pderiv j h))]
    nth_rw 1 [← w485701 j h]
    rw [← d1 j h]
    noncomm_ring)) g).symm
  have p1 : ∀ i g, M.p i * M.m g - M.m g * M.p i = M.m (pderiv i g) := fun i g => by
    have e : (M.c (.inl i) - M.c' (.inr i)) * M.m g - M.m g * (M.c (.inl i) - M.c' (.inr i)) = M.m (pderiv i g) + M.m (pderiv i g) := by
      nth_rw 1 [← c1 i g]
      rw [← w905775 i g]
      noncomm_ring
    rw [v827334.p, smul_mul_assoc, mul_smul_comm, ← smul_sub, e, smul_add, ← add_smul, add_halves, one_smul]
  have p2 : ∀ i g, Commute (M.p' i) (M.m g) := fun i g => ((w915672 i g).sub_left (c2 i g)).smul_left _
  have w087246 : ∀ i j, Commute (M.p i) (M.p j) := fun i j =>
    ((((M.alg.comm _ _).sub_right (w797567 i j)).sub_left ((w797567 j i).symm.sub_right (M.alg.comm' _ _))).smul_left _).smul_right _
  have w105579 : ∀ i j, Commute (M.p i) (M.p' j) := fun i j => by
    have e : Commute (M.c (.inl i) - M.c' (.inr i)) (M.c' (.inl j) - M.c (.inr j)) := sub_eq_zero.1 (by
      rw [← sub_eq_zero.2 ((w446746 i j).trans (rr i j).symm), mul_sub, sub_mul, sub_mul, mul_sub, sub_mul, sub_mul, (M.alg.comm (.inl i) (.inr j)).eq, (M.alg.comm' (.inr i) (.inl j)).eq]
      abel)
    exact (e.smul_left _).smul_right _
  have e1 : ∀ s g, Commute (M.e s) (M.m g) := fun s => w067924 M.m fun j => M.w593980 j ▸ (M.w382967 s _).2.1.add_right (M.w382967 s _).1
  have w694113 : ∀ s g, Commute (M.e' s) (M.m g) := fun s => w067924 M.m fun j => M.w593980 j ▸ (M.w382967 s _).2.2.2.add_right (M.w382967 s _).2.2.1
  exact
    { w521627 := pa
      add' := fun g h => v584265 (w845128 _) (map_add M.m g h ▸ add (w845128 g) (w845128 h))
      w687812 := fun a g => v584265 (w845128 _) (map_smul M.m a g ▸ smul a (w845128 g))
      mul' := fun g h => v584265 (w845128 _) (by rw [mul_comm g, map_mul]; exact mul (w845128 h) (w845128 g))
      one' := v584265 (w845128 _) (by rw [map_one]; exact fun _ _ => rfl)
      X' := fun i => v584265 (w845128 _) (M.w593980 i ▸ add (ad _).symm (ad _))
      mm := fun g h => ⟨mm g h, w066881 g h, v473848 (w845128 g) (w845128 h) (mm g h)⟩
      cm := fun i g => ⟨c1 i g, c2 i g, w915672 i g, w905775 i g⟩
      w738687 := fun i g => ⟨d1 i g, v473848 (ad _).symm (w845128 g) (w915672 i g), v473848 (ad _) (w845128 g) (c2 i g), w485701 i g⟩
      pm := fun i g => ⟨p1 i g, p2 i g, v473848 (pa i).symm (w845128 g) (p2 i g), w059037 (pa i) (w845128 g) (w845128 _) (p1 i g)⟩
      pp := fun i j => ⟨w087246 i j, w105579 i j, v473848 (pa i) (pa j) (w087246 i j)⟩
      em := fun s g => ⟨e1 s g, v473848 (M.w133764.adj s).symm (w845128 g) (w694113 s g), w694113 s g, v473848 (M.w133764.adj s) (w845128 g) (e1 s g)⟩
      f670928 := fun s i => ⟨((M.w382967 s _).1.sub_right (M.w382967 s _).2.1).smul_right _, ((M.w382967 s _).2.1.sub_right (M.w382967 s _).1).smul_right _,
        ((M.w382967 s _).2.2.1.sub_right (M.w382967 s _).2.2.2).smul_right _, ((M.w382967 s _).2.2.2.sub_right (M.w382967 s _).2.2.1).smul_right _⟩
      enorm := fun s => v804236 (M.w133764.adj s) ((M.w133764.w133764 s s).trans (by simp))
      w901410 := fun g => v666667 (w845128 g) (w066881 g g)
      w103188 := fun i => v666667 (pa i) (w105579 i i) }

end w341306.w776185
