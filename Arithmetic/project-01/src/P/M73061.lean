import P.M09762
import P.M87489
import P.M23457
import P.M31542
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.w546555.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
open w901613.w885523 (w231743 w366016 w703009)
open scoped Classical
variable {δ : ℕ} (S : v623521 δ) {f : E291425.v838904 S.v760515 2}
def v676901 (n : ℕ) (j : ℤ) : ℕ := (S.d n).C.e (S.w499190 n j)
def v494687 (n : ℕ) (j : ℤ) : w901613.v838904 w687479 1 (v676901 S n j) := ((S.d n).C.φ (S.w499190 n j)).map (S.d n).σ
theorem v791119 (hf : S.w031860 f) (j : ℤ) : ∀ᶠ n in w769829, 0 < v676901 S n j ∧ v676901 S n j ≤ δ ^ 2 ∧ v676901 S n j * S.m n (j + 1) = δ * S.m n j ∧
    ∃ c : w687479, c ≠ 0 ∧ ∀ i, bind₁ (v494687 S n j).F (S.ι n (j + 1) i) = C c * bind₁ (S.ι n j) (S.v888293 n (f.F i)) := by
  filter_upwards [S.w381502 j 1, hf.2] with n ⟨_, l1, w079641⟩ b
  rw [Nat.cast_one] at l1
  obtain ⟨s1, s2, -, c, w624511⟩ := (S.d n).C.step (S.w499190 n j) (by omega)
  rw [← l1] at s1 w624511
  have e0 : 0 < v676901 S n j := Nat.pos_of_ne_zero fun z => (Nat.mul_pos (two_pos.trans_le S.two) (S.v780494 n j).v585129).ne'
    (s1.symm.trans (mul_eq_zero_of_left z _))
  have k : ∀ i, bind₁ (v494687 S n j).F (S.ι n (j + 1) i) = C ((S.d n).σ c) * bind₁ (S.ι n j) (S.v888293 n (f.F i)) := fun i => by
    have := congrArg (map (S.d n).σ) (w624511 i)
    rw [map_mul, map_bind₁, map_bind₁, map_C, ← b] at this
    exact this
  refine ⟨e0, s2, s1, _, fun z => one_ne_zero ((S.v780494 n (j + 1)).nz 1 fun i => ?_), k⟩
  rw [not_not.1 (mt ((v494687 S n j).w346953 e0) (not_not.2 ((k i).trans (by rw [z, map_zero, zero_mul])))), map_zero]
theorem w980297 (hf : S.w031860 f) (j : ℤ) {A : w704041 S.v760515 2} {d : ℕ} (h : A.IsHomogeneous d) : ∀ᶠ n in w769829, ∃ c : w687479, c ≠ 0 ∧
    bind₁ (v494687 S n j).F (bind₁ (S.ι n (j + 1)) (S.v888293 n A)) = C c * bind₁ (S.ι n j) (S.v888293 n (f.pull A)) := by
  filter_upwards [v791119 S hf j, S.w778476 f.F A] with n ⟨_, _, _, c, c0, e⟩ b
  refine ⟨c ^ d, pow_ne_zero _ c0, ?_⟩
  rw [show S.v888293 n (f.pull A) = _ from b, bind₁_bind₁, bind₁_bind₁, funext e, map_pow]
  exact E291425.w399216 (S.w812942 h n) (C c) _
theorem w641148 (hf : S.w031860 f) (u : S.w560785) (j : ℤ) : ∀ K, ∀ᶠ n in w769829, K ≤ S.m n j := by
  have := S.two
  induction j using Int.induction_on with
  | zero => exact u.eventually_ge_atTop
  | succ i ih => exact fun K => ((ih (δ * K)).and (v791119 S hf i)).mono fun n ⟨a, _, b, c, _⟩ =>
      Nat.le_of_mul_le_mul_left (c := δ ^ 2) (by nlinarith [Nat.mul_le_mul_right (S.m n (i + 1)) b]) (by positivity)
  | pred i ih =>
    intro K
    filter_upwards [ih (δ * K), v791119 S hf (-i - 1)] with n a ⟨b, _, c, _⟩
    rw [sub_add_cancel] at c
    exact Nat.le_of_mul_le_mul_left (c := δ) (a.trans ((Nat.le_mul_of_pos_left _ b).trans_eq c)) (by omega)
theorem v176317 (j : ℤ) (a : v921748) : ∀ᶠ n in w769829, v821038 n (S.p j a) = v749107 (S.ι n j) (a.at n).rep :=
  (eventually_all.2 fun i => w146438 fun n => v749107 (S.ι n j) (a.at n).rep i).mono fun _ => funext
theorem w044465 {j : ℤ} {a : v921748} {A : w704041 S.v760515 2} :
    aeval (S.p j a) A = 0 ↔ ∀ᶠ n in w769829, eval (a.at n).rep (bind₁ (S.ι n j) (S.v888293 n A)) = 0 :=
  S.v754373.trans (eventually_congr ((v176317 S j a).mono fun n h => by rw [h, w979088]; rfl))
theorem w062783 (j : ℤ) (a : v921748) : ∀ᶠ n in w769829, (S.φ j a).at n = v182749 (v494687 S n j) (a.at n) := w146438 _
theorem w514851 {j : ℤ} {a b : v921748} : S.φ j a = b ↔ ∀ᶠ n in w769829, v182749 (v494687 S n j) (a.at n) = b.at n :=
  w649216.trans (eventually_congr ((w062783 S j a).mono fun _ h => Eq.congr_left h))
theorem w670930 (f : E291425.v838904 S.v760515 2) : ∀ᶠ n in w769829, S.v888293 n f.v511422 = (of fun i j => pderiv j (S.v888293 n (f.F i))).det := by
  choose P hP using fun i => w603538 (map (algebraMap S.v760515 Q) (f.F i))
  filter_upwards [w953802 (of fun i j => pderiv j (P i)).det, eventually_all.2 fun i => w953802 (P i)] with n a b
  rw [w040661, w040661] at a
  simp only [hP] at a b
  simp only [← b] at a
  exact (congrArg (v387518 n) (w040661 _ f.F)).trans a
theorem w938646 (f : E291425.v838904 S.v760515 2) (A B : w704041 S.v760515 2) : ∃ s : Finset Q, ∀ u,
    w231743 (Subfield.closure s) (map (algebraMap S.v760515 Q) (f.pull^[u] A)) ∧
      w231743 (Subfield.closure s) (map (algebraMap S.v760515 Q) (f.pull^[u] B)) := by
  have e : ∀ (s : Finset Q) (P : w704041 Q 2), P.coeffs ⊆ s → w231743 (Subfield.closure s) P := fun s P h α => by
    by_cases z : P.coeff α = 0
    exacts [z ▸ zero_mem _, Subfield.subset_closure (h (coeff_mem_coeffs α z))]
  refine ⟨(Finset.univ.biUnion fun i => (map (algebraMap S.v760515 Q) (f.F i)).coeffs) ∪
    ((map (algebraMap S.v760515 Q) A).coeffs ∪ (map (algebraMap S.v760515 Q) B).coeffs), fun u => ?_⟩
  induction u with
  | zero => exact ⟨e _ _ (Finset.subset_union_left.trans Finset.subset_union_right),
      e _ _ (Finset.subset_union_right.trans Finset.subset_union_right)⟩
  | succ u ih =>
    simp only [Function.iterate_succ_apply', show ∀ P, f.pull P = bind₁ f.F P from fun _ => rfl, map_bind₁]
    refine ih.imp (w376872 fun i => ?_) (w376872 fun i => ?_) <;> exact e _ _ ((Finset.subset_biUnion_of_mem
      (fun i => (map (algebraMap S.v760515 Q) (f.F i)).coeffs) (Finset.mem_univ i)).trans Finset.subset_union_left)
theorem w226739 (hf : S.w031860 f) (u : S.w560785) {w230289 : ℤ → ℕ → Finset w047994} {w664428 : ℤ → ℕ → w047994 → Finset w047994}
    (ln : ∀ j, ∀ᶠ n in w769829, w433119 (v182749 (v494687 S n j)) (v676901 S n j) (w230289 j n) (w664428 j n))
    (P : ℕ → ℤ → ℕ → w047994 → Prop) (c₀ : ℕ)
    (h0 : ∀ v j, ∀ᶠ n in w769829, ∃ T : Finset w047994, T.card ≤ c₀ * S.m n j ∧ ∀ a, P v j n a → a ∈ T)
    (h1 : ∀ v j, ∀ᶠ n in w769829, ∀ a, P v (j + 1) n (v182749 (v494687 S n j) a) → P (v + 1) j n a) (j : ℤ) :
    S.N j {a | ∀ᶠ n in w769829, P 0 j n (a.at n)} := by
  have key : ∀ w v j, ∃ K, ∀ᶠ n in w769829, ∃ T : Finset w047994, T.card * δ ^ w ≤ c₀ * S.m n j + K ∧ ∀ a, P v j n a → a ∈ T := by
    intro w
    induction w with
    | zero => exact fun v j => ⟨0, by simpa using h0 v j⟩
    | succ w ih =>
      intro v j
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
      obtain ⟨K, h⟩ := ih (v + 1) i
      refine ⟨K * δ + 2 * δ ^ 2 * δ ^ (w + 1), ?_⟩
      filter_upwards [h, ln i, h1 v i, v791119 S hf i] with n ⟨T, t1, t2⟩ l p ⟨e0, e1, e2, _⟩
      obtain ⟨T', s1, s2⟩ := l.w226739 T
      refine ⟨T', Nat.le_of_mul_le_mul_left ?_ e0, fun b x => s2 b fun a y => t2 a (p a (y ▸ x))⟩
      generalize v676901 S n i = e at e0 e1 e2 s1
      calc _ = e * T'.card * δ ^ (w + 1) := by ring
        _ ≤ (T.card + e * (2 * δ ^ 2)) * δ ^ (w + 1) := by gcongr; exact s1.trans (by gcongr)
        _ = T.card * δ ^ w * δ + e * (2 * δ ^ 2 * δ ^ (w + 1)) := by ring
        _ ≤ (c₀ * S.m n i + e * K) * δ + e * (2 * δ ^ 2 * δ ^ (w + 1)) := by
          gcongr; exact t1.trans (by gcongr; exact Nat.le_mul_of_pos_left _ e0)
        _ = c₀ * (δ * S.m n i) + e * (K * δ + 2 * δ ^ 2 * δ ^ (w + 1)) := by ring
        _ = _ := by rw [← e2]; ring
  intro c
  obtain ⟨K, h⟩ := key (c * (c₀ + 1)) 0 j
  obtain ⟨T, h⟩ := h.choice
  refine ⟨T, (h.and (w641148 S hf u j K)).mono fun n ⟨a, b⟩ => Nat.le_of_mul_le_mul_left (c := c₀ + 1) ?_ c₀.succ_pos,
    fun a x => (h.and x).mono fun n y => y.1.2 _ y.2⟩
  nlinarith [a.1, Nat.mul_le_mul_left (T n).card (Nat.lt_pow_self (n := c * (c₀ + 1)) S.two).le]

end w901613.w546555.U
