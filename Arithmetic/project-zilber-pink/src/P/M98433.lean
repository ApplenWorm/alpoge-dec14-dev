import P.M00159
import P.M97268
import P.M39406
import P.M78571

set_option autoImplicit false
noncomputable section
namespace w399838.B.w398112
open Matrix w581521 w581521.L
open w299695 (w524132 E Le)

variable {B j R : ℕ} {q : ℚ}
theorem w212495 (h : w384056 B q) : w384056 B q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | z
  · rwa [_root_.inv_zero]
  exact ⟨by simpa [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 z)] using h.2,
    by rw [Rat.den_inv_of_ne_zero z]; exact h.1⟩
theorem w641163 {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, w384056 B (f i)) : w384056 (B ^ s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact w564385 (h a) ih
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} (g : w524132 R) (l : Fintype.card κ ≤ R) (h : w023567 j R M)
include g l h
theorem w788569 : w276613 (j + 5) R M.det := by
  rw [det_apply]
  refine w276613.v078602 g (Fintype.card_perm (α := κ) ▸ (Le.v570375 l).v576702) fun σ => ?_
  have : w276613 (j + 2) R (∏ i, M (σ i) i) := ⟨_, w641163 _ fun i => (h _ i).v651521 g, Le.pow (fun _ => le_rfl) (.v570375 l)⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact this.v480196
theorem w004314 : w023567 (j + 6) R M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine w023567.smul ((w788569 g l h).imp fun _ a => ⟨w212495 a.1, a.2⟩) fun x y => adjugate_apply M x y ▸ w788569 g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [w276613.v122109, w276613.v947633 False w276613.v122109, h u v]
end
theorem v957874 : w013658 := fun a b _ _ R A g la lb h => by
  classical
  obtain ⟨κ, _, _, f, l, e⟩ := v562041 A
  have m : ∀ j, w023567 j R (A.submatrix id f) := fun j x y => .v570375 (h _ _) le_rfl
  have t : ∀ j, w023567 j R (A.submatrix id f)ᵀ := fun j x y => m j y x
  exact ⟨_, e, fun x y => w276613.v791119 (k := 0) g (w023567.mul g (l.trans lb) (w023567.mul g (l.trans lb) (fun x y => w023567.v122109 x (f y))
    (w004314 g (l.trans lb) (w023567.mul g la (t 0) (m 0)))) (t _) x y)⟩
theorem w657036 {n R' : ℕ} {L : w148367 n} (s : v721114 L R') (g : w524132 R) (l : R' ≤ R) {v : w295602 n ℚ} (h : ∀ i, w276613 j R (v i)) :
    w023567 (j + 4) R (ad L ℚ v) := w023567.v078602 g ((Fintype.card_fin n).trans_le (s.1.trans l)) fun i => w023567.smul (h i) fun x y =>
  .v570375 (w592996 ((s.2 i x y).trans (Nat.cast_le.2 l)) (lt_of_lt_of_le (by norm_num) g)) le_rfl
theorem w314679 (lin : w013658) {a : Type} [Fintype a] {n k : ℕ} (g : w524132 R) (la : Fintype.card a ≤ E k R) (l : n ≤ R) {A : Matrix a (Fin n) ℚ}
    (h : ∀ x y, w384056 (E k R) (A x y)) : ∃ π : w427199 n ℚ, w023567 6 (E (k + 1) R) π ∧ (∀ i, A *ᵥ πᵀ i = 0) ∧ ∀ (K : Type) [Field K] [CharZero K]
      (v : w295602 n K), A.map (Rat.castHom K) *ᵥ v = 0 → v = ∑ i, v i • fun x => (πᵀ i x : K) := by
  obtain ⟨G, e, p⟩ := lin a _ _ A (g.E k) la ((Fintype.card_fin n).trans_le (w299695.w718892 k l)) h
  refine ⟨1 - G * A, w023567.v122109.v121055 (w023567.mul (j := 0) (g.E _) (w299695.up la k.le_succ) (fun x y => .v570375 (p x y) le_rfl) fun x y =>
    .v570375 (h x y) (w299695.w848451 k.le_succ R)), fun i => funext fun x => show (A * (1 - G * A : w427199 n ℚ) : Matrix a (Fin n) ℚ) x i = 0 by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e, sub_self]; rfl, fun K _ _ v z => ?_⟩
  have : (1 - G * A).map (Rat.castHom K) *ᵥ v = v := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, z, mulVec_zero, sub_zero]
  exact this.symm.trans (funext fun x => by simp [mulVec, dotProduct, mul_comm])
theorem w481204 : w431272 := fun lin D R ⟨g, s, y, m, b⟩ => by
  choose a a1 a2 using fun i => w079781 g (b i)
  obtain ⟨v, w573381⟩ : ∃ v : w295602 D.n ℚ, ∀ i, (a i / (R ^ 8 : ℕ) : ℚ) = v i := ⟨_, fun _ => rfl⟩
  have p : ∀ i, w276613 4 R (v i) := fun i => ⟨_, w583580.2 ⟨a i, _, a1 i, pow_pos (lt_of_lt_of_le (by norm_num) g) 8,
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) g)).trans (Nat.le_succ _), (w573381 i).symm⟩,
    (((Le.v570375 (j := 0) le_rfl).pow .v952775).mul (.v570375 le_rfl)).add .v952775⟩
  simp only [w573381] at a2
  obtain ⟨x, x1, -, w838305, w862646⟩ := w817237.w705376 D y m (w729349 v) (by
    have := w305471 g s.1 (c := fun i => (D.L.c i).map Int.cast) (fun i j k => by rw [map_apply]; exact_mod_cast s.2 i j k) b (w := w729349 v - y) a2
    rwa [show (of fun i j => _) = w825663 D.L ℝ from Matrix.ext fun i j => by simp [w825663, trace, mul_apply]] at this)
  have c := (Fintype.card_fin D.n).trans_le s.1
  obtain ⟨π, p1, p2, w042049⟩ := w314679 lin (k := 1) g (w299695.w718892 1 c) s.1 fun x y => w276613.v791119 (k := 0) g (w657036 s g le_rfl p x y)
  obtain ⟨u, u1, w780697, w991243⟩ := w314679 lin (k := 3) (A := of fun (i : Option (Fin D.n) × Fin D.n) => ad D.L ℚ (i.1.elim v πᵀ) i.2) g
    (w299695.up (j := 1) (w299695.w938564 g (by
      rw [Fintype.card_prod, Fintype.card_option]; exact (((Le.v570375 (j := 0) c).add .v952775).mul (.v570375 c)).mono))) s.1 fun i k =>
    w276613.v791119 g (w657036 (j := 6) s (g.E 2) (w299695.w633640 2 R) (fun l => by
      rcases i with ⟨_ | i, _⟩
      exacts [.v570375 (w276613.v791119 (k := 0) g (p l)) (w299695.w848451 one_le_two R), p1 l i]) i.2 k)
  have z : ∀ (i : Option _) l, ad D.L ℚ (i.elim v πᵀ) *ᵥ uᵀ l = 0 := fun i l => funext fun k => congrFun (w780697 l) (i, k)
  refine ⟨x, uᵀ, ⟨x1, fun k l => ?_, ?_⟩, fun k i => w276613.v791119 g (u1 i k)⟩
  · rw [w042049 ℚ (uᵀ k) (z none k), w963047, sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => by rw [w758509, smul_mulVec]; exact smul_eq_zero_of_right _ (z (some i) l)
  · rw [w991243 ℝ x (funext fun i => congrFun (show w343542 (ad D.L ℚ (i.1.elim v πᵀ)) *ᵥ x = 0 by
      rw [← w691207]
      rcases i with ⟨_ | i, _⟩
      · exact (w838305 x x1).2 rfl
      · exact (w605519 _ _).trans (neg_eq_zero.2 (w862646 _ ((w412362 _ _).trans ((congrArg w729349 (p2 i)).trans
          (funext fun _ => Rat.cast_zero)))))) i.2)]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end w399838.B.w398112
