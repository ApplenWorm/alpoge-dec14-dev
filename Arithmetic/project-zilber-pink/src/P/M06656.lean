import P.M71329
import P.M67318
import P.M45429

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.w749787
open w581521 w581521.w063846 Matrix w581521.L w581521.w926680 w581521.w926680.U Submodule
open w581521.W (w739545)
open scoped w581521.N.w931005

def w144611 (b : ℝ) (i : ℕ) {n : ℕ} (v : w295602 n ℝ) : Prop := ∀ k, |v k| ≤ b ^ i
section
variable {n i j : ℕ} {b : ℝ} {D : w063846}
theorem v409239 (l : (n : ℝ) ≤ b) {u v : w295602 n ℝ} (p : w144611 b i u) (q : w144611 b j v) : |u ⬝ᵥ v| ≤ b ^ (i + j + 1) :=
  have w277002 := n.cast_nonneg.trans l
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (b ^ (i + j)) fun k _ => by
    rw [abs_mul, pow_add]; exact mul_le_mul (p k) (q k) (abs_nonneg _) (pow_nonneg w277002 _)).trans (by
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ']; exact mul_le_mul_of_nonneg_right l (pow_nonneg w277002 _)))
theorem w477336 (l : (D.n : ℝ) ≤ b) (t : 2 ≤ b) (c : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ b ^ 1) {x v : w295602 D.n ℝ} (p : w144611 b 4 x) (q : w144611 b 1 v) :
    𝐐[D, x] v v ≤ b ^ 24 := by
  have a : ∀ i, w144611 b 6 (ad D.L ℝ x i) := fun i j => by
    have := v409239 l p (v := fun k => (D.L.c k i j : ℝ)) (j := 1) fun k => c k i j
    simpa [ad, Matrix.sum_apply, dotProduct] using this
  have k : ∀ i, w144611 b 4 (w825663 D.L ℝ i) := fun i j => by
    have := v409239 l (u := fun _ => 1) (i := 0) (v := fun k => (fun m => (D.L.c i k m : ℝ)) ⬝ᵥ fun m => (D.L.c j m k : ℝ)) (j := 3)
      (fun _ => by simp) fun k => v409239 (i := 1) (j := 1) l (c i k) fun m => c j m k
    simpa [w825663, trace, mul_apply, dotProduct] using this
  have h : w144611 b 15 (ad D.L ℝ x *ᵥ ad D.L ℝ x *ᵥ v) := fun i => v409239 (j := 8) l (a i) fun j => v409239 l (a j) q
  have w : w144611 b 17 (w178655 D.L x *ᵥ v) := fun i => by
    rw [w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, two_smul]
    exact (abs_add_le _ _).trans (w533347 (i := 16) t ((q i).trans (w487574 t (by norm_num))) ((abs_add_le _ _).trans (w533347 t (h i) (h i))))
  exact (neg_le_abs (v ⬝ᵥ w825663 D.L ℝ *ᵥ w178655 D.L x *ᵥ v)).trans (v409239 (j := 22) l q fun i => v409239 l (k i) w)
end
variable {D : w063846} {b i j : ℕ} {x : w295602 D.n ℝ}
theorem v811181 {P : w473129 D.n} (r : D.v035323 P (1 / b) x) (h : w739545 D (b ^ i) x) (w277002 : (0 : ℝ) < b) (m : w295602 D.n ℤ)
    (q : 𝐐[D, x] (w283547 (P.1 *ᵥ m)) (w283547 (P.1 *ᵥ m)) ≤ b ^ j) : w144611 b (i + j + 2) (w283547 m) := fun k => by
  obtain ⟨-, χ, -, c0, c1, c2⟩ := r
  have e : ∀ m : w295602 D.n ℤ, w283547 m ⬝ᵥ ((w656176 ℝ P)ᵀ * D.w569409 x * w656176 ℝ P) *ᵥ w283547 m = w283547 (P.1 *ᵥ m) ⬝ᵥ D.w569409 x *ᵥ w283547 (P.1 *ᵥ m) := fun m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w454314]
  have h1 := h.2 (P.1 *ᵥ Pi.single k 1) fun z => by
    have := congrArg (P⁻¹.1 *ᵥ ·) z
    simp only [mulVec_mulVec, P.inv_mul, one_mulVec, mulVec_zero] at this
    simpa using congrFun this k
  have h2 := (e (Pi.single k 1)).symm
  rw [show w283547 (Pi.single k 1 : w295602 D.n ℤ) = Pi.single k 1 from funext fun l => by simp [Pi.single_apply], mulVec_single_one (_ * _),
    single_dotProduct, one_mul] at h2
  replace h1 : (1 : ℝ) ≤ (b ^ i : ℕ) * _ := h1.trans_eq (congrArg _ h2)
  have h3 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => χ l * w283547 m l ^ 2)
    (fun l _ => mul_nonneg (c0 l).le (sq_nonneg _)) (Finset.mem_univ k)) (one_div_pos.2 w277002).le).trans
      ((c2 (w283547 m)).trans ((e m).trans_le ((w581521.N.w931005.w128473 x _ _).ge.trans q)))
  have h4 := (mul_le_mul_of_nonneg_left (le_abs_self _) (one_div_pos.2 w277002).le).trans (c1 k k)
  rw [one_div, inv_mul_le_iff₀ w277002] at h3 h4
  have h5 : |w283547 m k| ≤ w283547 m k ^ 2 := by rw [w660928, ← sq_abs]; exact_mod_cast Int.le_self_sq |m k|
  have w911673 := h1.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
  rw [Nat.cast_pow] at w911673
  calc _ ≤ 1 * w283547 m k ^ 2 := h5.trans_eq (one_mul _).symm
    _ ≤ b ^ i * (b * χ k) * w283547 m k ^ 2 := mul_le_mul_of_nonneg_right w911673 (sq_nonneg _)
    _ = b ^ i * b * (χ k * w283547 m k ^ 2) := by ring
    _ ≤ b ^ i * b * (b * b ^ j) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring
theorem w427780 (r : w889363 D b) (l : D.n ≤ b) (t : (2 : ℝ) ≤ b) {ι : Type} (v : ι → w295602 D.n ℤ) (m : x ∈ D.X)
    (q : ∀ s, 𝐐[D, x] (w283547 (v s)) (w283547 (v s)) ≤ b ^ (j + 1)) (sp : x ∈ span ℝ (Set.range fun s => w283547 (v s))) :
    ∃ δ ∈ D.w499190 3, ∀ s, w144611 b (1 + ((j + 1) * b + (j + 1) + 2) + 1) (w283547 (δ.1 *ᵥ v s)) := by
  obtain ⟨δ, d, P, p, r⟩ := r x m
  have q' : ∀ s, 𝐐[D, v089970 δ x] (w283547 (δ.1 *ᵥ v s)) (w283547 (δ.1 *ᵥ v s)) ≤ b ^ (j + 1) := fun s => by
    rw [w454314]; exact (w187285 (w314604 d).1 x _ _).trans_le (q s)
  have h : w739545 D (b ^ ((j + 1) * b)) (v089970 δ x) := w569026.w449706.w717044 (T := b ^ (j + 1)) l (t.trans (le_self_pow₀ (by linarith) j.succ_ne_zero)) r.1
    ((span_le (p := comap (w656176 ℝ δ).mulVecLin (span ℝ _))).2 (Set.range_subset_iff.2 fun s => subset_span
      (show w656176 ℝ δ *ᵥ w283547 (v s) ∈ w569026.w449706.w812906 D _ _ from w454314 δ.1 (v s) ▸ ⟨w172850 _, q' s⟩)) sp) (by rw [Nat.cast_pow, pow_mul])
  refine ⟨δ, d, fun s k => ?_⟩
  have e : δ.1 *ᵥ v s = P.1 *ᵥ P⁻¹.1 *ᵥ δ.1 *ᵥ v s := by rw [mulVec_mulVec _ P.1, P.mul_inv, one_mulVec]
  rw [e, w454314]
  exact v409239 (Nat.cast_le.2 l) (u := w656176 ℝ P k) (fun i => show |((P.1 k i : ℤ) : ℝ)| ≤ b ^ 1 by
    rw [pow_one]; exact_mod_cast (p k i).1) (v811181 r h (by linarith) _ (e ▸ q' s))
theorem w595371 {n M R : ℕ} (𝓜 : Set (w295602 n ℤ)) (h : ∀ m ∈ 𝓜, ∀ i, |m i| ≤ M) (l : n ≤ R) : ∃ a : Fin n → w295602 n ℤ,
    (∀ j i, |a j i| ≤ ((2 * (R * M) + 1) ^ 2 ^ R : ℕ)) ∧ (∀ j, ∀ m ∈ 𝓜, ∑ i, m i * w684624 (a j) i = 0) ∧
      ∀ x : w295602 n ℚ, (∀ m ∈ 𝓜, ∑ i, m i * x i = 0) → ∃ c : w295602 n ℚ, x = ∑ j, c j • w684624 (a j) := by
  obtain ⟨s, a, p, q, r⟩ := K.w669762.v569334 𝓜 (C := 2 * (R * M) + 1) h (by
    have := Nat.mul_le_mul_right M l; rw [Fintype.card_fin]; omega) (by omega) R Finset.univ
    (fun j i => if j = i then 1 else 0) 1 (by simpa using l) fun j i => by split_ifs <;> simp
  rw [mul_one] at p
  refine ⟨fun j => if j ∈ s then a j else 0, fun j i => ?_, fun j m u => ?_, fun x u => ?_⟩
  · dsimp only
    split_ifs
    exacts [p j i, abs_zero.trans_le (Nat.cast_nonneg _)]
  · dsimp only
    split_ifs with k
    · simp only [w684624]
      exact_mod_cast q j k m u
    · simp [w684624]
  have : K.w669762.w246440 Finset.univ (fun j i => if j = i then 1 else 0) x = x := funext fun i => by simp [K.w669762.w246440]
  obtain ⟨c, e⟩ := r x (by rw [this]; exact u)
  refine ⟨c, (e.trans this).symm.trans (funext fun i => ?_)⟩
  simp [K.w669762.w246440, w684624, Finset.sum_apply, ite_apply]

end w399838.w561525.w749787
