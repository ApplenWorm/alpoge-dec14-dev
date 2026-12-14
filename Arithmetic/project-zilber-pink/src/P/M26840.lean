import P.M27992
import P.M96474
import P.M78181

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w157254
open Matrix Finset w581521.L w421579 w820644
section
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K] {v : Val K} {x y y' z h : w295602 n K} {g g' : GL (Fin n) K} {c : ℕ}
  {i k : ℤ} {r r' b : ℝ}
theorem w935412 (d : w873665 L c x) (m : y ∈ wt L x k) (o : c < |k|) : y = 0 :=
  Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep (ad L K x).mulVecLin k) y m (d.ge.trans (iSup₂_le fun j a =>
    le_iSup₂_of_le (j : K) (fun e => o.not_ge ((Int.cast_injective (α := K) e : j = k) ▸ abs_le.2 a)) le_rfl) trivial)
theorem w931420 (d : w873665 L c x) (m : y ∈ wt L x k) (o : k ≠ 0) : IsNilpotent (ad L K y) := ⟨2 * c + 1, v989340 d fun i a z p => by
  have : ∀ j : ℕ, ad L K y ^ j *ᵥ z ∈ wt L x (j * k + i) := fun j => by
    induction j with
    | zero => simpa using p
    | succ j q => rw [pow_succ', ← mulVec_mulVec, show ((j + 1 : ℕ) : ℤ) * k + i = k + (j * k + i) by push_cast; ring]; exact w497292 m q
  rw [zero_mulVec]
  refine w935412 d (this _) ?_
  push_cast
  rcases o.lt_or_gt with o | o
  · exact lt_abs.2 (Or.inr (by nlinarith [a.2]))
  · exact lt_abs.2 (Or.inl (by nlinarith [a.1]))⟩
theorem w233903 (e : w213904 L y g) (W : Submodule K (w295602 n K)) (s : ∀ w ∈ W, ad L K y *ᵥ w ∈ W) (p : ad L K y *ᵥ ad L K y *ᵥ z ∈ W) :
    g.1 *ᵥ z - (z + ad L K y *ᵥ z) ∈ W := by
  obtain ⟨j, hj⟩ := e.1
  rw [e.2, IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_right j 2) hj), sum_range_succ', sum_range_succ']
  simp only [add_mulVec, sum_mulVec, smul_mulVec, zero_add, pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, one_mulVec, add_assoc, add_comm z, add_sub_cancel_right]
  refine sum_mem fun i m => W.smul_of_tower_mem _ ?_
  clear m
  rw [pow_add, ← mulVec_mulVec]
  induction i with
  | zero => rwa [pow_zero, one_mulVec, pow_succ, pow_one, ← mulVec_mulVec]
  | succ i q => rw [pow_succ' _ i, ← mulVec_mulVec]; exact s _ q
theorem w325419 (e : w213904 L y g) (p : ad L K y *ᵥ ad L K y *ᵥ z = 0) : g.1 *ᵥ z = z + ad L K y *ᵥ z :=
  sub_eq_zero.1 (w233903 e ⊥ (fun w m => by rw [m]; exact mulVec_zero _) p)
theorem w277127 (e : w213904 L y g) (p : ad L K y *ᵥ z = 0) : g ∈ v817048 z := w282474.2 (by rw [w325419 e (by rw [p, mulVec_zero]), p, add_zero])
theorem w623490 (e : w213904 L y g) (e' : w213904 L y g') : g = g' := Units.ext (e.2.trans e'.2.symm)
theorem w958366 (e : w213904 L y g) (e' : w213904 L y' g') (p : ad L K y *ᵥ y' = 0) : w213904 L (y + y') (g * g') := by
  have : Commute (ad L K y) (ad L K y') := sub_eq_zero.1 (by rw [← w343292, p, w611040])
  rw [w213904, w512220, Units.val_mul, e.2, e'.2]
  exact ⟨this.isNilpotent_add e.1 e'.1, (IsNilpotent.exp_add_of_commute this e.1 e'.1).symm⟩
theorem w908886 : w213904 L (0 : w295602 n K) 1 := by rw [w213904, w611040]; exact ⟨.zero, IsNilpotent.exp_zero.symm⟩
theorem w144116 (e : w213904 L y g) : g ∈ G L K := w669727 e.1 e.2
theorem v477196 (p : IsNilpotent (ad L K y)) : ∃ X : K → GL (Fin n) K, ∀ s, w213904 L (s • y) (X s) ∧ ∀ s', (X s')⁻¹ * X s = X (s - s') := by
  have k : ∀ s : K, ∃ g, w213904 L (s • y) g := fun s => have : IsNilpotent (ad L K (s • y)) := w758509 (L := L) s y ▸ p.smul s
    ⟨w410651 this, this, rfl⟩
  choose X hX using k
  refine ⟨X, fun s => ⟨hX s, fun s' => inv_mul_eq_of_eq_mul (w623490 (hX s) ?_)⟩⟩
  have := w958366 (hX s') (hX (s - s')) (by rw [w758509, smul_mulVec, mulVec_smul, w567354, smul_zero, smul_zero])
  rwa [← add_smul, add_sub_cancel] at this
omit [CharZero K]
theorem w132691 (a : g ∈ G L K) (f : g ∈ v817048 h) : g.1 * ad L K h = ad L K h * g.1 := by rw [(w306240.1 a).1, w282474.1 f]
theorem w273201 (p : 0 ≤ r) (a : g ∈ w943703 L v r) (f : g ∈ v817048 h) : g ∈ w646443 L v h r' := by
  have k : ∀ g ∈ w943703 L v r, g ∈ v817048 h → w779333 v 1 g.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → v080436 v s x → ∃ y ∈ lo L h i, v080436 v s y ∧
      v080436 v (|r'| * s) (g.1 *ᵥ x - y) := fun g a f => have := ((w492113 p).1 a).2.1.1
    ⟨this, fun i x m s q u => ⟨_, w454697 (w132691 a.1 f) m, one_mul s ▸ this.v821038 u one_pos.le q, fun j => by simp; positivity⟩⟩
  exact ⟨k g a f, k _ (inv_mem a) (inv_mem f)⟩
theorem w181168 (p : 0 ≤ r) (a : g ∈ w943703 L v r) : g ∈ w646443 L v h r := by
  have k : ∀ g ∈ w943703 L v r, w779333 v 1 g.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → v080436 v s x → ∃ y ∈ lo L h i, v080436 v s y ∧
      v080436 v (|r| * s) (g.1 *ᵥ x - y) := fun g a => ⟨a.2.1.1, fun i x m s q u => ⟨x, m, u, by
    simpa only [sub_mulVec, one_mulVec] using w779333.v821038 (A := g.1 - 1) a.2.1.2 u (abs_nonneg r) q⟩⟩
  exact ⟨k g a, k _ (inv_mem a)⟩
theorem w382853 {ι : Type} {x : ι → K} {s : K} (a : v.ν s ≤ r) (p : v080436 v r' x) : v080436 v (r * r') (s • x) := fun j =>
  (map_mul _ _ _).trans_le (mul_le_mul a (p j) (v.ν.nonneg _) ((v.ν.nonneg _).trans a))
theorem w737385 {ι : Type} {x : ι → K} (p : v080436 v r x) (l : r ≤ r') : v080436 v r' x := fun j => (p j).trans l
theorem w795944 {ι : Type} {x : ι → K} (p : v080436 v r x) : v080436 v r (-x) := fun j => (v.ν.map_neg _).trans_le (p j)
theorem w602364 (v : Val K) (d : y ≠ 0) : ∃ (s : K) (j : Fin n), (s • y) j = 1 ∧ v080436 v 1 (s • y) := by
  obtain ⟨j₀, h₀⟩ := Function.ne_iff.1 d
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun j => v.ν (y j)) ⟨j₀, mem_univ _⟩
  have p := (v.ν.pos h₀).trans_le (hj j₀ (mem_univ _))
  exact ⟨(y j)⁻¹, j, inv_mul_cancel₀ (v.ν.pos_iff.1 p), fun i => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ p, mul_one]; exact hj i (mem_univ _)⟩
theorem w228973 (o : v364617 L v c b) : (w825663 L K).det ≠ 0 := fun e => by simpa [e, not_le.2 one_pos] using o.2
end
theorem w200438 {l : ℕ} [Fact l.Prime] {a u p j j' : ℕ} (h : j < l ^ (a - u)) (h' : j' < l ^ (a - u)) (pu : p ≤ u)
    (d : ‖(j : ℚ_[l]) - j'‖ * l ^ a ≤ l ^ p) : j = j' := by
  have l1 : (1 : ℝ) < l := Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt
  rcases le_total a u with o | o
  · rw [Nat.sub_eq_zero_of_le o, pow_zero] at h h'; omega
  have := (Padic.norm_int_le_pow_iff_dvd (p := l) (j - j') (a - u)).1 (by
    rw [Nat.cast_sub o, neg_sub, zpow_sub₀ (one_pos.trans l1).ne', zpow_natCast, zpow_natCast, le_div_iff₀ (by positivity)]
    push_cast
    exact d.trans (pow_le_pow_right₀ l1.le pu))
  have := Int.eq_zero_of_abs_lt_dvd this (by rw [← Nat.cast_pow, abs_lt]; omega)
  omega
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t g : w872068 n l} (d : w449706 L l c a β B δ w t)
  {y : w295602 n ℚ_[l]}
theorem v023688 (k : ℕ) : (1 : ℝ) ≤ l ^ k := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)
theorem w534932 {j k : ℕ} (h : j ≤ k) : (l : ℝ) ^ j ≤ l ^ k := pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) h
theorem w205010 {j k : ℕ} (h : j ≤ k) : ((l : ℝ) ^ k)⁻¹ ≤ ((l : ℝ) ^ j)⁻¹ := inv_anti₀ (one_pos.trans_le (v023688 j)) (w534932 h)
theorem w110838 (k : ℤ) : (w972854 l).ν ((l : ℚ_[l]) ^ k) = (l : ℝ) ^ (-k) := Padic.norm_p_zpow k
include d in
theorem w074350 {k : ℕ} (h : k ≤ 3) (j : ℕ) (m : j ∣ k.factorial) : ((l : ℝ) ^ β)⁻¹ ≤ ‖(j : ℚ_[l])‖ := by
  obtain ⟨i, e⟩ := m
  have := (w615820 _ L d.ok.1).2 k (by have := d.ok.1.1; omega)
  rw [e, Nat.cast_mul, map_mul] at this
  exact (inv_le_iff_one_le_mul₀' (one_pos.trans_le (v023688 β))).2 (this.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right ((w972854 l).ν.nonneg _) (w953110 _ i)) (by positivity)))
include d in
theorem w303567 {k : ℕ} (h : β ≤ k) : w943703 L (w972854 l) (l ^ k)⁻¹ ≤ w513889 L l := w530722 (by positivity) ((w205010 h).trans (w074350 d le_rfl 3 ⟨2, rfl⟩))
theorem w746138 (e : w213904 L y g) (m : d.e *ᵥ y = y) : g ∈ v888293 {d.e, w.1} ∧ g ∈ v817048 (d.x - d.e *ᵥ d.x) ∧ g ∈ v817048 d.h' ∧
    (y ∈ wt L d.h 0 → g ∈ v817048 d.h ∧ g ∈ v888293 {δ.1, w.1}) := by
  have k : ad L _ y * (1 - d.e₁) = 0 := by
    rw [mul_sub, ← d.cut.1, ← w061318 d.cut.1, ← m, mulVec_mulVec, d.cut.2.2.1, mul_one, sub_self]
  have w364621 : w.1 * g.1 = g.1 * w.1 := e.2 ▸ w983888 e.1 (w132691 d.ww.1 (w282474.2 (by rw [← m, mulVec_mulVec, d.ww.2.1])))
  refine ⟨w163699.2 (by rintro _ (rfl | rfl); exacts [e.2 ▸ w983888 e.1 (d.ty.1.w319400.2.2 y m).1.symm, w364621]), w277127 e (by
    rw [w605519, ← m, mulVec_mulVec, d.ty.1.mem.2.2.2.1, zero_mulVec, neg_zero]), w277127 e (by
      simpa only [← mulVec_mulVec, sub_mulVec, one_mulVec, d.cut.2.2.2.2, sub_zero, zero_mulVec] using congrArg (· *ᵥ d.h') k),
    fun p => ?_⟩
  have f := w277127 e (z := d.h) (by rw [w605519, w839319.1 p, Int.cast_zero, zero_smul, neg_zero])
  exact ⟨f, w163699.2 (by
    rintro _ (rfl | rfl)
    exacts [w524466.1 ((d.ww.2.2 g (w144116 e)).1 (w231635 fun z => (mulVec_mulVec _ _ _).symm.trans
      (w282474.1 (w277127 e (by rw [mulVec_mulVec, k, zero_mulVec])))) f), w364621])⟩
theorem w590972 (a : g ∈ G L ℚ_[l]) (m : g ∈ v888293 {δ.1, w.1}) : g ∈ v817048 d.h ⊓ v817048 d.h' :=
  (d.ww.2.2 g a).2.1 (w524466.2 (w163699.1 m _ (Or.inl rfl)))
theorem w712776 {i : ℤ} (m : y ∈ wt L d.x i) : d.t₀⁻¹.1 *ᵥ y = (l : ℚ_[l]) ^ (-(a * i)) • y := by
  rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)), ← mulVec_smul,
    ← d.tt.2.2 i y m, mulVec_mulVec, Units.inv_mul, one_mulVec]
theorem w379932 : d.e * ad L _ d.x = ad L _ d.x * d.e := by
  have k := d.ty.1.mem.2.2.2.1
  have : d.e * ad L _ (d.x - d.e *ᵥ d.x) = 0 := (isUnit_iff_isUnit_det _ |>.2 (w228973 d.ok.1).isUnit).mul_right_eq_zero.1 (by
    rw [← mul_assoc, ← d.ty.1.w319400.2.1, mul_assoc, ← neg_eq_zero, ← mul_neg, ← w003932, ← mul_assoc, ← transpose_mul, k,
      transpose_zero, zero_mul])
  rw [w550753, mul_sub, sub_eq_zero] at this
  rw [w550753, sub_mul, sub_eq_zero] at k
  rw [this, k, (d.ty.1.w319400.2.2 _ (by rw [mulVec_mulVec, d.ty.1.w319400.1])).1]
theorem w611388 (w454723 : w681509) (c : ℕ) : ∃ C : ℕ, ∀ {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {a β : ℕ} {B : Prop} {δ w t : w872068 n l}
    (d : w449706 L l c a β B δ w t), ∃ π : ℤ → w427199 n ℚ_[l], ∑ k ∈ Icc (-2) 2, π k = 1 ∧ ∀ k, w779333 (w972854 l) (l ^ (C * β)) (π k) ∧ ∀ y,
      π k *ᵥ y ∈ wt L d.x k ∧ (d.e *ᵥ y = y → d.e *ᵥ π k *ᵥ y = π k *ᵥ y) ∧ ∀ i, y ∈ wt L d.h i → π k *ᵥ y ∈ wt L d.h i := by
  obtain ⟨C, w454723⟩ := w454723 c
  refine ⟨C, fun {n L l _ a β B δ w t} d => ?_⟩
  have z := d.ty.1.w084346.2.1
  choose π p1 p2 w042049 using fun k => w454723 _ L _ _ _ d.ok.1 d.x (w767015 z (by have := d.ok.1.1; omega)) (d.w236842.1 _ (by simp)) {k}
  refine ⟨π, v989340 z fun i m y q => ?_, fun k => ⟨pow_mul' (l : ℝ) C β ▸ p2 k, fun y => ⟨w800385 z (π k *ᵥ · ∈ _)
    (by simp) (fun x y p q => mulVec_add (π k) x y ▸ add_mem p q) (fun j _ y q => ?_) y, fun m => by
      rw [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (w379932 d)).eq, ← mulVec_mulVec, m],
    fun i => w311310 (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (sub_eq_zero.1 (by
      rw [← w343292, w839319.1 d.ty.1.w084346.2.2.1, Int.cast_zero, zero_smul, w611040]))).eq.symm⟩⟩⟩
  · rw [sum_mulVec, sum_eq_single i (fun k _ o => (w042049 k i y q).2 o.symm) fun o => (o (mem_Icc.2 (by simpa using m))).elim,
      (w042049 i i y q).1 rfl, one_mulVec]
  · by_cases o : j = k
    · rwa [(w042049 k j y q).1 o, ← o]
    · rw [(w042049 k j y q).2 o]; exact zero_mem _
theorem w580912 (w217802 : w643235) (c : ℕ) : ∃ C : ℕ, ∀ {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {β : ℕ}, v364617 L (w972854 l) c (l ^ β) →
    (∀ y g, ∀ k ∈ G L ℚ_[l], w213904 L y g → w213904 L (k⁻¹.1 *ᵥ y) (k⁻¹ * g * k)) ∧
    ∀ y g (j : ℕ), w213904 L y g → v080436 (w972854 l) (l ^ (C * β + j))⁻¹ y → g ∈ w943703 L (w972854 l) (l ^ j)⁻¹ := by
  obtain ⟨C, w217802⟩ := w217802 c
  refine ⟨C, fun {n L l _ β} o => ⟨fun y g k m e => (w217802 _ L _ _ _ o).2.1 y g k⁻¹ e (w306240.1 (inv_mem m)).1, fun y g j e p => ?_⟩⟩
  have k : ∀ y g, w213904 L y g → v080436 (w972854 l) (l ^ (C * β + j))⁻¹ y → w213904 L (-y) g⁻¹ ∧ w779333 (w972854 l) (l ^ j)⁻¹ (g.1 - 1) ∧ w779333 (w972854 l) 1 g.1 :=
    fun y g e p => by
      obtain ⟨g, e', a, b⟩ := (w217802 _ L _ _ _ o).2.2 y e.1
      obtain rfl := w623490 e e'
      have := b _ (by positivity) ((inv_le_one_of_one_le₀ (v023688 _)).trans (v023688 β)) p
      rw [pow_add, mul_inv, ← pow_mul', mul_inv_cancel_left₀ (one_pos.trans_le (v023688 _)).ne'] at this
      exact ⟨a, this, by simpa using (w867180 this (inv_le_one_of_one_le₀ (v023688 j))).add w770000⟩
  exact (w492113 (by positivity)).2 ⟨w144116 e, ⟨(k y g e p).2.2, (k _ _ (k y g e p).1 (w795944 p)).2.2⟩, (k y g e p).2.1⟩

end w581521.w608183.w157254
