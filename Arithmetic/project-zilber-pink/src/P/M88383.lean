import P.M52378

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.v441415
open Matrix Finset w753068 w508236
open L (w954675 w605519 w343292 w846479 w758509 w198395 w519622)

theorem w938749 {ι : Type} [Fintype ι] (x : ι → ℝ) {s : ℝ} (h : 1 ≤ s) :
    ∃ k ≤ Fintype.card ι, ∀ i, s ^ 3 ^ k < x i → (s ^ 3 ^ k) ^ 3 ≤ x i := by
  by_contra! w
  choose f a b using fun k : Fin (Fintype.card ι + 1) => w k k.is_le
  have : ∀ k k', k < k' → f k ≠ f k' := fun k k' l e => ((b k).trans_le ((pow_mul s _ 3).ge.trans
    (pow_le_pow_right₀ h (Nat.pow_le_pow_right three_pos (show k + 1 ≤ k'.1 from l))))).not_gt (e ▸ a k')
  simpa using Fintype.card_le_of_injective f fun k k' e => le_antisymm (not_lt.1 fun l => this _ _ l e.symm)
    (not_lt.1 fun l => this _ _ l e)
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {v : Val K} {T W : Submodule K (w295602 n K)} {R : w288919 L T} {e p : w427199 n K}
  {s x y : w295602 n K} {k β δ : Fin R.m} {r t : ℝ} {g : GL (Fin n) K}
def v558972 (v : Val K) (y : w295602 n K) : ℝ := ⨆ i, v.ν (y i)
theorem w586902 : 0 ≤ v558972 v y := Real.iSup_nonneg fun _ => v.ν.nonneg _
theorem w748211 : v080436 v (v558972 v y) y := le_ciSup (f := fun i => v.ν (y i)) (Finite.bddAbove_range _)
theorem w539718 (h : v080436 v r y) (p : 0 ≤ r) : v558972 v y ≤ r := Real.iSup_le h p
theorem w583950 (c : K) : v558972 v (c • y) = v.ν c * v558972 v y := by
  simp only [v558972, Pi.smul_apply, smul_eq_mul, map_mul, Real.mul_iSup_of_nonneg (v.ν.nonneg c)]
theorem w285094 (h : y ≠ 0) : 0 < v558972 v y := let ⟨i, o⟩ := Function.ne_iff.1 h; (v.ν.pos o).trans_le (w748211 i)
theorem w501032 : v558972 v (ad L K x *ᵥ y) ≤ v558972 v x * v558972 v y := w539718 (w779333.v821038 (fun i j => by
  rw [ad, Matrix.sum_apply]
  exact v660036 _ w586902 fun k _ => (map_mul v.ν _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _)
    (w820644.w956085 (L.c k) i j)).trans (w748211 k))) w748211 w586902 w586902) (mul_nonneg w586902 w586902)
theorem w444673 (h : ∀ j k, v.ν (x j) * v.ν (y k) ≤ r) (p : 0 ≤ r) : v558972 v x * v558972 v y ≤ r := by
  rw [v558972, Real.iSup_mul_of_nonneg w586902]
  exact Real.iSup_le (fun j => by rw [v558972, Real.mul_iSup_of_nonneg (v.ν.nonneg _)]; exact Real.iSup_le (h j) p) p
theorem w658188 (m : s ∈ T) (k : Fin R.m) : v.ν (R.α k s) ≤ v558972 v s := le_of_mul_le_mul_right (by
  rw [← w583950, ← ((R.w648953 s m).2 k).1]; exact w501032) (w285094 (R.w314679 k).1)
theorem w833782 {ι : Type} (S : Finset ι) {f : ι → w295602 n K} (p : 0 ≤ r) (h : ∀ i ∈ S, v080436 v r (f i)) : v080436 v r (∑ i ∈ S, f i) :=
  fun j => by rw [Finset.sum_apply]; exact v660036 _ p fun i m => h i m j
theorem w992891 (b : ∀ k, w779333 v r (R.π k)) (p : 1 ≤ r) (q : 0 ≤ t) (h : v080436 v t y) : v080436 v (r * t) (y - ∑ k, R.π k *ᵥ y) :=
  w548899 (w502688 h (le_mul_of_one_le_left q p)) (w833782 _ (by positivity) fun k _ => (b k).v821038 h (by positivity) q)
theorem w835748 (m : g ∈ G L K) (x y : w295602 n K) : (g.1 *ᵥ x) ⬝ᵥ w825663 L K *ᵥ g.1 *ᵥ y = x ⬝ᵥ w825663 L K *ᵥ y := by
  rw [← vecMul_transpose g.1 x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (w421579.w306240.1 m).1.w825663 g.mul_inv]
def w071842 (W : Submodule K (w295602 n K)) (p : w427199 n K) : Prop := (∀ y, p *ᵥ y ∈ W) ∧ ∀ y ∈ W, p *ᵥ y = y
theorem w071842.w391106 (h : w071842 W p) (m : g ∈ w598796 L W) (a : ∀ y ∈ W, ad L K x *ᵥ y ∈ W) :
    (ad L K (g.1 *ᵥ x) * p).trace = (ad L K x * p).trace := by
  have b : p * (g⁻¹.1 * p * g.1) = g⁻¹.1 * p * g.1 := w231635 fun y => by
    simp only [← mulVec_mulVec]; exact h.2 _ (m.2.2 _ (h.1 _))
  have c : g⁻¹.1 * p * g.1 * (ad L K x * p) = ad L K x * p := w231635 fun y => by
    simp only [← mulVec_mulVec]; rw [h.2 (g.1 *ᵥ _) (m.2.1 _ (a _ (h.1 y))), w136914]
  rw [(w421579.w306240.1 m.1).1.w819044 g.mul_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, ← b, ← mul_assoc, trace_mul_comm, c]
theorem w071842.w059037 (h : w071842 W p) (a : ∀ w ∈ W, ad L K x *ᵥ w ∈ W) (b : ∀ w ∈ W, ad L K y *ᵥ w ∈ W) :
    (ad L K (ad L K x *ᵥ y) * p).trace = 0 := by
  have c : ∀ x y, (∀ w ∈ W, ad L K y *ᵥ w ∈ W) → ad L K x * ad L K y * p = ad L K x * p * (ad L K y * p) := fun x y b =>
    w231635 fun w => by simp only [← mulVec_mulVec]; rw [h.2 _ (b _ (h.1 w))]
  rw [w343292, sub_mul, trace_sub, c x y b, c y x a, trace_mul_comm, sub_self]
variable [CharZero K]
theorem w794211 (k : Fin R.m) (a b : w295602 n K) : (R.π (R.w571971 k) *ᵥ a) ⬝ᵥ w825663 L K *ᵥ b = a ⬝ᵥ w825663 L K *ᵥ R.π k *ᵥ b := by
  rw [mulVec_mulVec, ← w006948, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
theorem w900421 (m : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, R.α k s = u k) {i : ℤ} (a : y ∈ lo L s i) (o : R.π k *ᵥ y ≠ 0) : u k ≤ i :=
  not_lt.1 fun l => o (v164742 (LinearMap.ker (R.π k).mulVecLin) (fun _ b _ c => w420254 R k m c fun z =>
    (b.trans_lt l).ne' (Int.cast_injective ((q k).symm.trans z))) a)
theorem w065835 (d : (w825663 L K).det ≠ 0) (m : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, R.α k s = u k)
    (a : ∀ x ∈ lo L s 0, x ⬝ᵥ w825663 L K *ᵥ y = 0) : y ∈ lo L s (-1) := by
  have z : ∀ w, (∀ x, x ⬝ᵥ w825663 L K *ᵥ w = 0) → w = 0 := fun w h => eq_zero_of_mulVec_eq_zero d (dotProduct_eq_zero_iff.1 fun x =>
    (dotProduct_comm _ _).trans (h x))
  refine v509008 R _ ((congrArg (· ∈ lo L s (-1)) (z _ fun x => ?_)).mpr (zero_mem _)) fun k o => w535509 (not_lt.1 fun l => o (z _ fun x => ?_)) (v887234 R m (q k))
  · have := a _ (w535509 le_rfl (w579066 R m (R.dec x).1))
    rwa [sub_dotProduct, sum_dotProduct, ← (Function.Involutive.bijective (w893947 R)).sum_comp, sum_congr rfl fun k _ => w794211 k x y,
      ← dotProduct_sum, ← mulVec_sum, ← dotProduct_sub, ← mulVec_sub] at this
  · obtain ⟨c, w⟩ := w217106 R (R.w571971 k) x
    rw [← w794211, ← w]
    exact a _ (Submodule.smul_mem _ _ (w535509 (j := -u k) (by omega) (v887234 R m (by rw [((R.w648953 s m).2 k).2, q, Int.cast_neg]))))
def w219224 (R : w288919 L T) (k : Fin R.m) : K := R.z (R.w571971 k) ⬝ᵥ w825663 L K *ᵥ R.z k
omit [CharZero K] in
theorem w484959 (k : Fin R.m) (y : w295602 n K) : R.c k ⬝ᵥ w825663 L K *ᵥ y = R.z (R.w571971 k) ⬝ᵥ w825663 L K *ᵥ ad L K y *ᵥ R.z k := by
  rw [w288919.c, w519622, w605519, mulVec_neg, dotProduct_neg, neg_neg]
theorem w117445 (k : Fin R.m) (y : w295602 n K) : R.c k ⬝ᵥ w825663 L K *ᵥ y = w219224 R k * (ad L K y * R.π k).trace := by
  have : w219224 R k • R.π k = vecMulVec (R.z k) (R.z (R.w571971 k) ᵥ* w825663 L K) := w231635 fun w => by
    obtain ⟨c, q⟩ := w217106 R k w
    rw [vecMulVec_mulVec, ← dotProduct_mulVec, ← (R.w314679 (R.w571971 k)).2.1, w794211, smul_mulVec, ← q, mulVec_smul, dotProduct_smul, smul_smul,
      op_smul_eq_smul, smul_eq_mul, mul_comm, w219224]
  rw [← smul_eq_mul, ← trace_smul, ← mul_smul_comm, this, mul_vecMulVec, trace_vecMulVec, dotProduct_comm (_ *ᵥ _),
    ← dotProduct_mulVec, w484959]
theorem v604374 (a : ∀ s ∈ T, R.α k s = 0) : False := two_ne_zero ((v224196 R k).symm.trans (a _ (w908345 R k)))
theorem w531489 (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) (j : Fin R.m) : R.A j δ = R.A j k + R.A j β :=
  Int.cast_injective (α := K) (by rw [Int.cast_add, ← w929975, ← w929975, ← w929975, a _ (w908345 R j)])
variable (h : w947202 R e)
include h
theorem w947202.w800264 (w : e *ᵥ R.z β = R.z β) (k : Fin R.m) :
    (k = β ∧ R.A β k = 2) ∨ (k = R.w571971 β ∧ R.A β k = -2) ∨ (-1 ≤ R.A β k ∧ R.A β k ≤ 1 ∧ β ≠ k ∧ β ≠ R.w571971 k) := by
  obtain rfl | d := eq_or_ne k β
  · exact .inl ⟨rfl, (R.co k).2.1⟩
  obtain rfl | d' := eq_or_ne k (R.w571971 β)
  · exact .inr (.inl ⟨rfl, by rw [(w964983 β β).2, (R.co β).2.1]⟩)
  have := abs_le.1 ((h.w571971 β w).2.2 k d d')
  exact .inr (.inr ⟨this.1, this.2, d.symm, fun q => d' (by rw [q, w893947])⟩)
theorem w947202.v881710 (w : e *ᵥ R.z β = R.z β) (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) : R.A β k = -1 := by
  have := w531489 a β
  rw [(R.co β).2.1] at this
  obtain ⟨rfl, -⟩ | ⟨-, b⟩ | ⟨-, b, -⟩ := h.w800264 w δ
  · exact (v604374 fun s m => right_eq_add.1 (a s m)).elim
  all_goals obtain ⟨-, c⟩ | ⟨rfl, c⟩ | ⟨c, -⟩ := h.w800264 w k
  any_goals omega
  exact (v604374 fun s m => by rw [a s m, ((R.w648953 s m).2 β).2, neg_add_cancel]).elim
theorem w947202.v138830 (w : e *ᵥ R.z β = R.z β) (a : 0 ≤ R.A β k) : ad L K (R.z β) *ᵥ R.z k = 0 := by_contra fun o => by
  obtain ⟨δ, d, -⟩ := h.up w o fun q => by rw [q, (w964983 β β).2, (R.co β).2.1] at a; omega
  have := h.v881710 w d
  omega
theorem w947202.v383748 (w : e *ᵥ R.z β = R.z β) (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) : ∃ c : K,
    ad L K (R.z β) *ᵥ R.z k = c • R.z δ ∧ R.z k = c • ad L K (R.z (R.w571971 β)) *ᵥ R.z δ := by
  have b : ad L K (R.z (R.w571971 β)) *ᵥ ad L K (R.z β) *ᵥ R.z k = R.z k := by
    rw [w707046, h.v138830 (k := k) (h.w571971 β w).1 (by rw [(w964983 β k).1, h.v881710 w a]; norm_num), mulVec_zero, add_zero, w605519 (R.z _), w846479, neg_mulVec,
      ((R.w648953 _ (R.co β).1).2 k).1, ((R.co β).2.2 k).1, h.v881710 w a]
    simp
  have c : ∀ s ∈ T, ad L K s *ᵥ ad L K (R.z β) *ᵥ R.z k = R.α δ s • ad L K (R.z β) *ᵥ R.z k := fun s t => by
    rw [w707046, ((R.w648953 s t).2 k).1, ((R.w648953 s t).2 β).1, w758509, smul_mulVec, mulVec_smul, a s t, add_smul, add_comm]
  have o : ad L K (R.z β) *ᵥ R.z k ≠ 0 := fun o => (R.w314679 k).1 (by rw [← b, o, mulVec_zero])
  obtain t | ⟨j, l, t⟩ := w454046 R fun s t => ⟨_, c s t⟩
  · exact (v604374 fun s m => (smul_eq_zero.1 ((c s m).symm.trans ((R.w648953 s m).1 _ t))).resolve_right o).elim
  obtain rfl : j = δ := R.inj _ _ fun s m => smul_left_injective K o (show _ • _ = _ • _ by
    rw [← c s m, ← t, mulVec_smul, ((R.w648953 s m).2 j).1, smul_comm])
  exact ⟨l, t.symm, by rw [← mulVec_smul, t, b]⟩
theorem w947202.sym (w : e *ᵥ R.z β = R.z β) (w' : e *ᵥ R.z k = R.z k) : R.A β k = R.A k β := by
  have := (h.v233583 w (w908345 R k) (w929975 R k)).symm.trans ((congrArg _ (sum_congr rfl fun _ _ => mul_comm _ _)).trans
    (h.v233583 w' (w908345 R β) (w929975 R β)))
  have m := (w123005 w).1
  have m' := (w123005 w').1
  obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨a, b, c, d⟩ := h.w800264 w k
  · rfl
  · rw [(w964983 β β).1, (w964983 β β).2]
  obtain ⟨a', b'⟩ := abs_le.1 ((h.w571971 k w').2.2 β c d)
  generalize R.A β k = x at *
  generalize R.A k β = y at *
  interval_cases x <;> interval_cases y <;> omega
theorem w947202.w219224 (w : e *ᵥ R.z β = R.z β) (w' : e *ᵥ R.z k = R.z k) : w219224 R β = w219224 R k :=
  h.v124797 (v441415.w219224 R · = v441415.w219224 R k) w' rfl (fun β γ a b p q => h.v138830 a (Eq.ge (by_contra fun o => p (Eq.trans (by
    have := w198395 (L := L) (R.c β) (R.c γ)
    rw [w484959, w484959, ((R.w648953 _ (w908345 R γ)).2 β).1, ((R.w648953 _ (w908345 R β)).2 γ).1, w929975, w929975, h.sym b a] at this
    simp only [mulVec_smul, dotProduct_smul] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 o) this) q)))) w
theorem w947202.w524161 {U : Finset (Fin R.m)} (u0 : ∀ k ∈ U, e *ᵥ R.z k = R.z k ∧ R.w571971 k ∉ U) (u1 : ∀ β k δ, e *ᵥ R.z β = R.z β →
    e *ᵥ R.z k = R.z k → (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) → β ∉ U → k ∉ U → δ ∉ U) (w : e *ᵥ R.z k = R.z k) :
    k ∈ U ↔ 0 < ∑ β ∈ U, R.A β k := by
  have a : ∀ k, e *ᵥ R.z k = R.z k → R.w571971 k ∉ U → 0 ≤ ∑ β ∈ U, R.A β k ∧ (k ∈ U → 0 < ∑ β ∈ U, R.A β k) := fun k w o => by
    choose σ a b using h.w785338 w
    have c : ∀ j, R.A k (σ j) = -R.A k j := fun j => Int.cast_injective (α := K) (by
      rw [← w929975, a j _ (w908345 R k), w929975, v224196]; push_cast; ring)
    have d : ∀ j, σ (σ j) = j := fun j => R.inj _ _ fun s t => by rw [a _ s t, a j s t, c]; push_cast; ring
    have p : ∀ j ∈ U.filter (σ · ∉ U), 0 ≤ R.A k j := fun j m => not_lt.1 fun l => by
      obtain ⟨m, m'⟩ := mem_filter.1 m
      obtain ⟨-, q⟩ | ⟨rfl, -⟩ | ⟨q, -⟩ := h.w800264 w j
      exacts [by omega, o m, u1 _ _ j (h.w571971 k w).1 (b j (u0 j m).1) (fun s t => by
        rw [a j s t, ((R.w648953 s t).2 k).2, show R.A k j = -1 by omega]; push_cast; ring) o m' m]
    rw [sum_congr rfl fun β m => h.sym (u0 β m).1 w, ← sum_filter_add_sum_filter_not U (σ · ∈ U), sum_involution (fun j _ => σ j)
      (fun j _ => by rw [c, add_neg_cancel]) (fun j _ o z => o (by have := c j; rw [z] at this; omega))
      (fun j m => by simpa only [mem_filter, d, and_comm] using m) fun j _ => d j, zero_add]
    refine ⟨sum_nonneg p, fun m => sum_pos' p ⟨k, mem_filter.2 ⟨m, ?_⟩, by rw [(R.co k).2.1]; norm_num⟩⟩
    rwa [R.inj (σ k) (R.w571971 k) fun s t => by rw [a k s t, ((R.w648953 s t).2 k).2, (R.co k).2.1]; push_cast; ring]
  refine ⟨fun m => (a k w (u0 k m).2).2 m, fun l => by_contra fun o => l.not_ge ?_⟩
  have := (a _ (h.w571971 k w).1 (by rwa [w893947])).1
  rwa [sum_congr rfl fun β _ => (w964983 k β).2, sum_neg_distrib, neg_nonneg] at this
end w581521.w608183.v441415
