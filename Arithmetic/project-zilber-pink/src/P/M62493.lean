import P.M39599
import P.M26917

set_option autoImplicit false
noncomputable section
namespace w581521.w248003.A
open Matrix Filter Topology IsUltrametricDist w581521.L w581521.E.w590302 Module
open NormedSpace (exp)
open w209888 (w732326 w579530 w831843 w490593 w435135)
open scoped Nat
variable {n l : ℕ} [Fact l.Prime] {L : w148367 n}

theorem w627670 {m : ℕ} (h : m ≠ 0) : ‖((m ! : ℚ_[l]))⁻¹‖ * ‖(l : ℚ_[l])‖ ^ m ≤ 1 := by
  have h1 : ¬ l ^ m ∣ m ! := fun d =>
    (padicValNat_factorial_lt_of_ne_zero l h).not_ge ((padicValNat_dvd_iff_le m.factorial_ne_zero).1 d)
  have h2 : ‖(l : ℚ_[l])‖ ^ m < ‖(m ! : ℚ_[l])‖ := lt_of_not_ge fun h =>
    h1 (by exact_mod_cast w269440 (l := l) (z := (m ! : ℕ)) (j := m) (by rwa [Int.cast_natCast]))
  rw [norm_inv, inv_mul_le_iff₀ (lt_trans (pow_pos w575353 m) h2), mul_one]
  exact h2.le

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸] [IsUltrametricDist 𝔸]
theorem w309563 [CompleteSpace 𝔸] {δ : 𝔸} (h : ‖δ‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : ∃ r, exp δ = 1 + δ + r ∧ ‖r‖ * ‖(l : ℚ_[l])‖ ^ 2 ≤ ‖δ‖ ^ 2 ∧
    ∀ 𝒜 : NonUnitalSubalgebra ℚ_[l] 𝔸, IsClosed (𝒜 : Set 𝔸) → δ ∈ 𝒜 → r ∈ 𝒜 := by
  have p0 := w575353 (l := l)
  have e : exp δ = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • δ ^ m := congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ_[l])) δ
  refine ⟨∑' m : ℕ, (((m + 2)! : ℚ_[l]))⁻¹ • δ ^ (m + 2), ?_, ?_, fun 𝒜 c m => tsum_mem c fun i => SMulMemClass.smul_mem _ ?_⟩
  · rw [e, ← (w479130 h).of_norm.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  · rw [← le_div_iff₀ (by positivity)]
    refine norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun m => ?_
    rw [le_div_iff₀ (by positivity), norm_smul]
    have h1 : ‖δ ^ (m + 2)‖ ≤ ‖(l : ℚ_[l])‖ ^ m * ‖δ‖ ^ 2 := (norm_pow_le' δ (by omega)).trans (by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h.trans (pow_le_of_le_one p0.le v385814.le two_ne_zero)) m)
        (by positivity))
    have h2 := mul_le_mul_of_nonneg_right (w627670 (l := l) (m := m + 2) (by omega)) (sq_nonneg ‖δ‖)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (by positivity)).trans
      (le_of_eq_of_le ?_ (h2.trans_eq (one_mul _)))
    ring
  · induction i with
    | zero => rw [zero_add, pow_two]; exact mul_mem m m
    | succ i ih => rw [add_right_comm, pow_succ]; exact mul_mem ih m

theorem w255681 {δ X : 𝔸} (h : ‖δ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) {a : ℕ → 𝔸} (ha : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k = δ ^ l ^ k)
    (hX : Tendsto a atTop (𝓝 X)) : ‖(l : ℚ_[l])‖ * ‖X - (δ - 1)‖ ≤ ‖δ - 1‖ ^ 2 := by
  have p0 := w575353 (l := l)
  have p1 := v385814 (l := l)
  have a0 : a 0 = δ - 1 := by
    have := ha 0
    rw [pow_zero, pow_zero, pow_one, one_smul] at this
    rw [← this, add_sub_cancel_left]
  rw [← a0] at h ⊢
  have h' : ‖a 0‖ ≤ ‖(l : ℚ_[l])‖ := h.trans (pow_le_of_le_one p0.le p1.le two_ne_zero)
  refine le_of_tendsto' ((hX.sub_const (a 0)).norm.const_mul _) fun k => ?_
  induction k with
  | zero => simp
  | succ k ih =>
    have w747348 : ‖a k‖ ≤ ‖a 0‖ := by
      have := norm_add_le_max (a k - a 0) (a 0)
      rw [sub_add_cancel] at this
      exact this.trans (max_le (le_of_mul_le_mul_left (ih.trans (by nlinarith [norm_nonneg (a 0)])) p0) le_rfl)
    have n1 : ‖(l : ℚ_[l]) ^ k • a k‖ ≤ ‖a 0‖ := by
      rw [norm_smul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ p0.le p1.le)).trans w747348
    obtain ⟨c, d, e⟩ := w919658 (n1.trans (h'.trans p1.le)) l
    rw [ha, ← pow_mul, ← pow_succ, ← ha, add_assoc, add_right_inj, ← Nat.cast_smul_eq_nsmul ℚ_[l], mul_smul_comm, smul_comm,
      ← smul_add, pow_succ, mul_smul] at e
    have e' : (l : ℚ_[l]) • (a (k + 1) - a 0) = (l : ℚ_[l]) • (a k - a 0) + c * a k := by
      rw [smul_sub, smul_right_injective 𝔸 (pow_ne_zero k (w702372 (l := l))) e, smul_sub]; abel
    rw [← norm_smul, e']
    refine (norm_add_le_max _ _).trans (max_le (by rwa [norm_smul]) ((norm_mul_le _ _).trans ?_))
    rw [pow_two]
    exact mul_le_mul (d.trans n1) w747348 (norm_nonneg _) (norm_nonneg _)
end

theorem w791763 {g : w427199 n ℚ_[l]} {r : ℝ} (h : 0 ≤ r) : w732326 r g ↔ ‖g‖ ≤ r := (w968726 h).symm
theorem w645121 (A : w427199 n ℚ_[l]) (x : w295602 n ℚ_[l]) : ‖A *ᵥ x‖ ≤ ‖A‖ * ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
  show ‖∑ j, A i j * x j‖ ≤ _ from norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => (norm_mul_le _ _).trans
    (mul_le_mul ((w968726 (norm_nonneg A)).1 le_rfl i j) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _))
theorem w051035 {A : w427199 n ℚ_[l]} (h : ‖A‖ ≤ 1) (x : w295602 n ℚ_[l]) : ‖A *ᵥ x‖ ≤ ‖x‖ :=
  (w645121 A x).trans (mul_le_of_le_one_left (norm_nonneg _) h)
theorem w317951 (x : w295602 n ℚ_[l]) : ‖ad L ℚ_[l] x‖ ≤ ‖x‖ := norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ =>
  (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (nz (L.c i))).trans (norm_le_pi_norm x i))
theorem w710985 (x y : w295602 n ℚ_[l]) : ‖ad L ℚ_[l] x *ᵥ y‖ ≤ ‖x‖ * ‖y‖ := (w645121 _ _).trans (mul_le_mul_of_nonneg_right (w317951 x) (norm_nonneg _))
theorem w312257 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le a (by rwa [norm_neg]))
theorem w550453 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (norm_add_le_max _ _).trans (max_le a b)
theorem w447552 {E : Type} [NormedAddCommGroup E] {x : E} {c : ℝ} (h : ‖x‖ ≤ c * ‖x‖) (c1 : c < 1) : x = 0 :=
  norm_le_zero_iff.1 (by nlinarith [norm_nonneg x])
theorem w458773 {a x : w295602 n ℚ_[l]} : x ∈ w595371 L a ↔ ad L ℚ_[l] a *ᵥ x = 0 := Iff.rfl
theorem w344644 {K : Type} [Field K] {V : w579530 n K} {a : w295602 n K} : a ∈ w831843 L V ↔ ∀ b ∈ V, ad L K a *ᵥ b ∈ V := by
  simp only [w831843, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [w605519, neg_mem_iff]

theorem w057762 {K : Type} [Field K] (V : w579530 n K) (f : w427199 n K) :
    finrank K (V.map f.mulVecLin) + finrank K ↥(V ⊓ LinearMap.ker f.mulVecLin) = finrank K V := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.mulVecLin.domRestrict V), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
theorem w562438 {K : Type} [Field K] {V : w579530 n K} {f : w427199 n K} (h : ∀ x ∈ V, f *ᵥ x = 0 → x = 0) :
    finrank K (V.map f.mulVecLin) = finrank K V := by
  rw [← w057762 V f, show V ⊓ LinearMap.ker f.mulVecLin = ⊥ from eq_bot_iff.2 fun x m => h x m.1 m.2, finrank_bot, add_zero]

theorem w920518 {S V : w579530 n ℚ_[l]} (le : S ≤ V) {c : ℝ} (c1 : c < 1) (h : ∀ x ∈ V, ∃ s ∈ S, ‖x - s‖ ≤ c * ‖x‖) : V ≤ S := fun x m => by
  obtain ⟨s, ms, e⟩ := S.closed_of_finiteDimensional.exists_infDist_eq_dist ⟨0, S.zero_mem⟩ x
  obtain ⟨s', ms', d⟩ := h _ (sub_mem m (le ms))
  have := Metric.infDist_le_dist_of_mem (x := x) (S.add_mem ms ms')
  rw [e, dist_eq_norm, dist_eq_norm, ← sub_sub] at this
  exact sub_eq_zero.1 (w447552 (this.trans d) c1) ▸ ms

variable {V : w579530 n ℚ_[l]} {v v' : w427199 n ℚ_[l]}
theorem w437417 {W W' : w579530 n ℚ_[l]} (le : W' ≤ W) (h : ∀ x ∈ V, ∀ w ∈ W, ad L ℚ_[l] x *ᵥ w ∈ W') {A : w427199 n ℚ_[l]}
    (m : A ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)) : ∀ w ∈ W, A *ᵥ w ∈ W' := by
  induction m using NonUnitalAlgebra.adjoin_induction with
  | mem A m => obtain ⟨x, m, rfl⟩ := m; exact h x m
  | add A B _ _ a b => exact fun w m => (add_mulVec A B w).symm ▸ add_mem (a w m) (b w m)
  | zero => exact fun w _ => (zero_mulVec w).symm ▸ zero_mem _
  | mul A B _ _ a b => exact fun w m => mulVec_mulVec w A B ▸ a _ (le (b w m))
  | smul c A _ a => exact fun w m => (smul_mulVec c A w).symm ▸ W'.smul_mem c (a w m)
theorem w993821 (h : w403459 L V v) : ‖v - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := (w791763 (by positivity)).1 h.2.1
theorem w150580 (h : w403459 L V v) : ∃ v', v * v' = 1 ∧ ‖v‖ ≤ 1 ∧ ‖v'‖ ≤ 1 :=
  w244725 ((w993821 h).trans_lt (pow_lt_one₀ w575353.le v385814 two_ne_zero))
theorem w407317 (h : w403459 L V v) (x : w295602 n ℚ_[l]) : ‖x‖ ≤ ‖v *ᵥ x‖ := by
  obtain ⟨v', i, -, b⟩ := w150580 h
  have := w051035 b (v *ᵥ x)
  rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec] at this
theorem w720245 : w403459 L V 1 := ⟨fun x => by simp, fun i j => by simp, by simp⟩
theorem w863235 (h : w403459 L V v) (h' : w403459 L V v') : w403459 L V (v * v') := by
  obtain ⟨_, -, b, -⟩ := w150580 h
  refine ⟨h.1.mul h'.1, (w791763 (by positivity)).2 ?_, ?_⟩
  · rw [show v * v' - 1 = v * (v' - 1) + (v - 1) by noncomm_ring]
    exact w550453 ((w110838 b _).trans (w993821 h')) (w993821 h)
  · rw [show v * v' - 1 = (v - 1) * (v' - 1) + (v - 1) + (v' - 1) by noncomm_ring]
    exact add_mem (add_mem (mul_mem h.2.2 h'.2.2) h.2.2) h'.2.2
theorem w910221 (h : w403459 L V v) {W : w579530 n ℚ_[l]} (s : ∀ x ∈ V, ∀ w ∈ W, ad L ℚ_[l] x *ᵥ w ∈ W) : W.map v.mulVecLin = W :=
  Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨w, m, rfl⟩
    simpa [sub_mulVec] using add_mem (w437417 le_rfl s h.2.2 w m) m)
    (w562438 fun x _ e => norm_le_zero_iff.1 ((w407317 h x).trans_eq (by rw [e, norm_zero])))
theorem w745453 (h : w403459 L V v) {z : w295602 n ℚ_[l]} (s : ∀ x ∈ V, ad L ℚ_[l] x *ᵥ z = 0) : v *ᵥ z = z := by
  have : (v - 1) *ᵥ z = 0 := w437417 (W := ⨅ x ∈ V, w595371 L x) (W' := ⊥) bot_le (fun x m w k => by
    simp only [Submodule.mem_iInf] at k; exact k x m) h.2.2 z (by simp only [Submodule.mem_iInf]; exact s)
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at this
theorem w365601 : IsClosed (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) : Set (w427199 n ℚ_[l])) :=
  (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)).toSubmodule.closed_of_finiteDimensional
theorem w777300 {z : w295602 n ℚ_[l]} (m : z ∈ V) (h : ‖z‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : w403459 L V (exp (ad L ℚ_[l] z)) ∧ ‖exp (ad L ℚ_[l] z) - 1‖ ≤ ‖z‖ ∧
    ∃ r, exp (ad L ℚ_[l] z) = 1 + ad L ℚ_[l] z + r ∧ ‖r‖ * ‖(l : ℚ_[l])‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h' := (w317951 (L := L) z).trans h
  obtain ⟨r, e, b, c⟩ := w309563 h'
  have a : ad L ℚ_[l] z ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) := NonUnitalAlgebra.subset_adjoin _ ⟨z, m, rfl⟩
  replace e : exp (ad L ℚ_[l] z) = 1 + ad L ℚ_[l] z + r := e
  replace b := b.trans (pow_le_pow_left₀ (norm_nonneg _) (w317951 z) 2)
  have k : ‖exp (ad L ℚ_[l] z) - 1‖ ≤ ‖z‖ := by
    rw [e, add_assoc, add_sub_cancel_left]
    exact w550453 (w317951 z) (le_of_mul_le_mul_right (b.trans ((pow_two _).trans_le (mul_le_mul_of_nonneg_left h (norm_nonneg _))))
      (pow_pos w575353 2))
  refine ⟨⟨E.w590302.w232733 h', (w791763 (by positivity)).2 (k.trans h), ?_⟩, k, r, e, b⟩
  rw [e, add_assoc, add_sub_cancel_left]
  exact add_mem a (c _ w365601 a)
theorem w662347 (x : w295602 n ℚ_[l]) : Continuous fun v : w427199 n ℚ_[l] => v *ᵥ x := Continuous.matrix_mulVec continuous_id continuous_const
theorem w104332 : IsClosed {v : w427199 n ℚ_[l] | w954675 L v} := by
  have c0 : Continuous (ad L ℚ_[l]) := (w447472 L ℚ_[l]).continuous_on_pi
  simp only [w954675, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_eq (continuous_id.mul continuous_const) ((c0.comp (w662347 x)).mul continuous_id)
theorem w904495 : IsCompact {v | w403459 L V v} := by
  have e : {v | w403459 L V v} = Metric.closedBall 1 (‖(l : ℚ_[l])‖ ^ 2) ∩ ({v | w954675 L v} ∩ (· - 1) ⁻¹'
      (NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V) : Set (w427199 n ℚ_[l]))) :=
    Set.ext fun v => ⟨fun h => ⟨mem_closedBall_iff_norm.2 (w993821 h), h.1, h.2.2⟩,
      fun h => ⟨h.2.1, (w791763 (by positivity)).2 (mem_closedBall_iff_norm.1 h.1), h.2.2⟩⟩
  rw [e]
  exact (isCompact_closedBall (1 : w427199 n ℚ_[l]) _).inter_right (w104332.inter (w365601.preimage (continuous_sub_right 1)))

theorem w033156 {b : ℝ} {a a' : w295602 n ℚ_[l]} (w845128 : a ∈ V) (ma' : a' ∈ V) (s : Lie.Sub L V) (w747348 : 1 ≤ b) (w173738 : ‖a‖ ≤ 1)
    (w085426 : ∀ x ∈ V ⊓ w595371 L a, V ⊓ w595371 L a ≤ w595371 L x) (dec : ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ x - ad L ℚ_[l] a *ᵥ z ∈ w595371 L a)
    (w942729 : b ^ 4 * ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ ^ 3) :
    ∃ v, (w403459 L V v ∧ (V ⊓ w595371 L a).map v.mulVecLin = V ⊓ w595371 L a') ∧ ‖v - 1‖ ≤ b * ‖a' - a‖ := by
  have p0 := w575353 (l := l)
  have p1 := v385814 (l := l)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖a' - a‖ := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := hδ ▸ norm_nonneg _
  rw [← hδ] at w942729 ⊢
  have w105579 : b * (b * δ) ≤ ‖(l : ℚ_[l])‖ ^ 3 := le_trans (by
    rw [← mul_assoc, ← pow_two]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w747348 (by norm_num)) δ0) w942729
  have w087246 : b * δ ≤ ‖(l : ℚ_[l])‖ ^ 3 := (le_mul_of_one_le_left (by positivity) w747348).trans w105579
  have w080042 : ‖(l : ℚ_[l])‖ ^ 3 ≤ ‖(l : ℚ_[l])‖ := pow_le_of_le_one p0.le p1.le (by norm_num)
  have w776711 : ∀ k z x : w295602 n ℚ_[l], ‖k‖ ≤ b * δ → ‖z‖ ≤ b * ‖x‖ → ‖ad L ℚ_[l] k *ᵥ z‖ ≤ ‖(l : ℚ_[l])‖ * ‖x‖ := fun k z x h h' =>
    (w710985 k z).trans ((mul_le_mul h h' (norm_nonneg _) (by positivity)).trans (by
      rw [mul_left_comm, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (w105579.trans w080042) (norm_nonneg _)))
  obtain ⟨⟨v, k⟩, ⟨⟨w573381, w269440⟩, w183657, mk⟩, w544947⟩ := (((w904495 (L := L) (V := V)).inter_right
    (Metric.isClosed_closedBall (x := 1) (ε := b * δ))).prod ((isCompact_closedBall (0 : w295602 n ℚ_[l]) (b * δ)).inter_right
    (V ⊓ w595371 L a).closed_of_finiteDimensional)).exists_isMinOn
    ⟨(1, 0), ⟨w720245, Metric.mem_closedBall_self (by positivity)⟩, Metric.mem_closedBall_self (by positivity), zero_mem _⟩
    (f := fun p => ‖a' - p.1 *ᵥ (a + p.2)‖)
    (continuous_const.sub (Continuous.matrix_mulVec continuous_fst (continuous_const.add continuous_snd))).norm.continuousOn
  rw [mem_closedBall_zero_iff] at w183657
  rw [mem_closedBall_iff_norm] at w269440
  obtain ⟨_, -, w733006, -⟩ := w150580 w573381
  have w743629 := w910221 w573381 s
  obtain ⟨y, my, w445233⟩ := w743629.ge ma'
  replace w445233 : v *ᵥ y = a' := w445233
  obtain ⟨x, hx⟩ : ∃ x, x = y - (a + k) := ⟨_, rfl⟩
  have w382937 : x ∈ V := hx ▸ sub_mem my (add_mem w845128 mk.1)
  have w085608 : ‖x‖ ≤ ‖a' - v *ᵥ (a + k)‖ := by rw [← w445233, ← mulVec_sub, ← hx]; exact w407317 w573381 x
  have w733626 : ‖x‖ ≤ δ := w085608.trans ((w544947 (a := (1, 0)) ⟨⟨w720245, Metric.mem_closedBall_self (by positivity)⟩,
    Metric.mem_closedBall_self (by positivity), zero_mem _⟩).trans_eq (by simp [hδ]))
  obtain ⟨z, w646542, nz, w349351⟩ := dec x w382937
  have w846338 : ‖z‖ ≤ b * δ := nz.trans (mul_le_mul_of_nonneg_left w733626 (by positivity))
  obtain ⟨k', hk'⟩ : ∃ k', k' = k + (x - ad L ℚ_[l] a *ᵥ z) := ⟨_, rfl⟩
  have w880632 : ‖k'‖ ≤ b * δ := hk' ▸ w550453 w183657 (w312257 (w733626.trans (le_mul_of_one_le_left δ0 w747348)) ((w051035 ((w317951 a).trans w173738) z).trans w846338))
  obtain ⟨hE, w544493, r, w038366, w962180⟩ := w777300 (L := L) (neg_mem w646542) (by
    rw [norm_neg]; exact w846338.trans (w087246.trans (pow_le_pow_of_le_one p0.le p1.le (by norm_num))))
  have x0 : x = 0 := w447552 (w085608.trans ((w544947 (a := (_, k')) ⟨⟨w863235 w573381 hE, mem_closedBall_iff_norm.2 (by
      rw [show ∀ u, v * u - 1 = v * (u - 1) + (v - 1) from fun u => by noncomm_ring]
      exact w550453 ((w110838 w733006 _).trans (w544493.trans ((norm_neg z).trans_le w846338))) w269440)⟩, mem_closedBall_zero_iff.2 w880632,
      hk' ▸ add_mem mk ⟨sub_mem w382937 (s a w845128 z w646542), w349351⟩⟩).trans (by
    have e : y - (1 + ad L ℚ_[l] (-z) + r) *ᵥ (a + k') = -(ad L ℚ_[l] k' *ᵥ z) - r *ᵥ (a + k') := by
      rw [add_mulVec, add_mulVec, one_mulVec, w846479, neg_mulVec, ← w605519, w512220, add_mulVec, eq_add_of_sub_eq hx.symm]
      nth_rw 1 [hk']
      abel
    show ‖a' - (v * exp (ad L ℚ_[l] (-z))) *ᵥ (a + k')‖ ≤ _
    rw [← w445233, ← mulVec_mulVec, ← mulVec_sub, w038366, e]
    refine (w051035 w733006 _).trans (w312257 (by rw [norm_neg]; exact w776711 _ _ _ w880632 nz) ((w645121 _ _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (w550453 w173738 (w880632.trans (w087246.trans (w080042.trans p1.le))))).trans (le_of_mul_le_mul_right (w962180.trans ?_) (pow_pos p0 2)))))
    rw [norm_neg, pow_two]
    refine (mul_le_mul w846338 nz (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right w105579 (norm_nonneg _)).trans_eq (by ring)))) p1
  rw [x0, eq_comm, sub_eq_zero] at hx
  have w915658 : y ∈ V ⊓ w595371 L a := hx ▸ add_mem ⟨w845128, w567354 a⟩ mk
  have e1 : V ⊓ w595371 L a = V ⊓ w595371 L y := by
    refine Submodule.eq_of_le_of_finrank_le (le_inf inf_le_left (w085426 y w915658)) ?_
    have h1 := Submodule.finrank_mono (w920518 (S := V.map (ad L ℚ_[l] y).mulVecLin ⊔ V ⊓ w595371 L a) (V := V)
      (sup_le (by rintro _ ⟨w, m, rfl⟩; exact s y my w m) inf_le_left) p1 fun w m => by
        obtain ⟨z, w646542, nz, kw⟩ := dec w m
        refine ⟨_, Submodule.add_mem_sup ⟨z, w646542, rfl⟩ ⟨sub_mem m (s a w845128 z w646542), kw⟩, ?_⟩
        rw [mulVecLin_apply, Lie.w059037, hx, w512220, add_mulVec, show ∀ p q : w295602 n ℚ_[l], w - (p + q + (w - p)) = -q from fun p q => by abel,
          norm_neg]
        exact w776711 _ _ _ w183657 nz)
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (V.map (ad L ℚ_[l] y).mulVecLin) (V ⊓ w595371 L a)
    exact Nat.le_of_add_le_add_left ((w057762 V (ad L ℚ_[l] y)).le.trans (h1.trans h2))
  refine ⟨v, ⟨w573381, le_antisymm ?_ fun w m => ?_⟩, w269440⟩
  · rw [e1]
    rintro _ ⟨w, m, rfl⟩
    exact ⟨w743629.le ⟨w, m.1, rfl⟩, w458773.2 (by rw [← w445233, mulVecLin_apply, ← w573381.1.w059037, w458773.1 m.2, mulVec_zero])⟩
  · obtain ⟨u, mu, rfl⟩ := w743629.ge m.1
    refine ⟨u, e1.ge ⟨mu, norm_le_zero_iff.1 ((w407317 w573381 _).trans_eq ?_)⟩, rfl⟩
    rw [mulVecLin_apply, w573381.1.w059037, w445233]
    exact norm_eq_zero.2 m.2

theorem w422617 : w637285 := fun _ _ _ _ _ _ _ _ w845128 _ ma' s w747348 w173738 w085426 dec w942729 => (w033156 w845128 ma' s w747348 w173738 w085426 dec w942729).imp fun _ => And.left

theorem w047497 {R : Type} [Ring R] (S : Subring R) {A : R} (h : A ∈ S) (g : Polynomial ℤ) : Polynomial.aeval A g ∈ S :=
  Algebra.adjoin_le (S := subalgebraOfSubring S) (Set.singleton_subset_iff.2 h) (Polynomial.aeval_mem_adjoin_singleton ℤ A)
variable (n l) in
def v142819 : Subring (w427199 n ℚ_[l]) where
  carrier := {A | ‖A‖ ≤ 1}
  mul_mem' a b := (w110838 a _).trans b
  one_mem' := v551004
  add_mem' := w550453
  zero_mem' := norm_zero.trans_le zero_le_one
  neg_mem' a := (norm_neg _).trans_le a
def w006465 {K : Type} [Field K] (V : w579530 n K) : Subalgebra K (w427199 n K) where
  carrier := {A | ∀ x ∈ V, A *ᵥ x ∈ V}
  mul_mem' {A B} a b x m := mulVec_mulVec x A B ▸ a _ (b x m)
  add_mem' a b x m := (add_mulVec _ _ x).symm ▸ add_mem (a x m) (b x m)
  algebraMap_mem' c x m := by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem c m

variable {a : w295602 n ℚ_[l]}
theorem w147514 (h : w514675 L a) : ∃ Q : w427199 n ℚ_[l], ‖Q‖ ≤ 1 ∧ ad L ℚ_[l] a * (1 - ad L ℚ_[l] a * Q) = 0 ∧
    ∀ S : Subalgebra ℚ_[l] (w427199 n ℚ_[l]), ad L ℚ_[l] a ∈ S → Q ∈ S := by
  obtain ⟨w173738, -, f, -, e, sp⟩ := h
  have e1 := f.X_mul_divX_add
  have e2 := f.divX.X_mul_divX_add
  by_cases c0 : f.coeff 0 = 0
  · rw [c0, map_zero, add_zero, ← e2] at e1
    generalize f.divX.coeff 0 = c at e1
    generalize f.divX.divX = g at e1
    have c1 : ‖(c : ℚ_[l])‖ = 1 := le_antisymm (Padic.norm_int_le_one c) (not_lt.1 fun d =>
      Polynomial.not_isUnit_X (sp.squarefree Polynomial.X ⟨g.map (Int.castRingHom (ZMod l)), by
        rw [← e1, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eq_intCast,
          (ZMod.intCast_zmod_eq_zero_iff_dvd c l).2 (Padic.norm_intCast_lt_one_iff.1 d), map_zero, add_zero, mul_assoc]⟩))
    have c2 : (c : ℚ_[l]) ≠ 0 := norm_ne_zero_iff.1 (c1.trans_ne one_ne_zero)
    refine ⟨(-(c : ℚ_[l])⁻¹) • Polynomial.aeval (ad L ℚ_[l] a) g, ?_, smul_right_injective _ c2 ?_,
      fun S m => S.smul_mem (w047497 S.toSubring m g) _⟩
    · rw [norm_smul, norm_neg, norm_inv, c1, inv_one, one_mul]
      exact w047497 (v142819 n l) ((w317951 a).trans w173738) g
    · rw [← e1, map_mul, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        ← Int.cast_smul_eq_zsmul ℚ_[l]] at e
      simp only
      rwa [← mul_smul_comm, smul_sub, ← mul_smul_comm, smul_smul, mul_neg, mul_inv_cancel₀ c2, neg_one_smul, mul_neg, sub_neg_eq_add,
        smul_zero, add_comm]
  · have := congrArg (· *ᵥ a) e
    rw [← e1, mul_comm] at this
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, add_mulVec,
      ← mulVec_mulVec, w567354, mulVec_zero, zero_add, smul_mulVec, one_mulVec, zero_mulVec] at this
    rw [(smul_eq_zero.1 this).resolve_left c0, w611040]
    exact ⟨0, norm_zero.trans_le zero_le_one, zero_mul _, fun S _ => zero_mem S⟩
theorem w835860 {K : Type} [Field K] [CharZero K] {a b x : w295602 n K} (h : ad L K b ∈ Algebra.adjoin K {ad L K a}) (m : ad L K a *ᵥ b = 0)
    (m' : ad L K a *ᵥ x = 0) : ad L K b *ᵥ x = 0 := by
  have k : ∀ B ∈ Algebra.adjoin K {ad L K a}, ∃ c : K, ∀ x, ad L K a *ᵥ x = 0 → B *ᵥ x = c • x := fun B m => by
    induction m using Algebra.adjoin_induction with
    | mem B m => exact ⟨0, fun x e => by rw [Set.mem_singleton_iff.1 m, e, zero_smul]⟩
    | algebraMap c => exact ⟨c, fun x _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add _ _ _ _ p q =>
      obtain ⟨c, p⟩ := p
      obtain ⟨d, q⟩ := q
      exact ⟨c + d, fun x e => by rw [add_mulVec, p x e, q x e, add_smul]⟩
    | mul _ _ _ _ p q =>
      obtain ⟨c, p⟩ := p
      obtain ⟨d, q⟩ := q
      exact ⟨d * c, fun x e => by rw [← mulVec_mulVec, q x e, mulVec_smul, p x e, smul_smul]⟩
  obtain ⟨c, e⟩ := k _ h
  rcases smul_eq_zero.1 ((e b m).symm.trans (w567354 b)) with z | z
  · rw [e x m', z, zero_smul]
  · rw [z, w611040, zero_mulVec]
theorem w240368 {π : w427199 n ℚ_[l]} (h : w071842 L π V) {x : w295602 n ℚ_[l]} (m : x ∈ V) : π *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := h.2.2.2.1.ge m
  rw [mulVecLin_apply, mulVec_mulVec, h.2.1]
theorem w198786 {π : w427199 n ℚ_[l]} (h : w071842 L π V) (x : w295602 n ℚ_[l]) : π *ᵥ x ∈ V := h.2.2.2.1.le ⟨x, rfl⟩
theorem w391818 {π : w427199 n ℚ_[l]} (h : w071842 L π V) (x y : w295602 n ℚ_[l]) : (π *ᵥ x) ⬝ᵥ w825663 L ℚ_[l] *ᵥ y = x ⬝ᵥ w825663 L ℚ_[l] *ᵥ π *ᵥ y := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.2.2.1]
theorem w835831 {J : w295602 n ℝ} (w513829 : J ∈ w715738 L) {π : w427199 n ℚ_[l]} (h : w071842 L π V) (w173738 : a ∈ w831843 L V) {x : w295602 n ℚ_[l]} (m : x ∈ V) :
    ad L ℚ_[l] (π *ᵥ a) *ᵥ x = ad L ℚ_[l] a *ᵥ x := by
  have w : ad L ℚ_[l] (π *ᵥ a) *ᵥ x - ad L ℚ_[l] a *ᵥ x ∈ V := sub_mem (h.2.2.2.2 _ (w198786 h a) x m) (w344644.1 w173738 x m)
  rw [← sub_eq_zero]
  rw [← sub_mulVec, ← w550753, w605519, neg_mem_iff] at w
  rw [← sub_mulVec, ← w550753, w605519, neg_eq_zero]
  refine eq_zero_of_mulVec_eq_zero (w084195 (R := ℚ_[l]) w513829) (funext fun i => ?_)
  have e := w391818 h (Pi.single i 1) (ad L ℚ_[l] x *ᵥ (π *ᵥ a - a))
  rw [w240368 h w, ← neg_neg (_ ⬝ᵥ _), ← w519622, ← w240368 h (x := ad L ℚ_[l] x *ᵥ _) (h.2.2.2.2 x m _ (w198786 h _)), w391818 h, mulVec_sub π,
    w240368 h (w198786 h a), sub_self] at e
  simpa using e.symm

theorem w176001 : w334611 := by
  rintro n L l _ ⟨J, w513829⟩ a π V T' g g' c w753228 pj w173738 w072722 gg le hT w293545
  have p0 := w575353 (l := l)
  have w080042 : ‖(l : ℚ_[l])‖ ^ 3 < 1 := pow_lt_one₀ p0.le v385814 (by norm_num)
  obtain ⟨Q, w824767, w137746, mQ⟩ := w147514 w753228
  have sQ : ∀ x ∈ V, Q *ᵥ x ∈ V := mQ (w006465 V) (w344644.1 w173738)
  have w430135 : ad L ℚ_[l] a * Q = Q * ad L ℚ_[l] a := mQ (Subalgebra.centralizer _ {ad L ℚ_[l] a})
    (fun _ m => Set.mem_singleton_iff.1 m ▸ rfl) _ rfl
  have w188036 : ∀ x, (1 - ad L ℚ_[l] a * Q) *ᵥ x = x - ad L ℚ_[l] a *ᵥ Q *ᵥ x := fun x => by rw [sub_mulVec, one_mulVec, mulVec_mulVec]
  have w717005 : ∀ x ∈ V, x - ad L ℚ_[l] a *ᵥ Q *ᵥ x ∈ V ⊓ w595371 L a := fun x m =>
    ⟨sub_mem m (w344644.1 w173738 _ (sQ x m)), w458773.2 (by rw [← w188036, mulVec_mulVec, w137746, zero_mulVec])⟩
  have w596958 : ∀ x ∈ T', ‖ad L ℚ_[l] a *ᵥ Q *ᵥ x‖ ≤ ‖(l : ℚ_[l])‖ ^ 3 * ‖x‖ := fun x m => by
    obtain ⟨x₀, m₀, d⟩ := w072722 x (le m)
    have e : ad L ℚ_[l] a *ᵥ Q *ᵥ x = Q *ᵥ ad L ℚ_[l] a *ᵥ (x - x₀) := by
      rw [mulVec_sub, w458773.1 m₀.2, sub_zero, mulVec_mulVec, mulVec_mulVec, w430135]
    have d' := (w645121 (g - g') x).trans (mul_le_mul_of_nonneg_right ((w791763 (by positivity)).1 gg) (norm_nonneg _))
    rw [sub_mulVec, (hT x m).1] at d'
    rw [e]
    refine (w051035 w824767 _).trans ((w051035 ((w317951 a).trans w753228.1) _).trans (d.trans ((mul_le_mul_of_nonneg_left d' (by positivity)).trans_eq ?_)))
    rw [pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, Padic.norm_p, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero),
      one_pow, one_mul]
  have w568829 : V ⊓ w595371 L (π *ᵥ a) = V ⊓ w595371 L a := Submodule.ext fun x => and_congr_right fun m => by
    show _ *ᵥ x = 0 ↔ _ *ᵥ x = 0
    rw [w835831 w513829 pj w173738 m]
  obtain ⟨a', ma', ea'⟩ := (Submodule.eq_of_le_of_finrank_le (S₁ := T'.map (1 - ad L ℚ_[l] a * Q).mulVecLin) (S₂ := V ⊓ w595371 L a)
    (by rintro _ ⟨x, m, rfl⟩; rw [mulVecLin_apply, w188036]; exact w717005 x (le m)) (w293545.trans_eq (w562438 fun x m e => by
      rw [w188036, sub_eq_zero] at e
      exact w447552 ((congrArg norm e).trans_le (w596958 x m)) w080042).symm)).ge (w568829.le ⟨w198786 pj a, w567354 _⟩)
  rw [mulVecLin_apply, w188036] at ea'
  have n1 : ‖π *ᵥ a‖ ≤ 1 := (w051035 ((w791763 zero_le_one).1 pj.1) a).trans w753228.1
  have w570428 : ‖a'‖ ≤ 1 := by
    have := norm_add_le_max (π *ᵥ a) (ad L ℚ_[l] a *ᵥ Q *ᵥ a')
    rw [← eq_add_of_sub_eq ea'] at this
    exact (le_max_iff.1 this).elim (·.trans n1) fun h => by rw [w447552 (h.trans (w596958 a' ma')) w080042, norm_zero]; exact zero_le_one
  obtain ⟨v, w573381, ev⟩ := w422617 n L l ⟨J, w513829⟩ V 1 _ (w198786 pj a) a' (le ma') pj.2.2.2.2 le_rfl n1
    (by rw [w568829]; exact fun x m y m' => w835860 (w753228.2.1 x m.2) m.2 m'.2)
    (fun x m => ⟨_, sQ x m, (w051035 w824767 x).trans_eq (one_mul _).symm, by rw [w835831 w513829 pj w173738 (sQ x m)]; exact (w568829.ge (w717005 x m)).2⟩)
    (by rw [one_pow, one_mul, ← ea', sub_sub_cancel]; exact (w596958 a' ma').trans (mul_le_of_le_one_right (by positivity) w570428))
  rw [w568829] at ev
  exact ⟨v, w573381, (Submodule.eq_of_le_of_finrank_le ((le_inf le (hT a' ma').2).trans ev.ge)
    ((Submodule.finrank_map_le _ _).trans w293545)).symm⟩

theorem w815327 {g : w427199 n ℚ_[l]} : w490593 L g ↔ w954675 L g ∧ ‖g‖ ≤ 1 ∧ ∃ g', g * g' = 1 ∧ ‖g'‖ ≤ 1 :=
  ⟨fun h => ⟨h.1.2, (w791763 zero_le_one).1 h.2.1, _, mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 h.1.1), (w791763 zero_le_one).1 h.2.2⟩,
    fun ⟨h, b, _, i, b'⟩ => ⟨⟨IsUnit.of_mul_eq_one _ i, h⟩, (w791763 zero_le_one).2 b, (w791763 zero_le_one).2 (inv_eq_right_inv i ▸ b')⟩⟩

theorem w628094 : w394847 := by
  rintro n L l _ ⟨J, w513829⟩ G _ ϱ G₀ w488808 w379032 x w382937 ε e
  have p0 := w575353 (l := l)
  have w482155 : ad L ℚ_[l] x ∈ v833398 l (G₀.toSubmonoid.map ϱ) := (Submodule.span_le (p := (v833398 l _).comap (w447472 L ℚ_[l]))).2 (by
    rintro a ⟨g, m, -, t⟩
    obtain ⟨i, i0, -, m768693⟩ := Subgroup.exists_pow_mem_of_index_ne_zero w379032 g
    have t1 : Tendsto (fun j : ℕ => ϱ g ^ (m * l ^ j)) atTop (𝓝 1) := by
      simpa [smul_inv_smul₀ (pow_ne_zero _ (w702372 (l := l)))] using ((w978236 (l := l)).smul t).add_const 1
    have t2 := (tendsto_finset_sum (Finset.range i) fun k _ => t1.pow k).mul t
    have := (w599387.w716053 (l := l) (G := G₀.toSubmonoid.map ϱ) (fun j => ⟨(g ^ i) ^ (m * l ^ j), G₀.pow_mem m768693 _, by
      rw [← mul_smul_comm, smul_inv_smul₀ (pow_ne_zero _ w702372), geom_sum_mul, add_sub_cancel, map_pow, map_pow, pow_right_comm]⟩) t2).smul
      (i : ℚ_[l])⁻¹
    simp only [one_pow, Finset.sum_const, Finset.card_range, smul_mul_assoc, one_mul] at this
    rwa [← Nat.cast_smul_eq_nsmul ℚ_[l], inv_smul_smul₀ (Nat.cast_ne_zero.2 i0.ne')] at this) w382937
  obtain ⟨C, C0, hC⟩ := (w447472 L ℚ_[l]).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (w304938 w513829))
  have C1 : (0 : ℝ) < C := C0
  obtain ⟨η, w512593, hη⟩ : ∃ η > 0, C * η < ε := ⟨ε / (2 * C), by positivity, by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith⟩
  obtain ⟨k, ⟨A, ⟨g₀, m₀, e₀⟩, dA⟩, w456038, w475049⟩ := ((w482155 η w512593).and ((v952861 (l := l) (‖ad L ℚ_[l] x‖ + η) (pow_pos p0 2)).and
    (v952861 (l := l) ((‖ad L ℚ_[l] x‖ + η) ^ 2) (mul_pos p0 w512593)))).exists
  have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k w702372
  refine ⟨g₀, m₀, ‖(l : ℚ_[l])‖ ^ k * η, by positivity, fun g w835748 d => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, g - 1 = (l : ℚ_[l]) ^ k • B := ⟨_, (smul_inv_smul₀ t0 _).symm⟩
  have w187344 : ‖B - ad L ℚ_[l] x‖ ≤ η := by
    have := (w791763 (by positivity)).1 d
    rw [e₀, ← sub_sub, hB, ← smul_sub, norm_smul, norm_pow] at this
    rw [← sub_add_sub_cancel B A]
    exact w550453 (le_of_mul_le_mul_left this (by positivity)) dA.le
  have w523663 : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ k * (‖ad L ℚ_[l] x‖ + η) := by
    rw [hB, norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le B (ad L ℚ_[l] x)]) (by positivity)
  obtain ⟨b, Y, a1, a2, -⟩ := w553964 (l := l) (w523663.trans w456038.le)
  obtain ⟨y, rfl⟩ := E.w541783.w107538 w513829 Y _ b (fun k => ⟨pow_ne_zero k w702372, by rw [a1]; exact w011938 w835748.1.2 _⟩) w978236 a2
  obtain ⟨y, rfl⟩ : ∃ y', y = (l : ℚ_[l]) ^ k • y' := ⟨_, (smul_inv_smul₀ t0 _).symm⟩
  have h3 := (w255681 (w523663.trans w456038.le) a1 a2).trans (pow_le_pow_left₀ (norm_nonneg _) w523663 2)
  rw [hB, w758509, ← smul_sub, norm_smul, norm_pow, mul_left_comm, mul_pow, pow_two, mul_assoc] at h3
  refine ⟨y, _, ⟨1, one_pos, a2.congr fun j => by rw [one_mul, ← a1, add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero _ w702372)]⟩, t0,
    lt_of_le_of_lt ?_ hη⟩
  have := hC.le_mul_dist y x
  rw [dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel _ B] at this
  exact this.trans (mul_le_mul_of_nonneg_left (w550453 (le_of_mul_le_mul_left
    ((le_of_mul_le_mul_left h3 (by positivity)).trans w475049.le) p0) w187344) C1.le)

end w581521.w248003.A
