import P.M68904

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.v441415
open Matrix Finset w753068 w508236
open L (w605519 w343292 w758509 w611040 w447472)
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {T : Submodule K (w295602 n K)} (R : w288919 L T) {e : w427199 n K} {s y : w295602 n K} {i : ℤ}
  {k β : Fin R.m}

theorem w707046 (a b c : w295602 n K) : ad L K a *ᵥ ad L K b *ᵥ c = ad L K (ad L K a *ᵥ b) *ᵥ c + ad L K b *ᵥ ad L K a *ᵥ c := by
  rw [w343292, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
include R in
theorem w579066 (t : s ∈ T) (m : y ∈ T) : y ∈ wt L s 0 := w719129.2 (by rw [(R.w648953 s t).1 y m, Int.cast_zero, zero_smul])
theorem v887234 (t : s ∈ T) (h : R.α k s = i) : R.z k ∈ wt L s i := w719129.2 (h ▸ ((R.w648953 s t).2 k).1)
theorem w084346 (t : s ∈ T) {c : ℕ} : w873665 L c s ↔ ∀ k, ∃ i : ℤ, |i| ≤ c ∧ R.α k s = i :=
  ⟨fun z k => by
    by_contra! o
    exact (R.w314679 k).1 ((R.w314679 k).2.1.symm.trans (w421579.w800385 z (R.π k *ᵥ · = 0) (mulVec_zero _)
      (fun x y a b => by rw [mulVec_add, a, b, add_zero]) (fun j m y b => w420254 R k t b (o j (abs_le.2 m))) _)),
  fun h => top_unique fun y _ => v509008 R _ (le_biSup (wt L s) (i := 0) (by simp) (w579066 R t (R.dec y).1)) fun k _ =>
    let ⟨_, a, b⟩ := h k; le_biSup (wt L s) (abs_le.1 a) (v887234 R t b)⟩
theorem w219048 (h : w943200 L e) (w : e *ᵥ y = y) (z : ad L K y * e = 0) : y = 0 := by
  obtain v | v := h.2.2.2.2 (_ ⊓ LinearMap.ker (LinearMap.mulRight K e ∘ₗ w447472 L K)) inf_le_left fun b y m => by
    rw [w605519, mulVec_mulVec, show ad L K y * e = 0 from m.2, zero_mulVec, neg_zero]; exact zero_mem _
  · exact v.le ⟨⟨y, w⟩, z⟩
  · obtain ⟨b, o⟩ := h.2.2.2.1
    exact (o (v.ge ⟨b, rfl⟩).2).elim
theorem w059037 (h : w943200 L e) (w : e *ᵥ s = s) (w' : e *ᵥ y = y) : e *ᵥ ad L K s *ᵥ y = ad L K s *ᵥ y := by
  rw [mulVec_mulVec, ← h.2.2.1 s w, ← mulVec_mulVec, w']
theorem w908345 (k : Fin R.m) : R.c k ∈ T := (R.co k).1
theorem w929975 (k j : Fin R.m) : R.α j (R.c k) = R.A k j := ((R.co k).2.2 j).1
structure w947202 (e : w427199 n K) : Prop where
  w942729 : w943200 L e
  sl : R.w812906 e
  w337609 : w957932 R e
  w571971 : ∀ k, e *ᵥ R.z k = R.z k → e *ᵥ R.z (R.w571971 k) = R.z (R.w571971 k) ∧ w873665 L 2 (R.c k) ∧ ∀ j, j ≠ k → j ≠ R.w571971 k → |R.A k j| ≤ 1
open Classical in
def H (e : w427199 n K) : Finset (Fin R.m) := univ.filter fun k => e *ᵥ R.z k = R.z k
def M (e : w427199 n K) (β : Fin R.m) : ℕ := ∑ j ∈ H R e, (R.A β j).natAbs ^ 2
variable {R}
theorem w883187 : k ∈ H R e ↔ e *ᵥ R.z k = R.z k := by simp [H]
theorem v399358 : (H R e).card ≤ n := (card_le_univ _).trans ((Fintype.card_fin _).trans_le (w508236.card R))
theorem w123005 (w : e *ᵥ R.z β = R.z β) : 0 < M R e β ∧ M R e β ≤ n * n ^ 2 :=
  ⟨sum_pos' (fun _ _ => zero_le) ⟨β, w883187.2 w, by rw [(R.co β).2.1]; norm_num⟩, (sum_le_card_nsmul _ _ (n ^ 2) fun j _ =>
    Nat.pow_le_pow_left (by have := abs_le.1 ((R.co β).2.2 j).2; omega) 2).trans (Nat.mul_le_mul_right _ v399358)⟩
variable [CharZero K] (h : w947202 R e)
theorem w964983 (k j : Fin R.m) : R.A (R.w571971 k) j = -R.A k j ∧ R.A j (R.w571971 k) = -R.A j k :=
  ⟨Int.cast_injective (α := K) (by rw [Int.cast_neg, ← w929975, ← w929975, w288919.c, w893947, w605519, map_neg, w288919.c]),
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← w929975, ← w929975, ((R.w648953 _ (w908345 R j)).2 k).2])⟩
include h
theorem w947202.w022064 (w : e *ᵥ y = y) (o : R.π k *ᵥ y ≠ 0) : e *ᵥ R.z k = R.z k := (h.w337609.2 k).resolve_right fun z => o (by
  obtain ⟨c, q⟩ := w217106 R k y
  rw [← w, mulVec_mulVec, v407508 R k (A := R.π k * e) fun a m => by
    rw [mul_assoc, ← h.sl.1 a m, ← mul_assoc, w025120 R k m, smul_mul_assoc], ← mulVec_mulVec, ← q, mulVec_smul, ← mulVec_mulVec, z,
    mulVec_zero, smul_zero])
theorem w947202.ex (t : s ∈ T) (w : e *ᵥ y = y) (m : y ∈ wt L s i) (w253539 : y ≠ 0) (i0 : i ≠ 0) : ∃ k, e *ᵥ R.z k = R.z k ∧
    ∀ s ∈ T, ∀ i j : ℤ, y ∈ wt L s i → R.α k s = j → i = j := by
  obtain ⟨k, o⟩ : ∃ k, R.π k *ᵥ y ≠ 0 := by
    by_contra! o
    exact smul_ne_zero (Int.cast_ne_zero.2 i0) w253539 ((w719129.1 m).symm.trans
      ((R.w648953 s t).1 y (v509008 R T (R.dec y).1 fun k z => (z (o k)).elim)))
  exact ⟨k, h.w022064 w o, fun s t i j m q => by_contra fun z => o (w420254 R k t m fun p => z (Int.cast_injective (p.symm.trans q)))⟩
omit [CharZero K] in
theorem w947202.v751435 (w : e *ᵥ R.z k = R.z k) (t : s ∈ T) : R.α k (e *ᵥ s) = R.α k s := by
  have := congrArg (· *ᵥ s) (h.w942729.2.2.1 _ w)
  simp only [← mulVec_mulVec] at this
  rw [w605519, ((R.w648953 _ (h.w337609.1 s t)).2 k).1, w605519 (R.z k), ((R.w648953 s t).2 k).1, mulVec_neg, mulVec_smul, w, neg_inj] at this
  exact smul_left_injective K (R.w314679 k).1 this
omit [CharZero K] in
theorem w947202.v130047 (t : s ∈ T) (q : ∀ k, e *ᵥ R.z k = R.z k → R.α k s = 0) : ad L K s * e = 0 := w231635 fun y => by
  rw [← mulVec_mulVec, zero_mulVec]
  exact v080706 R h.w337609 (LinearMap.ker (ad L K s).mulVecLin) (R.w648953 s t).1
    (fun k w => ((R.w648953 s t).2 k).1.trans (by rw [q k w, zero_smul])) y
theorem w947202.up (w : e *ᵥ R.z β = R.z β) (o : ad L K (R.z β) *ᵥ R.z k ≠ 0) (d : k ≠ R.w571971 β) : ∃ δ,
    (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) ∧ (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  have a : ∀ s ∈ T, ad L K s *ᵥ ad L K (R.z β) *ᵥ R.z k = (R.α k s + R.α β s) • ad L K (R.z β) *ᵥ R.z k := fun s t => by
    rw [w707046, ((R.w648953 s t).2 k).1, ((R.w648953 s t).2 β).1, w758509, smul_mulVec, mulVec_smul, add_smul, add_comm]
  obtain ⟨δ, z⟩ : ∃ δ, R.π δ *ᵥ ad L K (R.z β) *ᵥ R.z k ≠ 0 := by
    by_contra! z
    exact d (R.inj _ _ fun s t => (eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 ((a s t).symm.trans ((R.w648953 s t).1 _
      (v509008 R T (R.dec _).1 fun k w => (w (z k)).elim)))).resolve_right o)).trans ((R.w648953 s t).2 β).2.symm)
  exact ⟨δ, fun s t => smul_left_injective K z ((v180813 R t δ _).symm.trans (by rw [a s t, mulVec_smul])),
    fun w' => h.w022064 (w059037 h.w942729 w w') z⟩
theorem w947202.up' (w : e *ᵥ R.z β = R.z β) (a : R.A β k = -1) : ∃ δ,
    (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) ∧ (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  have d : k ≠ R.w571971 β := fun q => by rw [q, (w964983 β β).2, (R.co β).2.1] at a; omega
  refine h.up w (fun o => (R.w314679 k).1 ?_) d
  have c : ad L K (R.c β) *ᵥ R.z k = -R.z k := by rw [((R.w648953 _ (w908345 R β)).2 k).1, w929975, a]; simp
  have b : ad L K (R.z β) *ᵥ ad L K (R.z (R.w571971 β)) *ᵥ R.z k = -R.z k := by rw [w707046, o, mulVec_zero, add_zero, ← c, w288919.c]
  have := congrArg (ad L K (R.z β) *ᵥ ·) (h.sl.2.1 _ k (h.w571971 β w).1 d fun q => by rw [q, w893947, (R.co β).2.1] at a; omega)
  rw [w707046, b, ← w288919.c, w707046, c, ((R.w648953 _ (w908345 R β)).2 _).1, ((R.w648953 _ (w908345 R β)).2 _).2, v224196, w758509, smul_mulVec, mulVec_neg,
    mulVec_zero] at this
  have : (4 : K) • ad L K (R.z (R.w571971 β)) *ᵥ R.z k = 0 := by linear_combination (norm := module) -this
  rwa [(smul_eq_zero.1 this).resolve_left (by norm_num), mulVec_zero, zero_eq_neg] at b
theorem w947202.w785338 (w : e *ᵥ R.z β = R.z β) (k : Fin R.m) : ∃ δ, (∀ s ∈ T, R.α δ s = R.α k s - R.A β k * R.α β s) ∧
    (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  obtain rfl | d := eq_or_ne k β
  · exact ⟨R.w571971 k, fun s t => by rw [((R.w648953 s t).2 k).2, (R.co k).2.1]; push_cast; ring, fun _ => (h.w571971 k w).1⟩
  obtain rfl | d' := eq_or_ne k (R.w571971 β)
  · exact ⟨β, fun s t => by rw [((R.w648953 s t).2 β).2, (w964983 β β).2, (R.co β).2.1]; push_cast; ring, fun _ => w⟩
  obtain a | a | a : R.A β k = -1 ∨ R.A β k = 0 ∨ R.A β k = 1 := by have := abs_le.1 ((h.w571971 β w).2.2 k d d'); omega
  · exact (h.up' w a).imp fun δ q => ⟨fun s t => by rw [q.1 s t, a]; push_cast; ring, q.2⟩
  · exact ⟨k, fun s t => by rw [a]; simp, id⟩
  · exact (h.up' (h.w571971 β w).1 (by rw [(w964983 β k).1, a])).imp fun δ q =>
      ⟨fun s t => by rw [q.1 s t, a, ((R.w648953 s t).2 β).2]; push_cast; ring, q.2⟩
theorem w947202.v233583 (w : e *ᵥ R.z β = R.z β) (t : s ∈ T) {v : Fin R.m → ℤ} (q : ∀ k, R.α k s = v k) :
    2 * ∑ j ∈ H R e, R.A β j * v j = v β * M R e β := by
  choose σ a b using h.w785338 w
  have c : ∀ j, R.A β (σ j) = -R.A β j := fun j => Int.cast_injective (α := K) (by
    rw [← w929975, a j _ (w908345 R β), w929975, v224196]; push_cast; ring)
  have d : ∀ j, v (σ j) = v j - R.A β j * v β := fun j => Int.cast_injective (α := K) (by rw [← q, a j s t, q, q]; push_cast; rfl)
  have := sum_involution (s := H R e) (f := fun j => R.A β j * (2 * v j - R.A β j * v β)) (fun j _ => σ j)
    (fun j _ => by simp only [c, d]; ring) (fun j _ o z => o (by
      have := c j; rw [z] at this; simp only [show R.A β j = 0 by omega, zero_mul])) (fun j m => w883187.2 (b j (w883187.1 m)))
    fun j _ => R.inj _ _ fun s t => by rw [a _ s t, a j s t, c]; push_cast; ring
  rw [← sub_eq_zero, ← this, M, Nat.cast_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [Nat.cast_pow, Int.natAbs_sq]; ring
theorem w947202.v124797 (P : Fin R.m → Prop) (w : e *ᵥ R.z k = R.z k) (p : P k) (q : ∀ β γ, e *ᵥ R.z β = R.z β → e *ᵥ R.z γ = R.z γ →
    ¬ P β → P γ → ad L K (R.z β) *ᵥ R.z γ = 0) (w' : e *ᵥ R.z β = R.z β) : P β := by_contra fun o => by
  have m : ∀ y, y ∈ ⨅ β, ⨅ _ : e *ᵥ R.z β = R.z β ∧ ¬ P β, LinearMap.ker (ad L K (R.z β)).mulVecLin ↔
      ∀ β, e *ᵥ R.z β = R.z β ∧ ¬ P β → ad L K y *ᵥ R.z β = 0 := fun y => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, w605519 y, neg_eq_zero]
  obtain v | v := h.w942729.2.2.2.2 (_ ⊓ _) inf_le_left fun b y ⟨⟨x, u⟩, z⟩ => ⟨⟨_, w059037 h.w942729 (by rw [mulVec_mulVec, h.w942729.1])
      (by rw [← u, mulVecLin_apply, mulVec_mulVec, h.w942729.1])⟩, (m _).2 fun β p => by
    replace z := (m y).1 z
    have : ∀ x, (ad L K (R.z β) * ad L K y).mulVecLin x = ad L K y *ᵥ ad L K (R.z β) *ᵥ x := fun x => by
      rw [w707046, z β p, w611040, zero_mulVec, zero_add, mulVec_mulVec, mulVecLin_apply]
    rw [w605519, w605519 _ y, mulVec_neg, neg_neg, mulVec_mulVec]
    refine v080706 R h.w337609 (LinearMap.ker (mulVecLin _)) (fun s t => (this s).trans ?_) (fun γ w => ?_) b
    · rw [w605519 _ s, ((R.w648953 s t).2 β).1, mulVec_neg, mulVec_smul, z β p, smul_zero, neg_zero]
    · by_cases c : P γ
      · exact (this _).trans (by rw [q β γ p.1 w p.2 c, mulVec_zero])
      · rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec, z γ ⟨w, c⟩, mulVec_zero]⟩
  · exact (R.w314679 k).1 (v.le ⟨⟨_, w⟩, (m _).2 fun β c => by rw [w605519, q β k c.1 w c.2 p, neg_zero]⟩)
  · have := (m _).1 (v.ge ⟨_, w059037 h.w942729 w' (h.w571971 β w').1⟩).2 β ⟨w', o⟩
    rw [((R.w648953 _ (R.co β).1).2 β).1, smul_eq_zero] at this
    exact this.elim (fun z => two_ne_zero ((v224196 R β).symm.trans z)) (R.w314679 β).1
theorem w947202.w283547 (w : e *ᵥ R.z k = R.z k) (t : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, |u k| ≤ 1 ∧ R.α k s = u k) :
    ∃ β, e *ᵥ R.z β = R.z β ∧ u β = 0 := by
  by_contra! o
  have a := fun β => h.v124797 (β := β) (fun j => j = k ∨ j = R.w571971 k) w (.inl rfl) fun β γ b c p p' => by_contra fun z => by
    obtain ⟨δ, d, d'⟩ := h.up b z fun r => p (by
      rw [← w893947 R β, ← r]; exact p'.elim (fun x => .inr (by rw [x])) fun x => .inl (by rw [x, w893947]))
    have : u δ = u γ + u β := Int.cast_injective (α := K) (by rw [Int.cast_add, ← (q δ).2, d s t, (q γ).2, (q β).2])
    have := abs_le.1 (q δ).1; have := abs_le.1 (q γ).1; have := abs_le.1 (q β).1
    have := o δ (d' c); have := o γ c; have := o β b
    omega
  have := LinearMap.finrank_le_finrank_of_injective (f := R.α k ∘ₗ (LinearMap.range e.mulVecLin ⊓ T).subtype)
    ((injective_iff_map_eq_zero _).2 fun ⟨x, ⟨b, m⟩, t⟩ z => Subtype.ext (w219048 h.w942729
      (show e *ᵥ x = x by rw [← m, mulVecLin_apply, mulVec_mulVec, h.w942729.1]) (h.v130047 t fun j w => (a j w).elim (· ▸ z) fun r => by
        rw [r, ((R.w648953 x t).2 k).2, neg_eq_zero]; exact z)))
  have := h.sl.2.2.trans this
  simp at this
theorem w947202.top {μ a : w295602 n K} (t : μ ∈ T) (z : w873665 L 1 μ) (o : e *ᵥ μ ≠ 0) (ta : a ∈ T) {v : Fin R.m → ℤ} (q : ∀ k, R.α k a = v k) :
    ∃ x ∈ T, ∃ u : Fin R.m → ℤ, x - e *ᵥ x = μ - e *ᵥ μ ∧ (∀ k, |u k| ≤ 1 ∧ R.α k x = u k) ∧
      (∃ k, e *ᵥ R.z k = R.z k ∧ u k ≠ 0) ∧ ∀ k, e *ᵥ R.z k = R.z k → 0 ≤ v k * u k := by
  obtain ⟨u, ⟨x, t, a1, a2, a3⟩, m⟩ := Set.exists_max_image {u : Fin R.m → ℤ | ∃ x ∈ T, x - e *ᵥ x = μ - e *ᵥ μ ∧
      (∀ k, |u k| ≤ 1 ∧ R.α k x = u k) ∧ ∃ k, e *ᵥ R.z k = R.z k ∧ u k ≠ 0} (fun u => ∑ j ∈ H R e, u j * v j)
    ((Set.finite_Icc (fun _ => -1) fun _ => 1).subset fun u ⟨_, _, _, a, _⟩ =>
      ⟨fun k => (abs_le.1 (a k).1).1, fun k => (abs_le.1 (a k).1).2⟩) (by
      choose u a using (w084346 R t).1 z
      refine ⟨u, μ, t, rfl, a, ?_⟩
      by_contra! w
      exact o (w219048 h.w942729 (by rw [mulVec_mulVec, h.w942729.1]) (h.v130047 (h.w337609.1 μ t) fun k p => by
        rw [h.v751435 p t, (a k).2, w k p, Int.cast_zero])))
  refine ⟨x, t, u, a1, a2, a3, fun β w => by_contra fun l => ?_⟩
  have := m (fun j => u j - R.A β j * u β) ⟨x - (u β : K) • R.c β, sub_mem t (T.smul_mem _ (w908345 R β)), by
    rw [mulVec_sub, mulVec_smul, w288919.c, w059037 h.w942729 w (h.w571971 β w).1, sub_sub_sub_cancel_right, a1], fun k => ⟨by
      obtain ⟨δ, d, -⟩ := h.w785338 w k
      have : u δ = u k - R.A β k * u β := Int.cast_injective (α := K) (by
        rw [← (a2 δ).2, d x t, (a2 k).2, (a2 β).2]; push_cast; rfl)
      exact (congrArg abs this).ge.trans (a2 δ).1, by rw [map_sub, map_smul, (a2 k).2, w929975, smul_eq_mul]; push_cast; ring⟩, β, w, fun z => l (by
      simp only [(R.co β).2.1] at z; rw [show u β = 0 by omega, mul_zero])⟩
  simp only [sub_mul, sum_sub_distrib, mul_right_comm _ (u β), ← sum_mul] at this
  have k := congrArg (· * u β) (h.v233583 w ta q)
  have p := mul_neg_of_neg_of_pos (not_le.1 l) (Int.natCast_pos.2 (w123005 w).1)
  nlinarith
theorem w947202.mul (t : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, |u k| ≤ 1 ∧ R.α k s = u k) : ∃ g ∈ T, e *ᵥ g = g ∧
    w873665 L (n * (2 * (n * n ^ 2).factorial * n)) g ∧ ∀ k, e *ᵥ R.z k = R.z k → R.α k g = ((n * n ^ 2).factorial * u k : ℤ) := by
  choose! w hw using fun β (m : β ∈ H R e) => Nat.dvd_factorial (w123005 (w883187.1 m)).1 (w123005 (w883187.1 m)).2
  have g : ∑ β ∈ H R e, ((2 * w β * u β : ℤ) : K) • R.c β ∈ T := sum_mem fun β _ => T.smul_mem _ (w908345 R β)
  have a : ∀ k, R.α k (∑ β ∈ H R e, ((2 * w β * u β : ℤ) : K) • R.c β) = (∑ β ∈ H R e, 2 * w β * u β * R.A β k : ℤ) := fun k => by
    simp only [map_sum, map_smul, w929975, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  refine ⟨_, g, by
    rw [mulVec_sum]
    exact sum_congr rfl fun β m => by rw [mulVec_smul, w288919.c, w059037 h.w942729 (w883187.1 m) (h.w571971 β (w883187.1 m)).1], (w084346 R g).2 fun k => ⟨_,
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * (n * n ^ 2).factorial * 1 * n : ℤ) fun β m => ?_).trans ?_), a k⟩,
    fun k p => (a k).trans (congrArg _ (mul_right_cancel₀ (Int.natCast_pos.2 (w123005 p).1).ne' ?_))⟩
  · rw [abs_mul, abs_mul, abs_mul, abs_two, Nat.abs_cast]
    gcongr
    exacts [Nat.le_of_dvd (Nat.factorial_pos _) (Dvd.intro_left _ (hw β m).symm), (q β).1, ((R.co β).2.2 k).2]
  · rw [nsmul_eq_mul, mul_one]; push_cast; gcongr; exact v399358
  · rw [← h.v233583 p g a, mul_assoc, ← h.v233583 p t fun k => (q k).2]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun β m => ?_
    have := congrArg (2 * w β * u β * ·) (h.v233583 (w883187.1 m) (w908345 R k) (w929975 R k))
    simp only [mul_sum] at this
    rw [hw β m, Nat.cast_mul]
    exact ((sum_congr rfl fun j _ => by ring).trans this).trans (by ring)
omit h

theorem v202846 (w770129 : w374916) : w390190 := fun n => ⟨n * (2 * (n * n ^ 2).factorial * n), fun c hc L K _ _ T R e μ a d w942729 sl t z o ta a0 w986238 w276667 => by
  have := (w770129 n n L L K T R e e e d d ⟨w942729, w942729, w942729.1, rfl, fun a => (w942729.2.2.1 _ (by rw [mulVec_mulVec, w942729.1])).symm⟩ sl).2.2
  have h : w947202 R e := ⟨w942729, sl, ⟨this.1, fun k => (this.2 k).1⟩, fun k => (this.2 k).2.2⟩
  have id : e * e = e ∧ eᵀ * w825663 L K = w825663 L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0) :=
    ⟨w942729.1, w942729.2.1, fun a w => ⟨w942729.2.2.1 a w, w219048 w942729 w⟩⟩
  choose v _ q using (w084346 R ta).1 w276667
  obtain ⟨x, w370229, u, ex, w705934, ⟨k, w, w273140⟩, w293545⟩ := h.top t z o ta q
  have w571971 : ∀ s ∈ T, ∀ (u : Fin R.m → ℤ), (∀ k, R.α k s = u k) → ∀ k, u (R.w571971 k) = -u k := fun s t u q k =>
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← q, ← q, ((R.w648953 s t).2 k).2])
  by_cases A : ∃ β, e *ᵥ R.z β = R.z β ∧ v β = 0 ∧ u β = 1
  · obtain ⟨β, b, w277002, w747348⟩ := A
    have m := v887234 R ta (w277002 ▸ q β)
    refine ⟨a, x, _, _, False, ⟨⟨id, ⟨w986238, b, b, h.v130047 (sub_mem w370229 (h.w337609.1 x w370229)) fun k p => by rw [map_sub, h.v751435 p w370229, sub_self], a0,
      (R.w314679 β).1⟩, ⟨w276667, (w084346 R w370229).2 fun k => ⟨_, (w705934 k).1.trans (by norm_num), (w705934 k).2⟩, w579066 R ta w370229, m, m⟩,
      fun y i j p p1 p2 w253539 i0 => ?_, fun _ => v887234 R w370229 (w747348 ▸ (w705934 β).2), False.elim⟩, ⟨ta, w370229, ⟨β, rfl⟩, ⟨β, rfl⟩, .inl ex⟩,
      ta, w986238, a0, w276667⟩, fun i y m _ => ⟨fun z => z ▸ m, fun l => w535509 l m⟩⟩
    obtain ⟨k, w, f⟩ := h.ex ta p p1 w253539 i0
    rw [f a ta i _ p1 (q k), f x w370229 j _ p2 (w705934 k).2]
    exact ⟨(w705934 k).1, fun _ => w293545 k w⟩
  have B : ∀ β, e *ᵥ R.z β = R.z β → v β = 0 → u β = 0 := fun β b w277002 => by
    have : u β ≠ 1 := fun z => A ⟨β, b, w277002, z⟩
    have : -u β ≠ 1 := fun z => A ⟨_, (h.w571971 β b).1, by rw [w571971 a ta v q, w277002, neg_zero], (w571971 x w370229 u (fun k => (w705934 k).2) β).trans z⟩
    have := abs_le.1 (w705934 β).1
    omega
  obtain ⟨β, b, w277002⟩ := h.w283547 w w370229 w705934
  obtain ⟨g, tg, eg, w683415, w466850⟩ := h.mul w370229 w705934
  have N : (0 : ℤ) < (n * n ^ 2).factorial := Int.natCast_pos.2 (Nat.factorial_pos _)
  have w586492 : g ≠ 0 := fun z => mul_ne_zero N.ne' w273140 (Int.cast_eq_zero.1 ((w466850 k w).symm.trans (by rw [z, map_zero])))
  have b' := h.w571971 β b
  have w747348 : u (R.w571971 β) = 0 := by rw [w571971 x w370229 u fun k => (w705934 k).2, w277002, neg_zero]
  have w382967 : e *ᵥ R.c β = R.c β := w059037 w942729 b b'.1
  have z0 : ∀ k, e *ᵥ R.z k = R.z k → u k = 0 → R.z k ∈ wt L g 0 := fun k w z => v887234 R tg (by rw [w466850 k w, z, mul_zero])
  replace w683415 := w421579.w767015 w683415 hc
  refine ⟨g, R.c β, _, _, True, ⟨⟨id, ⟨eg, b, b'.1, by rw [w382967, sub_self, w611040, zero_mul], w586492, (R.w314679 β).1⟩,
    ⟨w683415, b'.2.1, w579066 R tg (w908345 R β), z0 β b w277002, z0 _ b'.1 w747348⟩, fun y i j p p1 p2 w253539 i0 => ⟨?_, fun o => (o trivial).elim⟩,
    fun o => (o trivial).elim, fun _ => ⟨w382967, v887234 R (w908345 R β) ((R.co β).2.1 ▸ w929975 R β β), v887234 R (w908345 R β) (by
      rw [w929975, (w964983 β β).2, (R.co β).2.1]), rfl, (n * n ^ 2).factorial, fun y i p p1 w253539 => or_iff_not_imp_left.2 fun i0 => ?_⟩⟩,
    ⟨tg, w908345 R β, ⟨β, rfl⟩, ⟨_, rfl⟩, .inr w382967⟩, tg, eg, w586492, w683415⟩, fun i y m p => ?_⟩
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 w253539 i0
    rw [f g tg i _ p1 (w466850 k w)] at i0
    rw [f _ (w908345 R β) j _ p2 (w929975 R β k)]
    exact b'.2.2 k (fun r => i0 (by rw [r, w277002, mul_zero])) fun r => i0 (by rw [r, w747348, mul_zero])
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 w253539 i0
    rw [f g tg i _ p1 (w466850 k w)] at i0 ⊢
    rw [abs_mul, abs_of_pos N, (w705934 k).1.antisymm (Int.one_le_abs (right_ne_zero_of_mul i0)), mul_one]
  · have f : ∀ k, R.π k *ᵥ y ≠ 0 → v k = i := fun k o => by_contra fun z =>
      o (w420254 R k ta m fun r => z (Int.cast_injective ((q k).symm.trans r)))
    exact ⟨fun z => v509008 R _ (w579066 R tg (R.dec y).1) fun k o => z0 k (h.w022064 p o) (B k (h.w022064 p o) ((f k o).trans z)),
      fun l => v509008 R _ (w535509 le_rfl (w579066 R tg (R.dec y).1)) fun k o => w535509 (mul_nonpos_of_nonneg_of_nonpos N.le
        (((f k o).trans_le l).eq_or_lt.elim (fun z => (B k (h.w022064 p o) z).le)
          (nonpos_of_mul_nonneg_right (w293545 k (h.w022064 p o))))) (v887234 R tg (w466850 k (h.w022064 p o)))⟩⟩
end w581521.w608183.v441415
