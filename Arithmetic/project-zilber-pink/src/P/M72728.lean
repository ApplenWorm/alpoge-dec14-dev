import P.M88383

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.v441415
open Matrix Finset w753068 w508236
open L (w954675 w605519 w758509 w198395)
open LinearMap (range)
variable {n n' : ℕ} {L : w148367 n} (L' : w148367 n') {K : Type} [Field K] (v : Val K) {T Q : Submodule K (w295602 n K)} (R : w288919 L T)
  (e : w427199 n K) (ψ : Matrix (Fin n') (Fin n) K) (B S : ℝ) {x y : w295602 n K} {k : Fin R.m} {s : ℝ} {g : GL (Fin n) K}

structure w997872 : Prop where
  hy : w947202 R e
  w603763 : ψ * e = ψ ∧ ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ
  w902116 : R.w892023 v e ψ B ∧ R.w892023 v e e B ∧ R.w161820 v ψ B ∧ ∀ k, w779333 v B (R.π k)
  nu : 1 ≤ B ∧ B < S ∧ 1 ≤ B * v.ν 2
  gp : ∀ k, S * v558972 v (R.z k) < v558972 v (ψ *ᵥ R.z k) → S ^ 3 * v558972 v (R.z k) ≤ v558972 v (ψ *ᵥ R.z k)
open Classical in
def U : Finset (Fin R.m) := univ.filter fun k => S * v558972 v (R.z k) < v558972 v (ψ *ᵥ R.z k)
def w141433 : w295602 n K := ∑ β ∈ U v R ψ S, R.c β
def P : Submodule K (w295602 n K) := range e.mulVecLin ⊓ lo L (w141433 v R ψ S) 0
variable {L' v R e ψ B S}
theorem v633381 : k ∈ U v R ψ S ↔ S * v558972 v (R.z k) < v558972 v (ψ *ᵥ R.z k) := by simp [U]
theorem w592850 : w141433 v R ψ S ∈ T := sum_mem fun β _ => w908345 R β
theorem w691979 (k : Fin R.m) : R.α k (w141433 v R ψ S) = (∑ β ∈ U v R ψ S, R.A β k : ℤ) := by simp only [w141433, map_sum, w929975, Int.cast_sum]
theorem v703851 : w873665 L (n * n) (w141433 v R ψ S) := (w084346 R w592850).2 fun k => ⟨_, (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (n : ℤ)
  fun β _ => ((R.co β).2.2 k).2).trans (by
    rw [nsmul_eq_mul]; push_cast; gcongr; exact (card_le_univ _).trans ((Fintype.card_fin _).trans_le (w508236.card R)))), w691979 k⟩
theorem w575652 (h : w943200 L e) : y ∈ range e.mulVecLin ↔ e *ᵥ y = y :=
  ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, h.1], fun m => ⟨y, m⟩⟩
theorem w389049 (h : w943200 L e) (a : x ∈ P v R e ψ S) : (∀ w ∈ range e.mulVecLin, ad L K x *ᵥ w ∈ range e.mulVecLin) ∧
    ∀ w ∈ P v R e ψ S, ad L K x *ᵥ w ∈ P v R e ψ S :=
  have := fun w m => (w575652 h).2 (w059037 (y := w) h ((w575652 h).1 a.1) ((w575652 h).1 m))
  ⟨this, fun w m => ⟨this w m.1, w938762 a.2 m.2⟩⟩
variable [CharZero K]
theorem w670872 (σ : K ≃+* K) (i : ∀ x, v.ν (σ x) = v.ν x) (p : ψ.map σ = ψ) (t : ∀ s, σ ∘ s ∈ T ↔ s ∈ T) :
    σ ∘ w141433 v R ψ S = w141433 v R ψ S := by
  have b : ∀ x y, σ ∘ (ad L K x *ᵥ y) = ad L K (σ ∘ x) *ᵥ (σ ∘ y) := fun x y => by rw [w828134, w600122]
  have u : ∀ s ∈ T, ∃ s' ∈ T, s = σ ∘ s' := fun s m =>
    have : s = σ ∘ σ.symm ∘ s := funext fun k => by simp
    ⟨_, (t _).1 (this ▸ m), this⟩
  have a : ∀ k, ∀ s ∈ T, ad L K (σ ∘ s) *ᵥ (σ ∘ R.z k) = σ (R.α k s) • (σ ∘ R.z k) := fun k s m => by
    rw [← b, ((R.w648953 s m).2 k).1, w421579.w921474]
  have o : ∀ k, σ ∘ R.z k ≠ 0 := fun k z => (R.w314679 k).1 (w421579.w296646 σ (z.trans (w421579.v098781 σ).symm))
  choose τ l w using fun k => (w454046 R (y := σ ∘ R.z k) fun s m => let ⟨s', m', q⟩ := u s m; ⟨_, q ▸ a k s' m'⟩).resolve_left
    fun m => (R.w314679 k).1 ((R.w314679 k).2.1.symm.trans ((R.w314679 k).2.2.2 _ ((t _).1 m)))
  have c : ∀ k, ∀ s ∈ T, R.α (τ k) (σ ∘ s) = σ (R.α k s) := fun k s m => smul_left_injective K (o k) (show _ • _ = _ • _ by
    rw [← a k s m, ← w, mulVec_smul, ((R.w648953 _ ((t s).2 m)).2 _).1, smul_comm])
  have m : ∀ {n} (y : w295602 n K), v558972 v (σ ∘ y) = v558972 v y := fun y => iSup_congr fun k => i _
  rw [show σ ∘ w141433 v R ψ S = ∑ β ∈ U v R ψ S, σ ∘ R.c β from funext fun k => by simp [w141433]]
  refine sum_bijective τ (Finite.injective_iff_bijective.1 fun j k q => R.inj _ _ fun s m => σ.injective (by
    rw [← c j s m, q, c k s m])) (fun k => ?_) fun k _ => ?_
  · rw [v633381, v633381, ← m, ← m (ψ *ᵥ R.z k), w828134, p, ← w, mulVec_smul, w583950, w583950, mul_left_comm,
      mul_lt_mul_iff_right₀ (v.ν.pos fun z => o k (by rw [← w, z, zero_smul]))]
  · have q : σ ∘ R.c k = (l (R.w571971 k) * l k) • R.c (τ k) := by
      rw [w288919.c, b, ← w, ← w, R.inj (τ (R.w571971 k)) (R.w571971 (τ k)) fun s m => by
        obtain ⟨s, m', rfl⟩ := u s m
        rw [c _ s m', ((R.w648953 _ m).2 _).2, c k s m', ((R.w648953 s m').2 k).2, map_neg], mulVec_smul, w758509, smul_mulVec, smul_smul, w288919.c]
    have := c k _ (w908345 R k)
    rw [q, map_smul, v224196, v224196, map_ofNat, smul_eq_mul, mul_eq_right₀ two_ne_zero] at this
    rw [q, this, one_smul]
variable (h : w997872 L' v R e ψ B S)
include h
theorem w997872.w524161 : (∀ k ∈ U v R ψ S, e *ᵥ R.z k = R.z k) ∧ ∀ k, e *ᵥ R.z k = R.z k → (k ∈ U v R ψ S ↔ 0 < ∑ β ∈ U v R ψ S, R.A β k) := by
  obtain ⟨w971503, w175482, w643057⟩ := h.nu
  have S1 := w971503.trans_lt w175482
  have a : ∀ k ∈ U v R ψ S, e *ᵥ R.z k = R.z k := fun k m => (h.hy.w337609.2 k).resolve_right fun z => (v633381.1 m).not_ge (w539718 (by
    rw [← h.w603763.1, ← mulVec_mulVec, z, mulVec_zero]
    exact fun i => v.ν.map_zero.trans_le (mul_nonneg (by positivity) w586902)) (mul_nonneg (by positivity) w586902))
  refine ⟨a, fun k => h.hy.w524161 (fun k m => ⟨a k m, fun m' => ?_⟩) fun β k δ w w' q b c d => ?_⟩
  · have p := (mul_le_mul (h.gp k (v633381.1 m)) (v633381.1 m').le (mul_nonneg (by positivity) w586902) w586902).trans
      (w444673 (h.w902116.1.1 k (a k m)) (by positivity))
    have q := w643057.trans (mul_le_mul_of_nonneg_left (((congrArg v.ν (v224196 R k)).ge.trans (w658188 (w908345 R k) k)).trans w501032) (by positivity))
    have := mul_le_mul_of_nonneg_left q (show 0 ≤ S ^ 4 by positivity)
    have := mul_le_mul_of_nonneg_left p (show 0 ≤ B by positivity)
    have := pow_le_pow_right₀ S1.le (show 2 ≤ 4 by norm_num)
    nlinarith
  · obtain ⟨l, p, p'⟩ := h.hy.v383748 w q
    have a1 : v.ν l * v558972 v (ψ *ᵥ R.z δ) ≤ S * v558972 v (R.z β) * (S * v558972 v (R.z k)) := by
      rw [← w583950, ← mulVec_smul, ← p, ← w, mulVec_mulVec, h.w603763.2, ← mulVec_mulVec, w]
      exact w501032.trans (mul_le_mul (not_lt.1 (mt v633381.2 b)) (not_lt.1 (mt v633381.2 c)) w586902 (mul_nonneg (by positivity) w586902))
    have a2 : v558972 v (R.z k) ≤ v.ν l * (v558972 v (R.z (R.w571971 β)) * v558972 v (R.z δ)) := by
      rw [p', w583950]; exact mul_le_mul_of_nonneg_left w501032 (v.ν.nonneg l)
    have a3 := w444673 (h.w902116.2.1.1 β w) (by positivity)
    rw [w, (h.hy.w571971 β w).1] at a3
    have w560602 : 0 < S ^ 2 * (v.ν l * v558972 v (R.z δ)) := mul_pos (by positivity) (mul_pos (v.ν.pos fun z => (R.w314679 k).1 (by
      rw [p', z, zero_smul])) (w285094 (R.w314679 δ).1))
    have := mul_le_mul_of_nonneg_left (h.gp δ (v633381.1 d)) (v.ν.nonneg l)
    have := mul_le_mul_of_nonneg_left a2 (mul_nonneg (sq_nonneg S) (w586902 (v := v) (y := R.z β)))
    have := mul_lt_mul_of_pos_left (a3.trans_lt w175482) w560602
    nlinarith
theorem w997872.v751435 : e *ᵥ w141433 v R ψ S = w141433 v R ψ S := by
  rw [w141433, mulVec_sum]; exact sum_congr rfl fun β m => w059037 h.hy.w942729 (h.w524161.1 β m) (h.hy.w571971 β (h.w524161.1 β m)).1
theorem w997872.v918797 (m : y ∈ P v R e ψ S) : ∀ k ∈ U v R ψ S, R.π k *ᵥ y = 0 := fun k w => by_contra fun o =>
  ((h.w524161.2 k (h.w524161.1 k w)).1 w).not_ge (w900421 w592850 w691979 m.2 o)
theorem w997872.v424999 : w071842 (P v R e ψ S) (e - ∑ β ∈ U v R ψ S, R.π β) := ⟨fun y => v509008 R ((P v R e ψ S).comap (mulVecLin _)) (by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, sum_mulVec, sum_eq_zero (s := U v R ψ S)
      fun k _ => (R.w314679 k).2.2.2 _ (R.dec y).1, sub_zero]
    exact ⟨⟨_, rfl⟩, w535509 le_rfl (w579066 R w592850 (h.hy.w337609.1 _ (R.dec y).1))⟩) fun k _ => by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, sum_mulVec]
    by_cases m : k ∈ U v R ψ S
    · rw [sum_eq_single_of_mem k m fun j _ q => (R.w314679 k).2.2.1 j q, (R.w314679 k).2.1, h.w524161.1 k m, sub_self]; exact zero_mem _
    rw [sum_eq_zero fun j q => (R.w314679 k).2.2.1 j fun z => m (z ▸ q), sub_zero]
    obtain w | w := h.hy.w337609.2 k <;> rw [w]
    exacts [⟨⟨_, w⟩, w535509 (not_lt.1 (mt (h.w524161.2 k w).2 m)) (v887234 R w592850 (w691979 k))⟩, zero_mem _],
  fun y m => by rw [sub_mulVec, sum_mulVec, sum_eq_zero (h.v918797 m), sub_zero, (w575652 h.hy.w942729).1 m.1]⟩
omit [CharZero K] in
theorem w997872.low (m : ∀ k ∈ U v R ψ S, R.π k *ᵥ y = 0) (p : 0 ≤ s) (a : v080436 v s y) : v080436 v (S * (B * s)) (ψ *ᵥ y) := by
  obtain ⟨w971503, w175482, -⟩ := h.nu
  have S1 := w971503.trans_lt w175482
  have := h.w902116.1.2 _ (R.dec y).1 (B * s) (by positivity) fun k _ => (w658188 (R.dec y).1 k).trans
    (w539718 (w992891 h.w902116.2.2.2 w971503 p a) (by positivity))
  rw [mulVec_mulVec, h.w603763.1] at this
  rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y), mulVec_add, mulVec_sum]
  refine (w502688 this (by gcongr)).add (w833782 _ (by positivity) fun k _ => w502688 w748211 ?_)
  by_cases w : k ∈ U v R ψ S
  · rw [m k w, mulVec_zero]; exact w539718 (fun i => v.ν.map_zero.trans_le (by positivity)) (by positivity)
  have := w539718 ((h.w902116.2.2.2 k).v821038 a (by positivity) p) (by positivity)
  obtain ⟨c, q⟩ := w217106 R k y
  rw [← q, w583950] at this
  rw [← q, mulVec_smul, w583950]
  exact (mul_le_mul_of_nonneg_left (not_lt.1 (mt v633381.2 w)) (v.ν.nonneg c)).trans ((mul_left_comm _ _ _).trans_le (by gcongr))
theorem w997872.w305471 (l : Q ≤ range e.mulVecLin) (a : ∀ y ∈ Q, ∀ s, 0 ≤ s → v080436 v s y → v080436 v (S * (B * s)) (ψ *ᵥ y)) :
    w623087 v ((B / S) ^ 2) Q (lo L (w141433 v R ψ S) 0) ∧ Module.finrank K Q ≤ Module.finrank K (P v R e ψ S) := by
  obtain ⟨w971503, w175482, -⟩ := h.nu
  have S1 := w971503.trans_lt w175482
  have r : (B / S) ^ 2 < 1 := pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).2 w175482) two_ne_zero
  have b : ∀ y ∈ Q, ∀ s, 0 ≤ s → v080436 v s y → v080436 v ((B / S) ^ 2 * s) (y - (e - ∑ β ∈ U v R ψ S, R.π β) *ᵥ y) := fun y m s p q => by
    rw [sub_mulVec, (w575652 h.hy.w942729).1 (l m), sub_sub_cancel, sum_mulVec]
    refine w833782 _ (by positivity) fun k w => w502688 w748211 (le_of_mul_le_mul_left ?_ (show 0 < S ^ 3 by positivity))
    have := w539718 (h.w902116.2.2.1 k y _ (by positivity) (a y m s p q)) (by positivity)
    obtain ⟨c, t⟩ := w217106 R k y
    rw [← t, mulVec_smul, w583950] at this
    rw [← t, w583950, mul_left_comm]
    exact ((mul_le_mul_of_nonneg_left (h.gp k (v633381.1 w)) (v.ν.nonneg c)).trans this).trans_eq (by field_simp)
  refine ⟨fun y m s p q => ⟨_, (h.v424999.1 y).2, ?_, b y m s p q⟩, LinearMap.finrank_le_finrank_of_injective
    (f := (mulVecLin _).restrict fun y _ => h.v424999.1 y) ((injective_iff_map_eq_zero _).2 fun y z => Subtype.ext (by_contra fun o => ?_))⟩
  · simpa only [sub_sub_cancel] using w548899 q (w502688 (b y m s p q) (mul_le_of_le_one_left p r.le))
  · have := b y y.2 _ w586902 w748211
    rw [show _ *ᵥ y.1 = 0 from congrArg Subtype.val z, sub_zero] at this
    exact (mul_lt_of_lt_one_left (w285094 o) r).not_ge (w539718 this (mul_nonneg (sq_nonneg _) w586902))
theorem w997872.v745273 (m : k ∈ U v R ψ S) (a : x ∈ P v R e ψ S) : (∀ y ∈ P v R e ψ S, w141433 v R ψ S ⬝ᵥ w825663 L K *ᵥ ad L K x *ᵥ y = 0) ∧
    ∀ g ∈ w598796 L (range e.mulVecLin), g ∈ w598796 L (P v R e ψ S) → w141433 v R ψ S ⬝ᵥ w825663 L K *ᵥ g.1 *ᵥ x = w141433 v R ψ S ⬝ᵥ w825663 L K *ᵥ x := by
  have t : ∀ y, w141433 v R ψ S ⬝ᵥ w825663 L K *ᵥ y = w219224 R k * ((ad L K y * e).trace - (ad L K y * (e - ∑ β ∈ U v R ψ S, R.π β)).trace) :=
    fun y => by
      rw [mul_sub (ad L K y), trace_sub, sub_sub_cancel, Finset.mul_sum, trace_sum, Finset.mul_sum, w141433, sum_dotProduct]
      exact sum_congr rfl fun β w => by rw [w117445, h.hy.w219224 (h.w524161.1 β w) (h.w524161.1 k m)]
  have j : w071842 (range e.mulVecLin) e := ⟨fun y => ⟨y, rfl⟩, fun y => (w575652 h.hy.w942729).1⟩
  have b := w389049 h.hy.w942729 a
  exact ⟨fun y w => by rw [t, j.w059037 b.1 (w389049 h.hy.w942729 w).1, h.v424999.w059037 b.2 (w389049 h.hy.w942729 w).2, sub_self, mul_zero],
    fun g p q => by rw [t, t, j.w391106 p b.1, h.v424999.w391106 q b.2]⟩
theorem w997872.w749805 (d : (w825663 L K).det ≠ 0) (m : y ∈ range e.mulVecLin) (a : ∀ x ∈ P v R e ψ S, y ⬝ᵥ w825663 L K *ᵥ x = 0) :
    y ∈ lo L (- -w141433 v R ψ S) (-1) := (neg_neg (w141433 v R ψ S)).symm ▸ w065835 d w592850 w691979 fun x w => by
  rw [← (w575652 h.hy.w942729).1 m, mulVec_mulVec, ← h.hy.w942729.2.1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w198395]
  exact a _ ⟨⟨x, rfl⟩, w396320 (h.hy.w942729.2.2.1 _ h.v751435).symm w⟩
theorem w997872.w504903 (m : y ∈ range e.mulVecLin) (a : ∀ x ∈ P v R e ψ S, ∀ w ∈ P v R e ψ S, y ⬝ᵥ w825663 L K *ᵥ ad L K x *ᵥ w = 0) :
    ∑ k, R.π k *ᵥ y ∈ range e.mulVecLin ∧ ∀ x ∈ P v R e ψ S, (∑ k, R.π k *ᵥ y) ⬝ᵥ w825663 L K *ᵥ x = 0 := by
  refine ⟨sum_mem fun k _ => ?_, fun x w => ?_⟩
  · obtain ⟨c, q⟩ := w217106 R k y
    by_cases o : R.π k *ᵥ y = 0
    · rw [o]; exact zero_mem _
    · rw [← q]; exact Submodule.smul_mem _ _ ⟨_, h.hy.w022064 ((w575652 h.hy.w942729).1 m) o⟩
  rw [← (Function.Involutive.bijective (w893947 R)).sum_comp, sum_dotProduct]
  refine sum_eq_zero fun k _ => (w794211 k y x).trans ?_
  by_cases o : R.π k *ᵥ x = 0
  · rw [o, mulVec_zero, dotProduct_zero]
  obtain ⟨c, q⟩ := w217106 R k x
  have b := h.hy.w022064 ((w575652 h.hy.w942729).1 w.1) o
  have := a (R.c k) ⟨⟨_, w059037 h.hy.w942729 b (h.hy.w571971 k b).1⟩, w535509 le_rfl (w579066 R w592850 (w908345 R k))⟩ _
    ⟨⟨_, b⟩, w535509 (w900421 w592850 w691979 w.2 o) (v887234 R w592850 (w691979 k))⟩
  rw [((R.w648953 _ (w908345 R k)).2 k).1, v224196, mulVec_smul, dotProduct_smul, smul_eq_zero] at this
  rw [← q, mulVec_smul, dotProduct_smul, this.resolve_left two_ne_zero, smul_zero]
omit h
theorem w018338 {c : ℕ} {r r' : ℝ} (p : w265173 L v c Q x r g) (l : r ≤ r') : w265173 L v c Q x r' g :=
  let ⟨s, a, b, q⟩ := p; ⟨s, a, b, fun g m => let ⟨y, m, t, w⟩ := q g m; ⟨y, m, w502688 t l, w⟩⟩

set_option maxHeartbeats 600000 in
theorem w580833 (w770129 : w374916) (w902116 : w641763) (fa : w350316) (un : w981869) (w217802 : w643235) : w703898 := by
  intro n n'
  obtain ⟨c₀, w902116⟩ := w902116 n n'
  refine ⟨c₀ + n * n + 3 ^ (n + n + 1), fun c hc => ?_⟩
  have h3 := Nat.le_of_add_right_le hc
  replace hc := Nat.le_of_add_left_le hc
  obtain ⟨C₃, w902116⟩ := w902116 c (by omega)
  obtain ⟨C₁, fa⟩ := fa c
  obtain ⟨C₂, un⟩ := un c
  obtain ⟨_, w217802⟩ := w217802 c
  refine ⟨(C₃ + 1) * ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1)), fun L L' K _ _ T T' R R' v b e e' ψ pd i j l => ?_⟩
  obtain ⟨w277002, d, ok⟩ := w747348 pd.ok.1
  replace ok := ok C₃
  have w490702 : b ≤ b ^ (C₃ + 1) := le_self_pow₀ w277002 C₃.succ_ne_zero
  have w932599 : b ^ C₃ ≤ b ^ (C₃ + 1) := pow_le_pow_right₀ w277002 C₃.le_succ
  rw [pow_mul] at l ⊢
  generalize b ^ (C₃ + 1) = B at *
  have w971503 := w277002.trans w490702
  have w857491 : ∀ {k k'}, k ≤ k' → B ^ k ≤ B ^ k' := pow_le_pow_right₀ w971503
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ s ^ 3 ^ (n + n + 1) = v.ν (ψ i j) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (v.ν.nonneg _) (by positivity)⟩
  have w053045 : B ^ (C₁ + 2 * C₂ + 2) < s := lt_of_pow_lt_pow_left₀ _ s0 (by rwa [hs, ← pow_mul])
  have s1 := ((one_le_pow₀ w971503).trans_lt w053045).le
  obtain ⟨k, kl, gp⟩ := w938749 (Sum.elim (fun k => v558972 v (ψ *ᵥ R.z k) / v558972 v (R.z k)) fun k => v558972 v (ψ *ᵥ R'.z k) / v558972 v (R'.z k)) s1
  have w831177 : (s ^ 3 ^ k) ^ 3 ≤ v.ν (ψ i j) := by
    rw [← hs, ← pow_mul, ← pow_succ]
    have := w508236.card R; have := w508236.card R'
    simp only [Fintype.card_sum, Fintype.card_fin] at kl
    exact pow_le_pow_right₀ s1 (Nat.pow_le_pow_right three_pos (by omega))
  have w763186 : s ≤ s ^ 3 ^ k := le_self_pow₀ s1 (by positivity)
  generalize s ^ 3 ^ k = S at *
  replace w053045 := w053045.trans_le w763186
  have w175482 : B < S := (le_self_pow₀ w971503 (by omega)).trans_lt w053045
  have S1 := w971503.trans_lt w175482
  have w942729 := pd.w603763.1.1
  have G : ∀ T T' (R : w288919 L T) (R' : w288919 L T'), w544874 L' R v R' c b e e' ψ → (∀ k, S < v558972 v (ψ *ᵥ R.z k) / v558972 v (R.z k) →
      S ^ 3 ≤ v558972 v (ψ *ᵥ R.z k) / v558972 v (R.z k)) → w997872 L' v R e ψ B S := fun T T' R R' pd gp => by
    have hy := (w770129 n n' L L' K T R e e' ψ d (w747348 pd.ok.2).2.1 pd.w603763.1 pd.w603763.2.1).2.2
    have m : ∀ {m} (φ : Matrix (Fin m) (Fin n) K), R.w892023 v e φ (b ^ C₃) → R.w892023 v e φ B := fun φ a =>
      ⟨fun i w j k => (a.1 i w j k).trans w932599, fun s t r p q => w502688 (a.2 s t r p q) (by gcongr)⟩
    have := w902116 L L' K T T' R R' v b e e' ψ pd
    obtain ⟨x, q⟩ := Nat.dvd_factorial two_pos (show 2 ≤ 2 * c by have := ok.1; omega)
    refine ⟨⟨w942729, pd.w603763.2.1, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩, ⟨pd.w603763.1.2.2.1, pd.w603763.1.2.2.2.2⟩,
      ⟨m ψ this.1, m e this.2.1, fun k y s p q => w502688 (pd.w236842.2.2.2.2.1 k y s p q) (by gcongr),
        fun k => w277820 (pd.w236842.2.2.1 k) w490702⟩, ⟨w971503, w175482, ok.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
      fun k a => (le_div_iff₀ (w285094 (R.w314679 k).1)).1 (gp k ((lt_div_iff₀ (w285094 (R.w314679 k).1)).2 a))⟩
    rw [q, Nat.cast_mul, mul_assoc, map_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (v.ν.nonneg _) (w421579.w265827 ((isIntegral_natCast _).mul (.det fun _ _ => isIntegral_intCast _)))
  have h := G T T' R R' pd fun k => gp (.inl k)
  have h' := G T' T R' R ⟨pd.ok, ⟨pd.w603763.1, pd.w603763.2.2, pd.w603763.2.1⟩, pd.w236842.1, pd.w236842.2.1, pd.w236842.2.2.2.1, pd.w236842.2.2.1, pd.w236842.2.2.2.2.2,
    pd.w236842.2.2.2.2.1⟩ fun k => gp (.inr k)
  have w276667 : w873665 L c (w141433 v R ψ S) := w421579.w767015 v703851 (by omega)
  have la := w502688 ((w902116 L L' K T T' R R' v b e e' ψ pd).2.2 _ w592850 w276667) w932599
  have la' := w502688 la (le_self_pow₀ w971503 (Nat.succ_ne_zero 1))
  replace w217802 := (w217802 n L K v b pd.ok.1).1
  have sub : Lie.Sub L (range e.mulVecLin) := fun x p y q => (w575652 w942729).2 (w059037 w942729 ((w575652 w942729).1 p) ((w575652 w942729).1 q))
  have w828161 := (w575652 w942729).2 h.v751435
  have r1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ S1
  have w810203 : B ^ C₁ * (B / S) ^ 2 ≤ S⁻¹ := by
    rw [div_pow, ← mul_div_assoc, ← pow_add, div_le_iff₀ (by positivity), pow_two, inv_mul_cancel_left₀ (by positivity)]
    exact (w857491 (by omega)).trans w053045.le
  have w383021 := (un n L K v _ ((w747348 ok).2.2 1) _ _ S⁻¹ w276667 la' sub w828161 (by positivity) (r1.le.trans (one_le_pow₀ w971503))).2
  have w851666 := (un n L K v _ ((w747348 ok).2.2 1) _ _ _ (w915675 w276667) (fun k => (v.ν.map_neg _).trans_le (la' k)) sub (neg_mem w828161)
    (by positivity) le_rfl).1
  replace fa := fun Q => fa n L K v B ok _ _ _ (fun _ => Q) {0} w276667 la sub w828161 (sq_nonneg _) (w810203.trans_lt r1) rfl
  clear w902116 un G gp w770129
  obtain ⟨β, m⟩ : (U v R ψ S).Nonempty := by_contra fun o => by
    have := h.low (y := Pi.single j 1) (fun k m => (o ⟨k, m⟩).elim) one_pos.le (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i
    rw [mulVec_single_one, mul_one] at this
    exact (w831177.trans this).not_gt (by nlinarith [mul_pos (one_pos.trans S1) (one_pos.trans S1)])
  have w : ∀ u, w265173 L v c (range e.mulVecLin) (w141433 v R ψ S) S⁻¹ u → ∀ y s, 0 ≤ s → v080436 v s y → v080436 v s (u.1 *ᵥ y) := fun u p y s q t => by
    simpa using ((w277820 (w383021 u p).2.1 (mul_inv_le_one_of_le₀ ((pow_mul B _ _).ge.trans ((w857491 (by omega)).trans w053045.le))
      (by positivity))).add w770000).v821038 t one_pos.le q
  have key : ∀ Q ≤ range e.mulVecLin, (∀ x ∈ Q, ∀ y ∈ Q, ad L K x *ᵥ y ∈ Q) → (∀ y ∈ Q, ∀ s, 0 ≤ s → v080436 v s y →
      v080436 v (S * (B * s)) (ψ *ᵥ y)) → Module.finrank K (P v R e ψ S) ≤ Module.finrank K Q →
      ∃ u ∈ w598796 L (range e.mulVecLin), (P v R e ψ S).map u.1.mulVecLin = Q ∧ v080436 v B (u.1 *ᵥ w141433 v R ψ S) ∧
        ∀ a' ∈ range e.mulVecLin, v080436 v (B * B) a' → (∀ y ∈ Q, (u.1 *ᵥ w141433 v R ψ S - a') ⬝ᵥ w825663 L K *ᵥ y = 0) →
        ∃ u u', w265173 L v c (range e.mulVecLin) (w141433 v R ψ S) S⁻¹ u ∧ w265173 L v c (range e.mulVecLin) (-w141433 v R ψ S)
          (B ^ ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1))) u' ∧ a' = (u * u').1 *ᵥ w141433 v R ψ S := fun Q a1 a2 a3 w560602 => by
    obtain ⟨u, p, q⟩ := fa Q fun i z => by obtain rfl : i = 0 := z; exact ⟨a1, a2, (h.w305471 a1 a3).1, w560602⟩
    replace p := w018338 p w810203
    have p' := (w383021 u p).2.2.1
    have t : u ∈ w598796 L (range e.mulVecLin) := ⟨w217802 (w383021 u p).1, fun y m => (w383021 u p).2.2.2.1.le ⟨y, m, rfl⟩,
      fun y m => (w383021 _ p').2.2.2.1.le ⟨y, m, rfl⟩⟩
    refine ⟨u, t, q 0 rfl, w u p _ _ (by positivity) la, fun a' m l z => ?_⟩
    have m' : w141433 v R ψ S - u⁻¹.1 *ᵥ a' ∈ range e.mulVecLin := sub_mem w828161 (t.2.2 a' m)
    obtain ⟨u', p', f⟩ := w851666 _ ⟨m', h.w749805 d m' fun x o => by
      rw [← w835748 t.1, mulVec_sub, w554971]; exact z _ ((q 0 rfl).le ⟨x, o, rfl⟩)⟩ (w548899 la' (w _ p' _ _ (by positivity) (pow_two B ▸ l)))
    refine ⟨u, u', p, w018338 p' ?_, by rw [v665522, ← neg_neg (u'.1 *ᵥ _), ← mulVec_neg, f, neg_add_eq_sub, sub_sub_cancel_left, neg_neg, w554971]⟩
    rw [← pow_mul, ← pow_add]
    exact w857491 ((by omega : _ ≤ C₁ + 2 * C₂ + 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  clear w383021 w851666 fa w
  have lw := fun y m s => h.low (y := y) (s := s) (h.v918797 m)
  refine ⟨w141433 v R ψ S, S⁻¹, ⟨w592850, fun z => ((h.w524161.2 β (h.w524161.1 β m)).1 m).ne' (Int.cast_eq_zero.1 ((w691979 β).symm.trans (by
    rw [z, map_zero]))), h.v751435, w276667, fun σ i _ => w670872 σ i⟩, by positivity, ?_, ?_, fun 𝒜 is g o => ?_⟩
  · rw [← hs, inv_pow]
    exact (inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ s0 w763186 _).trans (pow_le_pow_right₀ S1.le hc)) (by positivity)).trans
      (one_le_pow₀ w971503)
  · obtain ⟨u, t, q, l, f⟩ := key (P v R' e ψ S) inf_le_left (fun x a => (w389049 w942729 a).2) (fun y m s => h'.low (h'.v918797 m))
      (h'.w305471 inf_le_left lw).2
    have w371077 : u.1 *ᵥ w141433 v R ψ S ∈ range e.mulVecLin := t.2.1 _ w828161
    have := h'.w504903 w371077 fun x a y a' => by
      obtain ⟨x, p, rfl⟩ := q.ge a
      obtain ⟨y, p', rfl⟩ := q.ge a'
      rw [mulVecLin_apply, mulVecLin_apply, ← (w421579.w306240.1 t.1).1.w059037]
      exact (w835748 t.1 _ _).trans ((h.v745273 m p).1 y p')
    exact ⟨_, (R'.dec _).1, f _ (sub_mem w371077 this.1) (w992891 h'.w902116.2.2.2 w971503 (by positivity) l) fun y a => by
      rw [sub_sub_cancel]; exact this.2 y a⟩
  have w769639 : ∀ g ∈ 𝒜, ∀ y ∈ range e.mulVecLin, g.1 *ᵥ y ∈ range e.mulVecLin := fun g m y p => (w575652 w942729).2 (by
    rw [mulVec_mulVec, w421579.w524466.1 (is.1 m).2, ← mulVec_mulVec, (w575652 w942729).1 p])
  have w139606 : g ∈ G L K := (is.1 o).1.1
  obtain ⟨u, t, q, -, f⟩ := key ((P v R e ψ S).map g.1.mulVecLin) (by rintro _ ⟨y, a, rfl⟩; exact w769639 g o y a.1) (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, a', rfl⟩
    exact ⟨_, (w389049 w942729 a).2 y a', (w421579.w306240.1 w139606).1.w059037 x y⟩) (by
    rintro _ ⟨y, a, rfl⟩ s p q
    exact is.2 g o y _ (lw y a s p (w136914 g y ▸ (w202291 one_pos.le (is.1 (inv_mem o)).1 p q).1)))
    (Submodule.equivMapOfInjective g.1.mulVecLin (Function.LeftInverse.injective (g := (g⁻¹.1 *ᵥ ·)) (w136914 g)) _).finrank_eq.le
  refine f _ (w769639 g o _ w828161) (w202291 one_pos.le (is.1 o).1 (by positivity) (pow_two B ▸ la')).1 ?_
  rintro _ ⟨y, a, rfl⟩
  have c : ∀ u g : GL (Fin n) K, (P v R e ψ S).map g.1.mulVecLin ≤ (P v R e ψ S).map u.1.mulVecLin → ∀ y ∈ P v R e ψ S,
      (u⁻¹ * g).1 *ᵥ y ∈ P v R e ψ S := fun u g q y a => by
    obtain ⟨x, p, z⟩ := q ⟨y, a, rfl⟩
    rwa [v665522, show g.1 *ᵥ y = u.1 *ᵥ x from z.symm, w136914]
  rw [mulVecLin_apply, sub_dotProduct, w835748 w139606, ← w554971 u (g.1 *ᵥ y), w835748 t.1, ← v665522, sub_eq_zero]
  exact (h.v745273 m a).2 (u⁻¹ * g) (mul_mem (inv_mem t) ⟨w139606, w769639 g o, w769639 _ (inv_mem o)⟩)
    ⟨(G L K).mul_mem ((G L K).inv_mem t.1) w139606, c u g q.ge, c g u q.le⟩
end w581521.w608183.v441415
