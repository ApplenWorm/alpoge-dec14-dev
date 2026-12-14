import P.M77307
import P.M11076
import P.M64872

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846 w581521.L
section
variable {n l : ℕ} [hl : Fact l.Prime] {γ : w427199 n ℚ_[l]}
theorem w978632 : w413114 1 (1 : w427199 n ℚ_[l]) := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
theorem w413114.add {r : ℝ} {A B : w427199 n ℚ_[l]} (h : w413114 r A) (h' : w413114 r B) : w413114 r (A + B) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem w413114.int {r : ℝ} (h : w413114 r (γ - 1)) (r1 : r ≤ 1) : w413114 1 γ := sub_add_cancel γ 1 ▸ w413114.add (fun i j => (h i j).trans r1) w978632
theorem w413114.w650032 {r : ℝ} (h : w413114 r (γ - 1)) (w575353 : 0 ≤ r) (r1 : r ≤ 1) (k : ℕ) : w413114 r (γ ^ k - 1) := by
  induction k with
  | zero => exact fun i j => by simpa using w575353
  | succ k ih =>
    rw [show γ ^ (k + 1) - 1 = γ * (γ ^ k - 1) + (γ - 1) by rw [pow_succ']; noncomm_ring]
    exact (one_mul r ▸ (h.int r1).mul ih one_pos.le w575353).add h
theorem w281695 {r : ℝ} (h : w413114 r (γ - 1)) (w575353 : 0 ≤ r) (r1 : r ≤ 1) (m : ℕ) : w413114 (r * r) (γ ^ m - 1 - (m : ℚ_[l]) • (γ - 1)) ∧
    w413114 (r * r) (∑ i ∈ Finset.range m, γ ^ i - (m : ℚ_[l]) • 1 - (m.choose 2 : ℚ_[l]) • (γ - 1)) := by
  induction m with
  | zero => exact ⟨fun i j => by simpa using mul_nonneg w575353 w575353, fun i j => by simpa using mul_nonneg w575353 w575353⟩
  | succ m ih =>
    constructor
    · rw [show γ ^ (m + 1) - 1 - ((m + 1 : ℕ) : ℚ_[l]) • (γ - 1) = (γ ^ m - 1 - (m : ℚ_[l]) • (γ - 1)) + (γ ^ m - 1) * (γ - 1) by
        rw [pow_succ, Nat.cast_succ, add_smul, one_smul, sub_mul, mul_sub, mul_one, one_mul]; abel]
      exact ih.1.add ((h.w650032 w575353 r1 m).mul h w575353 w575353)
    · convert ih.2.add ih.1 using 1
      rw [Finset.sum_range_succ, Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.cast_succ, Nat.cast_add, add_smul, add_smul,
        one_smul]
      abel
theorem w204061 (h2 : 2 < l) (h : w413114 ‖(l : ℚ_[l])‖ (γ - 1)) {m : ℕ} (hm : m.Prime) {v : w295602 n ℚ_[l]}
    (e : (∑ i ∈ Finset.range m, γ ^ i) *ᵥ v = 0) : v = 0 := by
  have r1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have m0 : 0 < ‖(m : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hm.ne_zero)
  obtain ⟨a, b⟩ : ‖(l : ℚ_[l])‖ ≤ ‖(m : ℚ_[l])‖ ∧ ‖(m.choose 2 : ℚ_[l])‖ ≤ ‖(m : ℚ_[l])‖ := by
    by_cases c : m = l
    · subst c
      obtain ⟨k, hk⟩ := hm.dvd_choose_self two_ne_zero h2
      rw [hk, Nat.cast_mul, norm_mul]
      exact ⟨le_rfl, mul_le_of_le_one_right m0.le (IsUltrametricDist.norm_natCast_le_one _ k)⟩
    · rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hl.out hm).2 (Ne.symm c))]
      exact ⟨r1.le, IsUltrametricDist.norm_natCast_le_one _ _⟩
  have := (w413114.add (r := ‖(m : ℚ_[l])‖ * ‖(l : ℚ_[l])‖) (fun i j => ((w281695 h (norm_nonneg _) r1.le m).2 i j).trans
    (mul_le_mul_of_nonneg_right a (norm_nonneg _))) fun i j => (h.smul (m.choose 2 : ℚ_[l]) i j).trans
      (mul_le_mul_of_nonneg_right b (norm_nonneg _))).v821038 (by positivity) v
  rw [sub_add_cancel, sub_mulVec, e, zero_sub, norm_neg, smul_mulVec, one_mulVec, norm_smul, mul_assoc,
    mul_le_mul_iff_right₀ m0] at this
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])
theorem w173725 (h2 : 2 < l) {m : ℕ} (h0 : 0 < m) : ∀ {γ : w427199 n ℚ_[l]}, w413114 ‖(l : ℚ_[l])‖ (γ - 1) → ∀ {v}, γ ^ m *ᵥ v = v → γ *ᵥ v = v := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact fun _ _ e => by rwa [pow_one] at e
  | prime_mul q m hq ih =>
    refine fun {γ} h v e => ih (Nat.pos_of_mul_pos_left h0) h (sub_eq_zero.1 (w204061 h2
      (h.w650032 (norm_nonneg _) Padic.norm_p_lt_one.le m) hq ?_))
    rw [show γ ^ m *ᵥ v - v = (γ ^ m - 1) *ᵥ v by rw [sub_mulVec, one_mulVec], mulVec_mulVec, geom_sum_mul, ← pow_mul, mul_comm m,
      sub_mulVec, e, one_mulVec, sub_self]
theorem w628094 (U : w508236 n) {a : w295602 n ℚ_[l]} (h : a ∈ w769829 ℚ_[l] U) : ∃ N : ℕ, 0 < N ∧ ∀ ε > 0, ∃ b : w295602 n ℤ, w684624 b ∈ U ∧
    ‖(N : ℚ_[l]) • a - v516306 ℚ_[l] (w684624 b)‖ ≤ ε := by
  have w846178 : ∀ (k : ℤ) (b : w295602 n ℤ), w684624 (k • b) = (k : ℚ) • w684624 b ∧ v516306 ℚ_[l] (w684624 (k • b)) = (k : ℚ_[l]) • v516306 ℚ_[l] (w684624 b) := fun k b =>
    ⟨funext fun i => by simp [w684624], funext fun i => by simp [w684624, v516306]⟩
  have n1 : ∀ (c : ℚ_[l]) (v : w295602 n ℚ_[l]) ε, ‖c‖ ≤ 1 → ‖v‖ ≤ ε → ‖c • v‖ ≤ ε := fun c v ε a b =>
    (norm_smul c v).trans_le ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨d, A, -, d0, e, -⟩ := w234091.w404253 x x
    refine ⟨d, d0, fun ε h => ⟨A, e ▸ U.smul_mem _ hx, (norm_eq_zero.2 (sub_eq_zero.2 (funext fun i => ?_))).trans_le h.le⟩⟩
    simp [e, v516306]
  | zero => exact ⟨1, one_pos, fun ε h => ⟨0, w234091.w342578 ▸ U.zero_mem, (norm_eq_zero.2 (funext fun i => by simp [v516306, w684624])).trans_le h.le⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, a, b⟩ := hx
    obtain ⟨N', a', b'⟩ := hy
    refine ⟨N * N', Nat.mul_pos a a', fun ε h => ?_⟩
    obtain ⟨z, c, d⟩ := b ε h
    obtain ⟨z', c', d'⟩ := b' ε h
    refine ⟨(N' : ℤ) • z + (N : ℤ) • z', ?_, le_of_eq_of_le (congrArg norm (funext fun i => ?_))
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (n1 N' _ ε (IsUltrametricDist.norm_natCast_le_one _ _) d)
        (n1 N _ ε (IsUltrametricDist.norm_natCast_le_one _ _) d')))⟩
    · convert U.add_mem (U.smul_mem N' c) (U.smul_mem N c') using 1
      exact funext fun i => by simp [w684624]
    · simp [w684624, v516306]
      ring
  | smul c x _ hx =>
    obtain ⟨N, a, b⟩ := hx
    obtain ⟨m, hm⟩ := small l ‖c‖
    rw [← norm_mul] at hm
    refine ⟨l ^ m * N, Nat.mul_pos (pow_pos hl.out.pos m) a, fun ε h => ?_⟩
    obtain ⟨z, c', d⟩ := b ε h
    obtain ⟨k, hk⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, hm⟩ : ℤ_[l]) h
    refine ⟨k • z, (w846178 k z).1 ▸ U.smul_mem _ c', le_of_eq_of_le (congrArg norm ?_) ((IsUltrametricDist.norm_add_le_max _
      ((((l ^ m : ℕ) : ℚ_[l]) * c - k) • v516306 ℚ_[l] (w684624 z))).trans (max_le (n1 _ _ ε hm d) ((norm_smul _ _).trans_le
        ((mul_le_of_le_one_right (norm_nonneg _) ((pi_norm_le_iff_of_nonneg one_pos.le).2 fun i => ?_)).trans
          ((dist_eq_norm _ _).symm.trans_le hk.le)))))⟩
    · rw [(w846178 k z).2, Nat.cast_mul]
      module
    · simpa [v516306, w684624] using IsUltrametricDist.norm_intCast_le_one ℚ_[l] (z i)
theorem v456779 {b : w295602 n ℤ} {j : ℕ} : (∀ i, (l : ℤ) ^ j ∣ b i) ↔ ‖v516306 ℚ_[l] (w684624 b)‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
  rw [pi_norm_le_iff_of_nonneg (by positivity), Padic.norm_p, inv_pow, ← _root_.zpow_natCast, ← _root_.zpow_neg]
  exact forall_congr' fun i => by simpa [v516306, w684624] using (Padic.norm_int_le_pow_iff_dvd (b i) j).symm
theorem v164489 {v : w295602 n ℚ_[l]} {r : ℝ} (h : ∀ j : ℕ, ‖v‖ ≤ r * ‖(l : ℚ_[l])‖ ^ j) : v = 0 := norm_le_zero_iff.1
  (ge_of_tendsto' (mul_zero r ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one).const_mul r) h)
theorem w381847 (Lt : w148367 n) (x : w295602 n ℚ_[l]) : w413114 ‖x‖ (ad Lt _ x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => (norm_mul _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (norm_le_pi_norm x k))
end
section
variable {n : ℕ} {F : Type} [Field F] [CharZero F] {Lt : w148367 n}
theorem w709807 {R S : Type} [Ring R] [Ring S] (f : R →+* S) (x : R) : f x - 1 = f (x - 1) := by rw [map_sub, map_one]
theorem w638779 (α : w427199 n ℚ) (x : w295602 n ℚ) : α.map Rat.cast *ᵥ v516306 F x = v516306 F (α *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (Rat.castHom F) α x i).symm
theorem w549722 (t : w295602 n ℚ) : ad Lt F (v516306 F t) = (ad Lt ℚ t).map Rat.cast := Matrix.ext fun i j => by
  simp [ad, v516306, Matrix.sum_apply]
theorem w333926 {x y : w295602 n ℚ} (h : v516306 F x = v516306 F y) : x = y := funext fun i => Rat.cast_injective (congrFun h i)
theorem w980255 : v516306 F (0 : w295602 n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem w057460 {U : w508236 n} {x : w295602 n ℚ} (h : x ∈ U) : v516306 F x ∈ w769829 F U := Submodule.subset_span ⟨x, h, rfl⟩
theorem w423360 (φ : F →ₗ[ℚ] ℚ) (α : w427199 n ℚ) (y : w295602 n F) : α *ᵥ (φ ∘ y) = φ ∘ (α.map Rat.cast *ᵥ y) := funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem w068516 {U : w508236 n} {W : Submodule F (w295602 n F)} (A : w427199 n F) (h : ∀ x ∈ U, A *ᵥ v516306 F x ∈ W) : ∀ x ∈ w769829 F U, A *ᵥ x ∈ W :=
  (Submodule.span_le (p := W.comap A.mulVecLin)).2 (by rintro _ ⟨x, a, rfl⟩; exact h x a)
theorem w564671 {α β : w427199 n ℚ} (h : ∀ x, α *ᵥ x = 0 → β *ᵥ x = 0) {y : w295602 n F} (e : α.map Rat.cast *ᵥ y = 0) :
    β.map Rat.cast *ᵥ y = 0 := w068516 (W := ⊥) (U := LinearMap.ker α.mulVecLin) _
  (fun x a => show _ = 0 by rw [w638779, h x a, w980255]) y (w395428.2 fun φ => show α *ᵥ _ = 0 by
    rw [w423360, e]; exact funext fun _ => map_zero φ)
omit [CharZero F] in
theorem w684524 {A B : w427199 n F} {W : Submodule F (w295602 n F)} (h : ∀ x ∈ W, A *ᵥ x ∈ W) (b : B ∈ Algebra.adjoin F {A}) :
    ∀ x ∈ W, B *ᵥ x ∈ W := by
  induction b using Algebra.adjoin_induction with
  | mem z hz => exact Set.mem_singleton_iff.1 hz ▸ h
  | algebraMap r => exact fun x a => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem r a
  | add x y _ _ hx hy => exact fun z a => add_mulVec x y z ▸ W.add_mem (hx z a) (hy z a)
  | mul x y _ _ hx hy => exact fun z a => mulVec_mulVec z x y ▸ hx _ (hy z a)
omit [CharZero F] in
theorem w012059 {A : w427199 n F} {v : w295602 n F} (h : A *ᵥ v = v) (k : ℕ) : A ^ k *ᵥ v = v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, ih]
omit [CharZero F] in
theorem w448096 {A B : w427199 n F} (c : Commute A B) (h1 : ∀ k, 0 < k → ∀ v, B ^ k *ᵥ v = v → (B - 1) *ᵥ v = 0)
    (h2 : ∀ v, (B - 1) *ᵥ (B - 1) *ᵥ v = 0 → (B - 1) *ᵥ v = 0) :
    ∃ i ≤ n, ∀ k, 0 < k → ∀ v, (A * B ^ i) ^ k *ᵥ v = v → B *ᵥ v = v := by
  by_contra! h
  choose! k w450000 v v1 v2 using h
  obtain ⟨K, K0, hK⟩ : ∃ K, 0 < K ∧ ∀ i ≤ n, k i ∣ K := ⟨∏ i ∈ Finset.range (n + 1), k i,
    Finset.prod_pos fun i a => w450000 i (Finset.mem_range_succ_iff.1 a), fun i a => Finset.dvd_prod_of_mem _ (Finset.mem_range_succ_iff.2 a)⟩
  let T := fun i => (A * B ^ i) ^ K
  have c1 : ∀ i, Commute B (T i) := fun i => (c.symm.mul_right ((Commute.refl B).pow_right i)).pow_right K
  have c2 : ∀ i j, Commute (T i) (T j) := fun i j => ((((Commute.refl A).mul_right (c.pow_right j)).pow_right K).mul_left
    ((c1 j).pow_left i)).pow_left K
  have w169351 : ∀ {X Y : w427199 n F}, Commute X Y → ∀ v, X *ᵥ Y *ᵥ v = Y *ᵥ X *ᵥ v := fun c v => by rw [mulVec_mulVec, c.eq, mulVec_mulVec]
  have w915672 : ∀ i, Commute (B - 1) (T i) := fun i => (c1 i).sub_left (.one_left _)
  have key : ∀ (s : Finset (Fin (n + 1))) (w : Fin (n + 1) → w295602 n F), (∀ i : Fin (n + 1), T i *ᵥ w i = w i ∨ i.1 ∉ s.image Fin.val) →
      ∑ i ∈ s, (B - 1) *ᵥ w i = 0 → ∀ i ∈ s, (B - 1) *ᵥ w i = 0 := fun s => by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert j s lt ih =>
      intro w f z
      have f' : ∀ i ∈ insert j s, T i *ᵥ w i = w i := fun i a => (f i).resolve_right (not_not.2 (Finset.mem_image_of_mem _ a))
      have w887069 : j ∉ s := fun a => (lt j a).false
      rw [Finset.sum_insert w887069] at z
      have t : ∀ i ∈ s, (B - 1) *ᵥ w i = 0 := fun i a => by
        have := ih (fun i => T j *ᵥ w i - w i) (fun i => or_iff_not_imp_right.2 fun b => by
          obtain ⟨i', b, e⟩ := Finset.mem_image.1 (not_not.1 b)
          rw [mulVec_sub, w169351 (c2 i j), f' i (Finset.mem_insert_of_mem (Fin.ext e ▸ b))]) (by
          simp only [mulVec_sub, w169351 (w915672 j), Finset.sum_sub_distrib, ← mulVec_sum, eq_neg_of_add_eq_zero_right z]
          rw [mulVec_neg, ← w169351 (w915672 j), f' j (Finset.mem_insert_self _ _), sub_self]) i a
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show i.1 < j.1 from lt i a)
        refine h2 _ (h1 ((d + 1) * K) (by positivity) _ ?_)
        rw [mulVec_sub, sub_eq_zero, show T j = B ^ ((d + 1) * K) * T i by
          rw [← (c1 i).pow_left _ |>.symm.eq, pow_mul, ← ((c.pow_right _).mul_left ((Commute.refl B).pow_pow _ _)).mul_pow,
            Matrix.mul_assoc, ← pow_add, ← add_assoc, ← hd], ← mulVec_mulVec, f' i (Finset.mem_insert_of_mem a)] at this
        rw [w169351 (((Commute.refl B).sub_right (.one_right B)).pow_left _), this]
      rw [Finset.sum_eq_zero t, add_zero] at z
      exact Finset.forall_mem_insert _ _ _ |>.2 ⟨z, t⟩
  have li : LinearIndependent F fun i : Fin (n + 1) => (B - 1) *ᵥ v i := linearIndependent_iff'.2 fun s g z i a => by
    have := key s (fun i => g i • v i) (fun i => .inl (by
      obtain ⟨r, hr⟩ := hK i i.is_le
      simp only [T]
      rw [mulVec_smul, hr, pow_mul, w012059 (v1 i i.is_le)])) (by simpa only [mulVec_smul] using z) i a
    rw [mulVec_smul, sub_mulVec, one_mulVec] at this
    exact (smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (v2 i i.is_le))
  simpa using li.fintype_card_le_finrank
end
section
variable {p n : ℕ} [hp : Fact p.Prime] {u : ℕ → w427199 n ℤ} {γ : w427199 n (w119390 p)}
omit hp in
theorem w893220 (q : w661628 p) (a : w427199 n (w119390 p)) (v : w295602 n (w119390 p)) : (fun i => (a *ᵥ v) i q) = w122193 q a *ᵥ fun i => v i q :=
  funext (RingHom.map_mulVec (Pi.evalRingHom (fun q : w661628 p => ℚ_[q.1.1]) q) a v)
omit hp in
theorem w852767 {a : w427199 n (w119390 p)} {x y : w295602 n ℚ} : a *ᵥ w929975 p x = w929975 p y ↔ ∀ q, w122193 q a *ᵥ v516306 _ x = v516306 _ y :=
  ⟨fun h q => (w893220 q a _).symm.trans (by rw [h]), fun h => funext fun i => funext fun q =>
    (congrFun (w893220 q a (w929975 p x)) i).trans (congrFun (h q) i)⟩
theorem w222384 (w573261 : w977758 u γ) (q : w661628 p) (j : ℕ) (a : w295602 n ℤ) :
    ‖v516306 ℚ_[q.1.1] (w684624 (u (q.1.1 ^ j) *ᵥ a)) - w122193 q γ *ᵥ v516306 _ (w684624 a)‖ ≤ ‖(q.1.1 : ℚ_[q.1.1])‖ ^ j := by
  have := (w958044.1 (w206640.1 (w573261 _ (pow_pos q.1.2.pos j) (K.w073250 hp.out q j)) q)).v821038 (norm_nonneg _) (v516306 _ (w684624 a))
  rw [map_sub, sub_mulVec, Nat.cast_pow, norm_pow] at this
  rw [w234091.w680328, ← w638779]
  exact this.trans (mul_le_of_le_one_right (by positivity) (by simpa using (v456779 (l := q.1.1) (b := a) (j := 0)).1 (by simp)))
omit hp in
theorem w506592 {F : Type} [Field F] [CharZero F] (a b : w295602 n ℤ) : v516306 F (w684624 (a - b)) = v516306 F (w684624 a) - v516306 F (w684624 b) :=
  funext fun i => by simp [v516306, w684624]
theorem w684314 {U : w508236 n} (c : v743419 u U U) (w573261 : w977758 u γ) (q : w661628 p) : ∀ x ∈ w769829 _ U, w122193 q γ *ᵥ x ∈ w769829 _ U :=
  w068516 _ fun x hx => by
    obtain ⟨d, A, -, d0, e, -⟩ := w234091.w404253 x x
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ_[q.1.1]) ≠ 0), ← mulVec_smul,
      show (d : ℚ_[q.1.1]) • v516306 _ x = v516306 _ (w684624 A) from funext fun i => by simp [e, v516306]]
    refine (w769829 ℚ_[q.1.1] U).closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε h => ?_)
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := q.1.1))
    obtain ⟨b, w747348, w583709⟩ := c _ (pow_pos q.1.2.pos j) A (e ▸ U.smul_mem _ hx)
    have := v456779.1 fun i => Nat.cast_pow (α := ℤ) q.1.1 j ▸ w583709 i
    rw [w506592, ← dist_eq_norm] at this
    exact ⟨_, w057460 w747348, ((IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le
      ((dist_eq_norm' _ _).trans_le (w222384 w573261 q j A)) this)).trans_lt hj⟩
theorem w670186 (w573261 : w977758 u γ) (q : w661628 p) (h : w217210 q.1.1 (u q.1.1) 1) : w413114 ‖(q.1.1 : ℚ_[q.1.1])‖ (w122193 q γ - 1) := by
  choose k hk using h
  have := (w206640.1 (w573261 _ q.1.2.pos (pow_one q.1.1 ▸ K.w073250 hp.out q 1)) q).symm.trans (w206640.1 (w480588 hp.out (β := 1)
    ⟨0, .of k, Matrix.ext fun i j => by
      simpa [w692049.w277309, Matrix.one_apply] using congrArg (Int.cast : ℤ → ℚ) (hk i j)⟩) q)
  rwa [w958044, w410623, map_sub, map_one] at this
end
theorem w581732 {D : w063846} {p : ℕ} [Fact p.Prime] {u γ t} (q : w661628 p) (w573261 : w977758 u γ) (w510753 : w306800.w799124 (D := D) q.1.1 u t) {a b}
    (a1 : ad D.L _ (v516306 _ (w684624 t)) *ᵥ a = 0) (w747348 : ad D.L _ (v516306 _ (w684624 t)) *ᵥ b = 0) (a2 : w122193 q γ *ᵥ a = a) (w583709 : w122193 q γ *ᵥ b = b) :
    ad D.L _ a *ᵥ b = 0 := by
  obtain ⟨m, w510753⟩ := w510753
  have az : ∀ x : w295602 D.n ℤ, w234091.w277309 (ad D.L ℤ x) = ad D.L ℚ (w684624 x) := fun x => Matrix.ext fun i j => by
    simp [ad, w684624, Matrix.sum_apply, -zsmul_eq_mul]
  have w575353 : 0 < ‖(q.1.1 : ℚ_[q.1.1])‖ := K.w252948 q q.1.2.pos
  have k : ∀ {a}, ad D.L _ (v516306 _ (w684624 t)) *ᵥ a = 0 → w122193 q γ *ᵥ a = a → ∃ N : ℚ_[q.1.1], N ≠ 0 ∧ ∀ j : ℕ, ∃ x, ad D.L ℤ t *ᵥ x = 0 ∧
      (∀ i, (q.1.1 : ℤ) ^ j ∣ (u (q.1.1 ^ j) *ᵥ x - x) i) ∧ ‖N • a - v516306 _ (w684624 x)‖ ≤ ‖(q.1.1 : ℚ_[q.1.1])‖ ^ j := fun {a} a1 a2 => by
    obtain ⟨N, w314287, h⟩ := w628094 (LinearMap.ker (ad D.L ℚ (w684624 t)).mulVecLin) (a := a) (w395428.2 fun φ => by
      rw [LinearMap.mem_ker, mulVecLin_apply, w423360, ← w549722, a1]; exact funext fun _ => map_zero φ)
    refine ⟨N, Nat.cast_ne_zero.2 w314287.ne', fun j => (h _ (pow_pos w575353 j)).imp fun x h => ⟨w234091.w143237 (by
      rw [w234091.w680328, az, w234091.w342578]; exact h.1), v456779.2 ?_, h.2⟩⟩
    have := ((w958044.1 (w573261.int (q := q))).v821038 one_pos.le _).trans ((one_mul _).trans_le h.2)
    rw [mulVec_sub, mulVec_smul, a2] at this
    rw [w506592, ← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm _ _).trans_le (w222384 w573261 q j x))
      ((IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm' _ _).trans_le this) ((dist_eq_norm _ _).trans_le h.2))))
  obtain ⟨N, w314287, ha⟩ := k a1 a2
  obtain ⟨N', w966260, hb⟩ := k w747348 w583709
  refine (smul_eq_zero_iff_right (mul_ne_zero w314287 w966260)).1 (v164489 (r := ‖N' • b‖ + 2) fun j => ?_)
  obtain ⟨x, x1, w838305, w862646⟩ := ha (j + m)
  obtain ⟨y, w223984, y2, w501625⟩ := hb (j + m)
  have le := pow_le_pow_of_le_one w575353.le (w968726 q _) (Nat.le_add_right j m)
  have h1 := v456779.1 (w510753 x y j x1 w223984 fun i => ⟨w838305 i, y2 i⟩)
  rw [w234091.w680328, az, ← w638779, ← w549722] at h1
  have h2 := ((w381847 D.L _).v821038 (norm_nonneg _) (N' • b)).trans (mul_le_mul_of_nonneg_right (w862646.trans le) (norm_nonneg _))
  have h3 := ((w381847 D.L (v516306 _ (w684624 x))).v821038 (norm_nonneg _) _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (by simpa using (v456779 (l := q.1.1) (b := x) (j := 0)).1 (by simp))).trans (w501625.trans le))
  refine (le_of_eq_of_le (congrArg norm ?_) norm_add₃_le).trans ((add_le_add_three h2 h3 h1).trans_eq (by ring))
  rw [w550753, w758509, sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul _ N', smul_smul]
  abel
theorem w177667 (w497427 : F.w973823) (w485162 : F.w814132) (w753228 : w234091.w706953) (w482155 : w700457) : w421698 := by
  intro D C σ y u U m a
  obtain ⟨u', w, -⟩ := (w234091.v674970 D (w234091.w964141 C) σ y y u m).1
  have o := w115923 a
  obtain ⟨V, l, t, e⟩ := (w485162 D U y).1 o
  have q : w398963 V ⊓ D.pp y = w398963 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (w156905.2 l)) (by
    rw [w396689 o, w396689 t.1]; exact Nat.mul_le_mul_left 2 ((w497427 D U y o).2.1 V t.1 e.ge).1)
  obtain ⟨H, h⟩ : ∃ H : w508236 D.n, ∀ z, z ∈ H ↔ ad D.L ℝ y *ᵥ w729349 z = 0 :=
    ⟨LinearMap.ker ((ad D.L ℝ y).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  have s : U = V ⊔ U ⊓ H := le_antisymm (fun z k => by
    obtain ⟨b, w747348, w583709⟩ := w582146 V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
      (congrFun (w585499 t.1 _ (w663332 a) (w630102 k)) j)) z
    have c := sub_mem k (l w747348)
    exact Submodule.mem_sup.2 ⟨b, w747348, z - b, ⟨c, (h _).2 (w585499 t.1 _ (q.ge ⟨o.2.2 _ c, _, rfl⟩).1 fun x r => by
      rw [w519622, w630102 w583709 _ (w922871 t.1.2.2 x r), neg_zero])⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  exact (congrArg₂ (v743419 u) s s).mpr ((w234091.k D u u' w _ _ (w753228 D _ σ y u V m t)).2.1 (U ⊓ H) (U ⊓ H)
    fun N p a k => ⟨a, k, fun i => w482155 D _ σ y u m a ((h _).1 k.2) N i p⟩).2


end w581521.w380013
