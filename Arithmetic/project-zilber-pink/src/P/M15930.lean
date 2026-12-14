import P.M64119

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix Polynomial w581521.L
section
variable {n : ℕ} {Lt : w148367 n} {F : Type} [Field F] [CharZero F] {h : w295602 n F}
variable (Lt h) in
abbrev w471043 : Prop := ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0
omit [CharZero F] in
theorem w245252 (S : w427199 n F) (i : ℤ) (v : w295602 n F) : aeval S (X - C i : ℤ[X]) *ᵥ v = S *ᵥ v - (i : F) • v := by
  rw [map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
omit [CharZero F] in
theorem w471043.v569334 (z : w471043 Lt h) {W : Submodule F (w295602 n F)} (w : ∀ v ∈ W, ad Lt F h *ᵥ v ∈ W)
    (k : ∀ i : ℤ, i ≠ 0 → ∀ v ∈ W, ad Lt F h *ᵥ v = (i : F) • v → v = 0) : ∀ v ∈ W, ad Lt F h *ᵥ v = 0 := fun v m => by
  classical
  obtain ⟨t, z⟩ := z
  have a : ∀ s : Finset ℤ, 0 ∉ s → ∀ v ∈ W, aeval (ad Lt F h) (∏ i ∈ s, (X - C i : ℤ[X])) *ᵥ v = 0 → v = 0 := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | insert i s b ih =>
      intro c v m e
      rw [Finset.mem_insert, not_or] at c
      rw [Finset.prod_insert b, mul_comm, map_mul, ← mulVec_mulVec, w245252] at e
      exact k i (Ne.symm c.1) v m (sub_eq_zero.1 (ih c.2 _ (W.sub_mem (w v m) (W.smul_mem _ m)) e))
  refine a (t.erase 0) (Finset.notMem_erase _ _) _ (w v m) ?_
  obtain ⟨r, hr⟩ := Finset.prod_dvd_prod_of_subset _ _ (fun i => (X - C i : ℤ[X])) (Finset.subset_insert_iff.2 (subset_refl (t.erase 0)))
  rw [Finset.prod_insert (Finset.notMem_erase _ _), map_zero, sub_zero, mul_comm] at hr
  have := congrArg (aeval (ad Lt F h)) hr
  rw [map_mul, map_mul, z, aeval_X] at this
  rw [mulVec_mulVec, this, Matrix.zero_mul, zero_mulVec]
theorem w471043.w833695 (z : w471043 Lt h) : w744042 (ad Lt F h) := by
  obtain ⟨t, z⟩ := z
  refine ((separable_prod_X_sub_C_iff' (f := (Int.cast : ℤ → F)) (s := t)).2 fun _ _ _ _ e => Int.cast_injective e).of_dvd
    (minpoly.dvd _ _ ?_)
  rw [← z, ← aeval_map_algebraMap F _ (∏ i ∈ t, (X - C i : ℤ[X])), Polynomial.map_prod]
  simp
theorem w744042.v179057 {g z : w427199 n F} (s : w744042 g) (m : z ∈ Algebra.adjoin F {g}) : w744042 z := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨f, (rfl : aeval g f = z)⟩ := m
  rw [w502580, ← aeval_algHom_apply]
  exact (w502580.1 s).aeval f
theorem w471043.v469795 (z : w471043 Lt h) : ∃ (P : w427199 n F) (w : Fin n → ℤ), IsUnit P ∧ ∀ a, ad Lt F h *ᵥ P.col a = (w a : F) • P.col a := by
  obtain ⟨ι, s, -, e, li⟩ := exists_linearIndependent' F fun x : {x : ℤ × w295602 n F // ad Lt F h *ᵥ x.2 = (x.1 : F) • x.2} => x.1.2
  haveI := li.finite
  haveI := Fintype.ofFinite ι
  have c : Fintype.card ι = n := by
    rw [← finrank_span_eq_card li, e.trans (eq_top_iff.2 fun x _ => w198761 z _
      (fun i x a => Submodule.subset_span (by exact ⟨⟨(i, x), a⟩, rfl⟩)) x), finrank_top, Module.finrank_fin_fun]
  let g := (Fintype.equivFinOfCardEq c).symm
  exact ⟨.of fun i j => (s (g j)).1.2 i, fun j => (s (g j)).1.1, linearIndependent_cols_iff_isUnit.1 (li.comp g g.injective),
    fun a => (s (g a)).2⟩
omit [CharZero F] in
theorem w695267 {P A : w427199 n F} {d : Fin n → F} (e : ∀ a, A *ᵥ P.col a = d a • P.col a) : A * P = P * diagonal d :=
  Matrix.ext fun i j => (congrFun (e j) i).trans (by rw [mul_diagonal, mul_comm]; rfl)
omit [CharZero F] in
theorem w891651 {P A B : w427199 n F} (u : IsUnit P) (e : ∀ a, A *ᵥ P.col a = B *ᵥ P.col a) : A = B :=
  u.mul_right_cancel (Matrix.ext fun i j => congrFun (e j) i)
theorem w427780 (n : ℕ) : ∃ c : ℕ, ∀ w : Fin n → ℤ, ∃ w' : Fin n → ℤ, (∀ a, |w' a| ≤ c) ∧ ∀ a b d, w a + w b = w d ↔ w' a + w' b = w' d := by
  let f : (Fin n → ℤ) → Fin n → Fin n → Fin n → Prop := fun w a b d => w a + w b = w d
  obtain ⟨c, hc⟩ := Finite.exists_le fun x : (Fin n → Fin n → Fin n → Prop) × Fin n => (Function.invFun f x.1 x.2).natAbs
  exact ⟨c, fun w => ⟨Function.invFun f (f w), fun a => by rw [Int.abs_eq_natAbs]; exact_mod_cast hc (f w, a),
    fun a b d => (congrFun (congrFun (congrFun (Function.invFun_eq (f := f) ⟨w, rfl⟩) a) b) d).to_iff.symm⟩⟩
theorem w104985 {P A : w427199 n F} (u : IsUnit P) {w : Fin n → ℤ} (e : A * P = P * diagonal fun a => (w a : F)) (i : ℤ) (v : w295602 n F) :
    A *ᵥ v = (i : F) • v ↔ ∀ a, (P⁻¹ *ᵥ v) a ≠ 0 → w a = i := by
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 u v
  rw [mulVec_mulVec, mulVec_mulVec, (w393052 u).2, one_mulVec, e, ← mulVec_mulVec, ← mulVec_smul,
    (mulVec_injective_iff_isUnit.2 u).eq_iff, funext_iff]
  refine forall_congr' fun a => ?_
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, mul_eq_mul_right_iff, Int.cast_inj, or_iff_not_imp_right]
theorem w160935 (n : ℕ) : ∃ c : ℕ, ∀ (Lt : w148367 n) (F : Type) [Field F] [CharZero F] h, (w825663 Lt ℚ).det ≠ 0 → w471043 Lt h → ∃ h', w471043 Lt h' ∧
    (∀ (i : ℤ) x, x ≠ 0 → ad Lt F h' *ᵥ x = (i : F) • x → |i| ≤ c) ∧ ∀ x, ad Lt F h *ᵥ x = 0 ↔ ad Lt F h' *ᵥ x = 0 := by
  obtain ⟨c, hc⟩ := w427780 n
  refine ⟨c, fun Lt F _ _ h u z => ?_⟩
  obtain ⟨P, w, w648140, e⟩ := z.v469795
  obtain ⟨w', b, k⟩ := hc w
  obtain ⟨δ, e1⟩ : ∃ δ, δ * P = P * diagonal fun a => (w' a : F) := ⟨_ * P⁻¹, by rw [Matrix.mul_assoc, (w393052 w648140).2, Matrix.mul_one]⟩
  have e2 : ∀ a, δ *ᵥ P.col a = (w' a : F) • P.col a := fun a => funext fun i =>
    (congrFun (congrFun e1 i) a).trans (by rw [mul_diagonal, mul_comm]; rfl)
  have w694113 : ∀ a, ad Lt F (δ *ᵥ P.col a) = δ * ad Lt F (P.col a) - ad Lt F (P.col a) * δ := fun a => w891651 w648140 fun a' => by
    have := (w104985 w648140 e1 (w' a + w' a') _).2 fun d m => ((k a a' d).1 ((w104985 w648140 (w695267 e) (w a + w a')
      (ad Lt F (P.col a) *ᵥ P.col a')).1 (by
        rw [L.v511422, e, e, w758509, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]) d m).symm).symm
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, e2, e2, w758509, smul_mulVec, mulVec_smul, Int.cast_add, add_smul,
      add_sub_cancel_right]
  obtain ⟨h', rfl⟩ := w476069.w473444.v668078 (L := Lt) (w967421 u) (δ := δ) fun x => by
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 w648140 x
    rw [show P *ᵥ x = ∑ a, x a • P.col a from funext fun i => by simp [mulVec, dotProduct, mul_comm]]
    simp only [mulVec_sum, mulVec_smul, w963047, w758509, w694113, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      Finset.sum_sub_distrib]
  refine ⟨h', ⟨Finset.univ.image w', w891651 w648140 fun a => ?_⟩, fun i x x0 a => ?_, fun x => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_image_of_mem w' (Finset.mem_univ a)), map_mul, ← mulVec_mulVec, w245252, e2, sub_self,
      mulVec_zero, zero_mulVec]
  · obtain ⟨d, m⟩ := Function.ne_iff.1 (show P⁻¹ *ᵥ x ≠ 0 from fun f => x0 (by
      rw [← one_mulVec x, ← (w393052 w648140).1, ← mulVec_mulVec, f, mulVec_zero]))
    exact (w104985 w648140 e1 i x).1 a d m ▸ b d
  · have t1 := w104985 w648140 (w695267 e) 0 x
    have t2 := w104985 w648140 e1 0 x
    rw [Int.cast_zero, zero_smul] at t1 t2
    rw [t1, t2]
    exact forall₂_congr fun a _ => by have := k a a a; omega
end
section
variable {n l : ℕ} [hl : Fact l.Prime] {Lt : w148367 n} {h : w295602 n ℚ_[l]}
theorem w471043.w236842 (z : w471043 Lt h) : ∃ r, 0 ≤ r ∧ ∀ A : w427199 n ℚ_[l], (∀ (i : ℤ) x, x ≠ 0 → ad Lt _ h *ᵥ x = (i : ℚ_[l]) • x →
    ∃ c : ℚ_[l], ‖c‖ ≤ 1 ∧ A *ᵥ x = c • x) → w413114 r A := by
  obtain ⟨P, w, u, e⟩ := z.v469795
  obtain ⟨r, w575353, a⟩ := w810192 P
  obtain ⟨s, s0, b⟩ := w810192 P⁻¹
  refine ⟨r * 1 * s, by positivity, fun A k => ?_⟩
  choose d d1 d2 using fun a => k _ _ ((linearIndependent_cols_iff_isUnit.2 u).ne_zero a) (e a)
  rw [← Matrix.mul_one A, ← (w393052 u).1, ← Matrix.mul_assoc, w695267 d2]
  refine (a.mul (fun i j => ?_) w575353.le one_pos.le).mul b (by positivity) s0.le
  rw [diagonal_apply]
  split_ifs
  exacts [d1 i, norm_zero.trans_le one_pos.le]
theorem w930735 {A : w427199 n ℚ_[l]} (j : ℕ) : ∀ v, (A - 1) ^ j *ᵥ v = 0 → ∃ r, ∀ m : ℕ, ‖A ^ m *ᵥ v‖ ≤ r := by
  induction j with
  | zero => exact fun v e => ⟨0, fun m => by rw [show v = 0 by simpa using e]; simp⟩
  | succ j ih =>
    intro v e
    obtain ⟨r, hr⟩ := ih ((A - 1) *ᵥ v) (by rwa [mulVec_mulVec, ← pow_succ])
    refine ⟨max ‖v‖ r, fun m => ?_⟩
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show A ^ (m + 1) = A ^ m + A ^ m * (A - 1) by rw [pow_succ]; noncomm_ring, add_mulVec, ← mulVec_mulVec]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ((hr m).trans (le_max_right _ _)))
def Cone (e : Fin n → ℤ) (v : w295602 n ℚ_[l]) : Prop := ∃ a, e a < 0 ∧ ‖v‖ ≤ ‖v a‖
variable {e : Fin n → ℤ} {v : w295602 n ℚ_[l]} {κ κ' : w427199 n ℚ_[l]}
theorem Cone.w305471 (c : Cone e v) (k : w413114 ‖(l : ℚ_[l])‖ (κ - 1)) : Cone e (κ *ᵥ v) ∧ ‖v‖ ≤ ‖κ *ᵥ v‖ := by
  obtain ⟨a, b, c⟩ := c
  have r1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have h1 := (norm_le_pi_norm _ a).trans (k.v821038 (norm_nonneg _) v)
  have h2 := w312257 ((κ *ᵥ v) a) (((κ - 1) *ᵥ v) a)
  rw [show (κ *ᵥ v) a - ((κ - 1) *ᵥ v) a = v a by simp [sub_mulVec]] at h2
  have h3 : ‖v‖ ≤ ‖(κ *ᵥ v) a‖ := (le_max_iff.1 (c.trans h2)).elim id fun f => by
    nlinarith [norm_nonneg v, norm_nonneg ((κ *ᵥ v) a)]
  exact ⟨⟨a, b, (((k.int r1.le).v821038 one_pos.le v).trans_eq (one_mul _)).trans h3⟩, h3.trans (norm_le_pi_norm _ a)⟩
theorem Cone.v201174 (c : Cone e v) : Cone e ((diagonal fun a => (l : ℚ_[l]) ^ e a) *ᵥ v) ∧
    l * ‖v‖ ≤ ‖(diagonal fun a => (l : ℚ_[l]) ^ e a) *ᵥ v‖ := by
  obtain ⟨a, b, c⟩ := c
  have l1 : (1 : ℝ) < l := Nat.one_lt_cast.2 hl.out.one_lt
  have f : ∀ a, ‖((diagonal fun a => (l : ℚ_[l]) ^ e a) *ᵥ v) a‖ = (l : ℝ) ^ (-e a) * ‖v a‖ := fun a => by
    rw [mulVec_diagonal, norm_mul, Padic.norm_p_zpow]
  have h1 : l * ‖v‖ ≤ ‖((diagonal fun a => (l : ℚ_[l]) ^ e a) *ᵥ v) a‖ := (f a).symm ▸ mul_le_mul
    ((zpow_one (l : ℝ)).ge.trans (zpow_le_zpow_right₀ l1.le (by omega))) c (norm_nonneg _) (by positivity)
  refine ⟨?_, h1.trans (norm_le_pi_norm _ a)⟩
  haveI : Nonempty (Fin n) := ⟨a⟩
  obtain ⟨a', h2⟩ := Finite.exists_max fun a => ‖((diagonal fun a => (l : ℚ_[l]) ^ e a) *ᵥ v) a‖
  have h3 := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h2
  by_cases g : e a' < 0
  · exact ⟨a', g, h3⟩
  · refine ⟨a, b, h3.trans (((f a').trans_le ?_).trans h1)⟩
    exact mul_le_mul ((zpow_le_one_of_nonpos₀ l1.le (by omega)).trans l1.le) (norm_le_pi_norm v a') (norm_nonneg _) (by positivity)
theorem Cone.v665726 {A : w427199 n ℚ_[l]} (c : Cone e v) (s : ∀ v, Cone e v → Cone e (A *ᵥ v) ∧ l * ‖v‖ ≤ ‖A *ᵥ v‖) {k j : ℕ} (w450000 : 0 < k)
    (z : (A ^ k - 1) ^ j *ᵥ v = 0) : v = 0 := by
  have l1 : (1 : ℝ) < l := Nat.one_lt_cast.2 hl.out.one_lt
  have a : ∀ m : ℕ, Cone e (A ^ m *ᵥ v) ∧ l ^ m * ‖v‖ ≤ ‖A ^ m *ᵥ v‖ := fun m => by
    induction m with
    | zero => simpa using c
    | succ m ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact ⟨(s _ ih.1).1, (mul_le_mul_of_nonneg_left ih.2 l.cast_nonneg).trans (s _ ih.1).2⟩
  obtain ⟨r, hr⟩ := w930735 j v z
  refine v164489 (r := r) fun m => ?_
  rw [Padic.norm_p, inv_pow, le_mul_inv_iff₀ (by positivity), mul_comm]
  exact ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ l1.le (Nat.le_mul_of_pos_left m w450000)) (norm_nonneg _)).trans
    (a (k * m)).2).trans (pow_mul A k m ▸ hr m)
theorem hyp (k : w413114 ‖(l : ℚ_[l])‖ (κ - 1)) (k' : w413114 ‖(l : ℚ_[l])‖ (κ' - 1)) (i : κ' * κ = 1) {m j : ℕ} (m0 : 0 < m)
    (z : (((diagonal fun a => (l : ℚ_[l]) ^ e a) * κ) ^ m - 1) ^ j *ᵥ v = 0) (o : ∀ a, e a = 0 → v a = 0) : v = 0 := by
  by_contra v0
  obtain ⟨a₀, -⟩ := Function.ne_iff.1 v0
  haveI : Nonempty (Fin n) := ⟨a₀⟩
  obtain ⟨a, h2⟩ := Finite.exists_max fun a => ‖v a‖
  have h3 := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h2
  rcases lt_trichotomy (e a) 0 with f | f | f
  · refine v0 (Cone.v665726 ⟨a, f, h3⟩ (fun v c => ?_) m0 z)
    rw [← mulVec_mulVec]
    exact ⟨(c.w305471 k).1.v201174.1, (mul_le_mul_of_nonneg_left (c.w305471 k).2 l.cast_nonneg).trans (c.w305471 k).1.v201174.2⟩
  · exact v0 (norm_le_zero_iff.1 (h3.trans_eq (by rw [o a f, norm_zero])))
  · refine v0 (Cone.v665726 (e := -e) (j := j) (A := κ' * diagonal fun a => (l : ℚ_[l]) ^ (-e) a) ⟨a, neg_neg_of_pos f, h3⟩
      (fun v c => by rw [← mulVec_mulVec]; exact ⟨(c.v201174.1.w305471 k').1, c.v201174.2.trans (c.v201174.1.w305471 k').2⟩) m0 ?_)
    have t : (κ' * diagonal fun a => (l : ℚ_[l]) ^ (-e) a) * ((diagonal fun a => (l : ℚ_[l]) ^ e a) * κ) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ κ, diagonal_mul_diagonal]
      simp [Nat.cast_ne_zero.2 hl.out.ne_zero, zpow_ne_zero, i]
    generalize (κ' * diagonal fun a => (l : ℚ_[l]) ^ (-e) a) = A, (diagonal fun a => (l : ℚ_[l]) ^ e a) * κ = B at t z
    have c : Commute A B := t.trans (mul_eq_one_comm.1 t).symm
    rw [show A ^ m - 1 = -A ^ m * (B ^ m - 1) by rw [neg_mul, mul_sub, ← c.mul_pow, t, one_pow, mul_one, neg_sub],
      ((c.pow_pow m m).sub_right (.one_right _)).neg_left.mul_pow, ← mulVec_mulVec, z, mulVec_zero]
end

end w581521.w380013
