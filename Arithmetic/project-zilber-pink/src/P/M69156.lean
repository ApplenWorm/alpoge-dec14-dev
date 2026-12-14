import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w925767
open Matrix Polynomial
variable {n : ℕ} {H B : Matrix (Fin n) (Fin n) ℂ} {V : Submodule ℂ (Fin n → ℂ)} {z : Fin n → ℂ} {a : ℂ}
def w820043 (B : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) : Prop := ∃ z, z ≠ 0 ∧ B *ᵥ z = a • z
def w410163 (B : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) : Submodule ℂ (Fin n → ℂ) := LinearMap.eqLocus B.mulVecLin (a • LinearMap.id)
theorem w840330 (c : H * B = B * H) (a : ℂ) : ∀ v ∈ w410163 B a, H *ᵥ v ∈ w410163 B a := fun v (e : B *ᵥ v = a • v) =>
  show B *ᵥ H *ᵥ v = a • H *ᵥ v by rw [mulVec_mulVec, ← c, ← mulVec_mulVec, e, mulVec_smul]
section
variable (h : H * H * H = H)
include h
theorem w092982 (i : ∀ v ∈ V, H *ᵥ v ∈ V) : V ≤ Submodule.span ℂ {u | u ∈ V ∧ ∃ k : ℤ, |k| ≤ 1 ∧ H *ᵥ u = (k : ℂ) • u} := fun z m => by
  have e : H *ᵥ H *ᵥ H *ᵥ z = H *ᵥ z := by rw [mulVec_mulVec, mulVec_mulVec, h]
  rw [show z = (z - H *ᵥ H *ᵥ z) + (2 : ℂ)⁻¹ • ((H *ᵥ H *ᵥ z + H *ᵥ z) + (H *ᵥ H *ᵥ z - H *ᵥ z)) by module]
  exact add_mem (Submodule.subset_span ⟨sub_mem m (i _ (i _ m)), 0, by simp, by rw [mulVec_sub, e]; simp⟩)
    (Submodule.smul_mem _ _ (add_mem
      (Submodule.subset_span ⟨add_mem (i _ (i _ m)) (i _ m), 1, by simp, by rw [mulVec_add, e, add_comm]; simp⟩)
      (Submodule.subset_span ⟨sub_mem (i _ (i _ m)) (i _ m), -1, by simp, by rw [mulVec_sub, e]; simp⟩)))
theorem v496380 (i : ∀ v ∈ V, H *ᵥ v ∈ V) (m : z ∈ V) (z0 : z ≠ 0) : ∃ u ∈ V, u ≠ 0 ∧ ∃ k : ℤ, |k| ≤ 1 ∧ H *ᵥ u = (k : ℂ) • u :=
  by_contra fun c => z0 (Submodule.span_le (p := ⊥).2 (fun u b => by_contra fun u0 => c ⟨u, b.1, u0, b.2⟩) (w092982 h i m))
theorem wt (c : H * B = B * H) {κ : ℤ} (e : ∀ u (k : ℤ), u ≠ 0 → |k| ≤ 1 → B *ᵥ u = a • u → H *ᵥ u = (k : ℂ) • u → k = κ)
    (m : B *ᵥ z = a • z) : H *ᵥ z = (κ : ℂ) • z :=
  (w092982 h (w840330 c a)).trans (Submodule.span_le (p := w410163 H κ).2 fun u ⟨b, k, w456038, w475049⟩ => (eq_or_ne u 0).elim
    (fun u0 => u0 ▸ zero_mem _) fun u0 => e u k u0 w456038 b w475049 ▸ w475049) m
theorem w377627 (e : w820043 H a) : ∃ k : ℤ, |k| ≤ 1 ∧ a = k := by
  obtain ⟨z, z0, e⟩ := e
  obtain ⟨u, b, u0, k, w456038, w475049⟩ := v496380 h (w840330 rfl a) e z0
  exact ⟨k, w456038, smul_left_injective ℂ u0 ((show H *ᵥ u = _ from b).symm.trans w475049)⟩
theorem w062977 (c : H * B = B * H) (m : a ∈ (H * B).charpoly.roots) : a = 0 ∨ w820043 B a ∨ w820043 B (-a) := by
  obtain ⟨v, v0, w573381⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ a).symm.trans (isRoot_of_mem_roots m))
  rw [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec] at w573381
  obtain ⟨u, b : (H * B) *ᵥ u = a • u, u0, k, w456038, w475049⟩ := v496380 h (w840330 (B := H * B) (by rw [mul_assoc, c]) a) w573381.symm v0
  rw [c, ← mulVec_mulVec, w475049, mulVec_smul] at b
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = -1 := by have := abs_le.1 w456038; omega
  · exact .inl (by simpa [u0] using b.symm)
  · exact .inr (.inl ⟨u, u0, by simpa using b⟩)
  · exact .inr (.inr ⟨u, u0, by simpa [neg_eq_iff_eq_neg] using b⟩)
theorem w888166 (c : H * B = B * H) {R : Subring ℂ} (e : ∀ a, w820043 B a → a ∈ R) : (H * B).trace ∈ R := by
  rw [trace_eq_sum_roots_charpoly]
  exact multiset_sum_mem _ fun a m => (w062977 h c m).elim (· ▸ zero_mem _) fun b => b.elim (e a) fun b => neg_mem_iff.1 (e _ b)
theorem w216860 (h' : B * B * B = B) (c : H * B = B * H) : ∃ t : ℤ, |t| ≤ n ∧ (H * B).trace = t := by
  have k : ∀ a, w820043 B a → ‖a‖ ≤ 1 := fun a e => by
    obtain ⟨k, w456038, rfl⟩ := w377627 h' e
    rw [Complex.norm_intCast]; exact_mod_cast w456038
  obtain ⟨t, e⟩ := Subring.mem_bot.1 (w888166 h c (R := ⊥) fun a e => let ⟨k, _, b⟩ := w377627 h' e; b ▸ intCast_mem _ k)
  have : ‖(t : ℂ)‖ ≤ n := by
    rw [e, trace_eq_sum_roots_charpoly]
    refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 1 (Multiset.forall_mem_map_iff.2 fun a m =>
      (w062977 h c m).elim (fun b => by simp [b]) fun b => b.elim (k a) fun b => norm_neg a ▸ k _ b)).trans ?_)
    simpa using card_roots' (H * B).charpoly
  rw [Complex.norm_intCast] at this
  exact ⟨t, by exact_mod_cast this, e.symm⟩
end
theorem w560522 {ι : Type} {F : ι → Matrix (Fin n) (Fin n) ℂ} (h : ∀ i, F i * F i * F i = F i) (c : ∀ i j, F i * F j = F j * F i)
    (l : List ι) : ∀ {V : Submodule ℂ (Fin n → ℂ)} {z}, (∀ i, ∀ v ∈ V, F i *ᵥ v ∈ V) → z ∈ V → z ≠ 0 →
      ∃ u ∈ V, u ≠ 0 ∧ ∀ i ∈ l, ∃ k : ℤ, |k| ≤ 1 ∧ F i *ᵥ u = (k : ℂ) • u := by
  induction l with
  | nil => exact fun _ m z0 => ⟨_, m, z0, nofun⟩
  | cons i l ih =>
    intro V z s m z0
    obtain ⟨u, b, u0, k, w456038, w475049⟩ := v496380 (h i) (s i) m z0
    obtain ⟨w, b', w579066, e⟩ := ih (V := V ⊓ w410163 (F i) k) (fun j v x => ⟨s j v x.1, w840330 (c j i) _ v x.2⟩) ⟨b, w475049⟩ u0
    exact ⟨w, b'.1, w579066, List.forall_mem_cons.2 ⟨⟨k, w456038, b'.2⟩, e⟩⟩
theorem w601054 (e : B *ᵥ z = a • z) (P : ℂ[X]) : aeval B P *ᵥ z = P.eval a • z := by
  induction P using Polynomial.induction_on with
  | C c => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
  | add P Q p q => simp [add_mulVec, add_smul, p, q]
  | monomial k c p => rw [pow_succ, ← mul_assoc, map_mul, ← mulVec_mulVec, aeval_X, e, mulVec_smul, p,
      eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem w149089 {R : Type} [CommRing R] [Algebra R ℂ] (A : Matrix (Fin n) (Fin n) R) (P : R[X]) :
    aeval (A.map (algebraMap R ℂ)) (P.map (algebraMap R ℂ)) = (aeval A P).map (algebraMap R ℂ) :=
  (aeval_map_algebraMap ℂ _ P).trans (aeval_algHom_apply (Algebra.ofId R ℂ).mapMatrix A P)
theorem w804222 {R : Type} [CommRing R] [Algebra R ℂ] {A : Matrix (Fin n) (Fin n) R} (e : w820043 (A.map (algebraMap R ℂ)) a) {P : R[X]}
    (p : aeval A P = 0) : aeval a P = 0 := by
  obtain ⟨z, z0, e⟩ := e
  have := w601054 e (P.map (algebraMap R ℂ))
  rw [w149089, p, Matrix.map_zero _ (map_zero _), zero_mulVec, eval_map_algebraMap] at this
  exact (smul_eq_zero.1 this.symm).resolve_right z0
theorem w182879 {A : Matrix (Fin n) (Fin n) ℤ} (e : w820043 (A.map (Int.cast : ℤ → ℂ)) a) : IsIntegral ℤ a :=
  ⟨_, A.charpoly_monic, w804222 (R := ℤ) e A.aeval_self_charpoly⟩
theorem w889202 {A : Matrix (Fin n) (Fin n) ℚ} : a ∈ (minpoly ℚ A).rootSet ℂ ↔ w820043 (A.map (Rat.cast : ℚ → ℂ)) a := by
  rw [mem_rootSet_of_ne (minpoly.ne_zero A.isIntegral)]
  refine ⟨fun e => ?_, fun e => w804222 (R := ℚ) e (minpoly.aeval ℚ A)⟩
  have : ((A.map (algebraMap ℚ ℂ)).charpoly).eval a = 0 := by
    rw [charpoly_map, eval_map_algebraMap]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero A.minpoly_dvd_charpoly e
  obtain ⟨v, v0, w573381⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ a).symm.trans this)
  rw [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec] at w573381
  exact ⟨v, v0, w573381.symm⟩
theorem w652441 {A : Matrix (Fin n) (Fin n) ℚ} (s : (minpoly ℚ A).Separable)
    (e : ∀ (a : ℂ) z, z ≠ 0 → A.map (Rat.cast : ℚ → ℂ) *ᵥ z = a • z → H *ᵥ z = B *ᵥ z) : H = B := by
  have := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' (A.map (algebraMap ℚ ℂ)))
    (s.map (f := algebraMap ℚ ℂ)).squarefree (by
      rw [aeval_algHom_apply, w149089, minpoly.aeval, Matrix.map_zero _ (map_zero _), map_zero])).iSup_eigenspace_eq_top
  have t : ⊤ ≤ LinearMap.eqLocus H.mulVecLin B.mulVecLin := this.ge.trans (iSup_le fun a z m =>
    (eq_or_ne z 0).elim (· ▸ zero_mem _) fun z0 => e a z z0 (by
      rw [Module.End.mem_eigenspace_iff, toLinAlgEquiv'_apply] at m; exact m))
  exact ext_iff_mulVec.2 fun v => t (Submodule.mem_top (x := v))
theorem w891608 {A : Matrix (Fin n) (Fin n) ℚ} (s : (minpoly ℚ A).Separable) {R : Subring ℂ} {T : Finset ℂ}
    (hT : ∀ a, w820043 (A.map (Rat.cast : ℚ → ℂ)) a → a ∈ T) (t : ∀ a ∈ T, a ∈ R) (r : ∀ i j, (A i j : ℂ) ∈ R) (q : ℕ) {κ : ℂ → ℤ}
    (e : ∀ (a : ℂ) z, A.map (Rat.cast : ℚ → ℂ) *ᵥ z = a • z → H *ᵥ z = (κ a : ℂ) • z) (i j : Fin n) :
    (∏ a ∈ T, ∏ b ∈ T.erase a, (q * (a - b))) * H i j ∈ R := by
  have k : (∏ a ∈ T, ∏ b ∈ T.erase a, (q * (a - b))) • H = aeval (A.map (Rat.cast : ℚ → ℂ)) (∑ a ∈ T,
      C (κ a * ∏ a' ∈ T.erase a, ∏ b ∈ T.erase a', (q * (a' - b))) * ∏ b ∈ T.erase a, (C (q : ℂ) * (X - C b))) :=
    w652441 s fun a z z0 m => by
      have w := hT a ⟨z, z0, m⟩
      rw [w601054 m, smul_mulVec, e a z m, smul_smul, eval_finsetSum, Finset.sum_eq_single_of_mem a w fun a' _ d => by
        rw [eval_mul, eval_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨d.symm, w⟩) (by simp)),
        ← Finset.mul_prod_erase _ _ w]
      simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      congr 1; ring
  let U := R.matrix.comap (aeval (R := ℂ) (A.map (Rat.cast : ℚ → ℂ))).toRingHom
  have c : ∀ a ∈ R, C a ∈ U := fun a m i j => by
    by_cases d : i = j <;> simp [algebraMap_matrix_apply, d, m]
  have x : X ∈ U := fun i j => by simpa using r i j
  exact (congrArg (· ∈ R) (congrFun₂ k i j)).mpr (sum_mem (S := U) (fun a m => mul_mem (c _ (mul_mem (intCast_mem R _)
    (prod_mem fun a' m' => prod_mem fun b m'' => mul_mem (natCast_mem R q)
      (sub_mem (t _ (Finset.mem_of_mem_erase m')) (t _ (Finset.mem_of_mem_erase m''))))))
    (prod_mem fun b m' => mul_mem (c _ (natCast_mem R q)) (sub_mem x (c _ (t _ (Finset.mem_of_mem_erase m')))))) i j)

def w599178 (q : ℕ) : Subring ℂ where
  carrier := {z | ∃ j : ℕ, IsIntegral ℤ ((q : ℂ) ^ j * z)}
  mul_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert a.mul b using 1; ring⟩
  one_mem' := ⟨0, by simpa using isIntegral_one⟩
  add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by
    convert (((isIntegral_natCast q).pow j).mul a).add (((isIntegral_natCast q).pow i).mul b) using 1; ring⟩
  zero_mem' := ⟨0, by simpa using isIntegral_zero⟩
  neg_mem' := fun ⟨i, a⟩ => ⟨i, by simpa using a.neg⟩
theorem w996471 {q : ℕ} (σ : ℂ ≃+* ℂ) (h : a ∈ w599178 q) : σ a ∈ w599178 q := h.imp fun j b => by simpa using map_isIntegral_int σ b
theorem v745907 {t : ℚ} {m : ℕ} (h : IsIntegral ℤ ((m : ℂ) * t)) : t.den ∣ m := by
  obtain ⟨u, e⟩ := (IsIntegrallyClosed.isIntegral_iff (K := ℚ) (x := m * t)).1
    ((isIntegral_algebraMap_iff (B := ℂ)).1 (by simpa using h))
  have : (t.den : ℤ) ∣ m * t.num := ⟨u, by
    have : (m : ℚ) * t.num = t.den * u := by rw [show (u : ℚ) = m * t from e, mul_left_comm, Rat.den_mul_eq_num]
    exact_mod_cast this⟩
  exact t.reduced.symm.dvd_of_dvd_mul_right (by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.2 this)
theorem w011351 {q : ℕ} {t : ℚ} (h : (t : ℂ) ∈ w599178 q) (c : t.den.Coprime q) : t.den = 1 :=
  let ⟨j, b⟩ := h; (c.pow_right j).eq_one_of_dvd (v745907 (by exact_mod_cast b))
theorem v467982 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (ex : ∀ ι : K →ₐ[ℚ] ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ a : K, σ a = ι a)
    (m : ∀ i, z i ∈ K) (φ : ℂ →ₗ[ℚ] ℚ) : (fun i => (φ (z i) : ℂ)) ∈ Submodule.span ℂ (Set.range fun σ : ℂ ≃+* ℂ => σ ∘ z) := by
  have := (linearIndependent_algHom_toLinearMap ℚ K ℂ).span_eq_top_of_card_eq_finrank' (by
    rw [AlgHom.card, Module.finrank_linearMap ℚ ℂ K ℂ, Module.finrank_self, mul_one])
  let ε : (K →ₗ[ℚ] ℂ) →ₗ[ℂ] Fin n → ℂ := ⟨⟨fun f i => f ⟨_, m i⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (Submodule.mem_comap (f := ε) (x := Algebra.linearMap ℚ ℂ ∘ₗ φ ∘ₗ K.val.toLinearMap)).1
    (Submodule.span_le.2 ?_ (this.ge trivial))
  rintro _ ⟨ι, rfl⟩
  obtain ⟨σ, e⟩ := ex ι
  exact Submodule.subset_span ⟨σ, funext fun i => e ⟨_, m i⟩⟩
theorem w692764 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (h : ∀ (ι : K →ₐ[ℚ] ℂ) a, ι a ∈ K) : IsGalois ℚ K :=
  IsGalois.of_card_aut_eq_finrank ℚ K ((Nat.card_eq_of_bijective (fun τ : K ≃ₐ[ℚ] K => K.val.comp τ.toAlgHom)
    ⟨fun _ _ e => AlgEquiv.ext fun a => Subtype.ext (AlgHom.congr_fun e a), fun ι =>
      ⟨AlgEquiv.ofBijective (ι.codRestrict K.toSubalgebra (h ι)) (AlgHom.bijective _), rfl⟩⟩).trans
    (Nat.card_eq_fintype_card.trans (AlgHom.card ℚ K ℂ)))
theorem w082776 (O : ValuationSubring ℂ) {a : ℂ} (h : IsIntegral ℤ a) : a ∈ O :=
  let ⟨b, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := ℂ)).1 h.tower_top; e ▸ b.2
theorem v511997 (O : ValuationSubring ℂ) {l : ℕ} (p : l.Prime) (h : O.valuation l < 1) {t : ℤ} (a : O.valuation t < 1) :
    (l : ℤ) ∣ t := by_contra fun d => by
  obtain ⟨u, v, e⟩ := (Nat.prime_iff_prime_int.1 p).coprime_iff_not_dvd.2 d
  have i := fun w : ℤ => (O.valuation_le_one_iff _).2 (intCast_mem O w)
  have := O.valuation.map_add_lt (x := u * l) (y := v * t) (by rw [map_mul]; exact (mul_le_of_le_one_left' (i u)).trans_lt h)
    (by rw [map_mul]; exact (mul_le_of_le_one_left' (i v)).trans_lt a)
  rw [show (u : ℂ) * l + v * t = 1 by exact_mod_cast e, map_one] at this
  exact this.false
theorem w877361 {Y : Set ℂ} (f : Y.Finite) (h : ∀ a ∈ Y, IsAlgebraic ℚ a) : ∃ M : ℕ, 0 < M ∧ ∀ a ∈ Y, IsIntegral ℤ (M * a) := by
  choose! y w253539 hy using fun a m => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (h a m)).exists_integral_multiple
  refine ⟨∏ a ∈ f.toFinset, (y a).natAbs, Finset.prod_pos fun a m => Int.natAbs_pos.2 (w253539 a (f.mem_toFinset.1 m)), fun a m => ?_⟩
  obtain ⟨t, e⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun a => (y a).natAbs) (f.mem_toFinset.2 m)))
  rw [← Int.cast_natCast, e]
  convert (isIntegral_intCast t).mul (hy a m) using 1
  rw [zsmul_eq_mul]; push_cast; ring
theorem w179884 {Y : Set ℂ} (f : Y.Finite) (h : ∀ a ∈ Y, IsAlgebraic ℚ a) : ∃ M : ℕ, 0 < M ∧ ∀ a ∈ Y, IsIntegral ℤ (M * a) ∧
    ∀ b ∈ Y, ∀ O : ValuationSubring ℂ, O.valuation (M * b - M * a) < 1 → O.valuation ((M ^ 2 : ℕ) : ℤ) < 1 ∨ b = a := by
  obtain ⟨m, m0, e⟩ := w877361 (f.union (f.image2 (fun a b => (b - a)⁻¹) f)) fun a x => x.elim (h a) (by
    rintro ⟨u, u1, w, w247127, rfl⟩; exact ((h w w247127).sub (h u u1)).inv)
  refine ⟨m, m0, fun a x => ⟨e a (.inl x), fun b y O v => or_iff_not_imp_right.2 fun d => ?_⟩⟩
  have := (O.valuation_le_one_iff _).2 (w082776 O (e _ (.inr ⟨a, x, b, y, rfl⟩)))
  rw [show (((m ^ 2 : ℕ) : ℤ) : ℂ) = m * (b - a)⁻¹ * (m * b - m * a) by have := sub_ne_zero.2 d; push_cast; field_simp, map_mul]
  exact (mul_le_of_le_one_left' this).trans_lt v
theorem w788783 {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {ν : AbsoluteValue ℂ ℝ} (w173738 : IsNonarchimedean ν) {p : ℕ} (p0 : p ≠ 0)
    (p1 : ν p < 1) (h : ∀ a ∈ K, ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, ν (a - q) < ε) :
    ∃ a : K, ν (a - 2) < 1 ∧ ∀ τ : K ≃ₐ[ℚ] K, τ ≠ 1 → ν (τ a - 1) < 1 := by
  have pc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0
  obtain ⟨b, w747348 : 1 < ν b, w583709 : ∀ τ : K ≃ₐ[ℚ] K, τ ≠ 1 → ν (τ b) < 1⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv
    (v := fun τ : K ≃ₐ[ℚ] K => ν.comp (K.val.comp τ.toAlgHom).toRingHom.injective)
    (fun τ => ⟨p, Nat.cast_ne_zero.2 p0, ((congrArg ν (map_natCast (K.val.comp τ.toAlgHom) p)).trans_lt p1).ne⟩) (fun τ τ' d e => d (AlgEquiv.ext fun a =>
      Subtype.ext (sub_eq_zero.1 (by_contra fun z => by
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (ν.pos z) p1
        obtain ⟨q, hq⟩ := h _ (τ a).2 _ (pow_pos (ν.pos pc) m)
        have k : ∀ ρ : K ≃ₐ[ℚ] K, ν (ρ ((a - q) / p ^ m)) < 1 ↔ ν (ρ a - q) < ν p ^ m := fun ρ => by
          rw [← div_lt_one (pow_pos (ν.pos pc) m), ← map_pow, ← map_div₀]; simp
        have := (w173738 _ _).trans_lt (max_lt hq ((ν.map_neg _).trans_lt ((k τ').1 (e.lt_one_iff.1 ((k τ).2 hq)))))
        rw [← sub_eq_add_neg, sub_sub_sub_cancel_right] at this
        exact hm.not_gt this)))) 1
  have k : ∀ x y : ℂ, ν x < ν y → ν y ≤ ν (x + y) := fun x y l => by
    have := w173738 (-x) (x + y)
    rw [neg_add_cancel_left, ν.map_neg] at this
    exact (le_max_iff.1 this).resolve_left l.not_ge
  have t := w747348.trans_le (k 1 b (ν.map_one.trans_lt w747348))
  refine ⟨1 + b / (1 + b), ?_, fun τ d => ?_⟩
  · have : (1 : ℂ) + b ≠ 0 := ν.pos_iff.1 (one_pos.trans t)
    rw [show (((1 + b / (1 + b) : K) : ℂ) - 2) = -(1 + b : ℂ)⁻¹ by push_cast; field_simp; ring, ν.map_neg, map_inv₀]
    exact inv_lt_one_of_one_lt₀ t
  · have := k (τ b) 1 ((w583709 τ d).trans_eq ν.map_one.symm)
    rw [ν.map_one, add_comm] at this
    rw [show ((τ (1 + b / (1 + b)) : K) : ℂ) - 1 = τ b / (1 + τ b) by simp, map_div₀]
    exact (div_le_self (ν.nonneg _) this).trans_lt (w583709 τ d)
theorem w972962 {X : ℝ} (h : 2 ≤ X) (c : ℕ) : (c : ℝ) ≤ X ^ c :=
  (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast c.lt_two_pow_self.le).trans (pow_le_pow_left₀ zero_le_two h c)
theorem w280941 {N : ℕ} (h : 0 < N) : 1 ≤ Real.log (3 * N) ∧ Real.log N ≤ Real.log (3 * N) := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast h
  exact ⟨(Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three]), Real.log_le_log (by linarith) (by linarith)⟩
theorem v896483 {c b d : ℕ} (g : ∀ d N : ℕ, (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ c → N ≤ (d + 2) ^ b) {G : ℕ → Prop} {A : ℝ} (a : 0 ≤ A)
    (h : ∀ r, 0 < r → ∃ p, G p ∧ 0 < p ∧ ¬ p ∣ r ∧ (p : ℝ) ≤ (A + Real.log r + 2) ^ c) (j : ℕ) :
    j ≤ d + 1 → ∃ s : Finset ℕ, s.card = j ∧ ∀ p ∈ s, G p ∧ 0 < p ∧ p ≤ (⌈A⌉₊ + d + 2) ^ b := by
  induction j with
  | zero => exact fun _ => ⟨∅, rfl, nofun⟩
  | succ j ih =>
    intro l
    obtain ⟨s, rfl, hs⟩ := ih (by omega)
    have w575353 := Finset.prod_pos (f := id) fun p m => (hs p m).2.1
    obtain ⟨p, p1, p2, w042049, w182631⟩ := h _ w575353
    refine ⟨insert p s, Finset.card_insert_of_notMem fun m => w042049 (Finset.dvd_prod_of_mem id m),
      Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨p1, p2, not_lt.1 fun t => t.not_ge (g _ _ (w182631.trans (pow_le_pow_left₀ ?_ ?_ c)))⟩, hs⟩⟩
    · have := Real.log_natCast_nonneg (∏ i ∈ s, id i); linarith
    · have := Real.log_le_log (Nat.cast_pos.2 w575353) (Nat.cast_le.2 ((Finset.prod_le_pow_card s id p fun q m =>
        ((hs q m).2.2.trans t.le)).trans (Nat.pow_le_pow_right p2 (show s.card ≤ d by omega))))
      rw [Nat.cast_pow, Real.log_pow] at this
      push_cast at this ⊢
      nlinarith [w280941 p2, Nat.le_ceil A, Nat.cast_nonneg (α := ℝ) d]
end w581521.w925767
