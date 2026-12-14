import P.M20977

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w367924
open Matrix Polynomial Module LieAlgebra LieModule
open IsNilpotent (exp)

variable {ι R k K : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field k] [Field K] {c : ι → Matrix ι ι ℤ}
theorem v072991 {S : Set (ι → k)} (h : Submodule.span k S = ⊤) : ∃ P P' : Matrix ι ι k, P * P' = 1 ∧ ∀ i, Pᵀ i ∈ S := by
  let b := Basis.ofSpan h.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun k ι))
  refine ⟨_, _, (Pi.basisFun k ι).toMatrix_mul_toMatrix_flip b', fun i => ?_⟩
  have : b' i ∈ S := Basis.ofSpan_subset h.ge ⟨_, (b.reindex_apply _ i).symm⟩
  exact this
theorem w844219 (A P : Matrix ι ι R) (d : ι → R) : A * P = P * diagonal d ↔ ∀ i, A *ᵥ Pᵀ i = d i • Pᵀ i := by
  rw [← Matrix.ext_iff, forall_comm]
  simp only [funext_iff, mul_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm (d _)]
  rfl
abbrev w496833 (A : Matrix ι ι k) : Prop := End.IsSemisimple (toLin' A)
theorem w839832 [IsAlgClosed k] {κ : Type} (f : κ → Matrix ι ι k) (cm : ∀ i j, f i * f j = f j * f i) (s : ∀ i, w496833 (f i)) :
    ∃ (P P' : Matrix ι ι k) (d : κ → ι → k), P * P' = 1 ∧ ∀ j, f j * P = P * diagonal (d j) := by
  have := End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute (fun i => toLin' (f i))
    (fun i j _ => (toLin'_mul _ _).symm.trans ((congrArg _ (cm i j)).trans (toLin'_mul _ _))) fun i => End.iSup_maxGenEigenspace_eq_top _
  obtain ⟨P, P', e, h⟩ := v072991 (S := {v | ∃ χ : κ → k, ∀ j, f j *ᵥ v = χ j • v}) (top_unique (this.ge.trans (iSup_le fun χ v a =>
    Submodule.subset_span ⟨χ, fun j => End.mem_eigenspace_iff.1
      (((s j).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace _).le ((Submodule.mem_iInf _).1 a j))⟩)))
  choose χ h using h
  exact ⟨P, P', fun j i => χ i j, e, fun j => (w844219 _ _ _).2 fun i => h i j⟩
theorem w149089 (φ : K →+* k) (A : Matrix ι ι K) (p : K[X]) : (aeval A p).map φ = aeval (A.map φ) (p.map φ) :=
  (hom_eval₂ p _ φ.mapMatrix A).trans (by
    rw [aeval_def, eval₂_map]; congr 1; ext a i j; simp [algebraMap_matrix_apply, apply_ite φ])
theorem w646350 (φ : K →+* k) {A : Matrix ι ι K} (h : (minpoly K A).Separable) : w496833 (A.map φ) := by
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (h.map (f := φ)).squarefree ?_
  exact (aeval_algHom_apply toLinAlgEquiv' _ _).trans (by rw [← w149089, minpoly.aeval, Matrix.map_zero _ (map_zero φ), map_zero])
theorem lam {G κ : Type} [AddCommGroup G] [Finite κ] (a : κ → G) : ∃ f : G →+ ℚ, ∀ i, (∀ m : ℕ, 0 < m → m • a i ≠ 0) → f (a i) ≠ 0 := by
  let j := TensorProduct.mk ℤ ℚ G 1
  obtain ⟨f, h⟩ := exists_dual_forall_apply_ne_zero (K := ℚ) (fun i : {i // j (a i) ≠ 0} => j (a i.1)) fun i => i.2
  refine ⟨f.toAddMonoidHom.comp j.toAddMonoidHom, fun i t => h ⟨i, fun z => ?_⟩⟩
  obtain ⟨m, hm⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) j).1 z
  exact t m.1.natAbs (Int.natAbs_pos.2 (nonZeroDivisors.coe_ne_zero m)) (natAbs_nsmul_eq_zero.2 hm)
theorem w806138 (inj : ∀ x, w196419 c k x = 0 → x = 0) {P P' g : Matrix ι ι k} (e : P * P' = 1) {G : Type} [AddCommGroup G] (d : ι → G)
    (w408590 : ∀ i, d i ≠ 0 → ∀ m : ℕ, 0 < m → m • d i ≠ 0)
    (w779923 : ∀ i a b, (P' * w196419 c k (Pᵀ i) * P) a b ≠ 0 → d a = d i + d b ∧ (d i = 0 → a = b)) (h : g ∈ w591428 k c)
    (hg : ∀ a b, d a ≠ d b → (P' * g * P) a b = 0) (i : ι) (hi : d i = 0) : g *ᵥ Pᵀ i = Pᵀ i := by
  obtain ⟨f, hf⟩ := lam d
  exact w362322 inj e (f ∘ d) (fun j a b p => ⟨(congrArg f (w779923 j a b p).1).trans (f.map_add _ _), fun z => (w779923 j a b p).2
    (by_contra fun q => hf j (w408590 j q) z)⟩) h (fun a b p => hg a b fun q => p (congrArg f q)) i ((congrArg f hi).trans f.map_zero)
theorem w536605 {P P' A M : Matrix ι ι k} {d : ι → k} (e : P * P' = 1) (h : A * P = P * diagonal d) {u v : k}
    (r : A * M = u • (M * A) + v • M) {a b} (z : (P' * M * P) a b ≠ 0) : d a = u * d b + v := by
  have e' := mul_eq_one_comm.1 e
  have h' : P' * A = diagonal d * P' := by rw [← mul_one (P' * A), ← e, ← mul_assoc, mul_assoc P', h, ← mul_assoc, e', one_mul]
  have : diagonal d * (P' * M * P) = u • (P' * M * P * diagonal d) + v • (P' * M * P) := by
    rw [mul_assoc _ P, ← h, ← mul_assoc, ← mul_assoc, ← h', mul_assoc P' A, r]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have := congrFun (congrFun this a) b
  simp only [diagonal_mul, mul_diagonal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
  exact mul_right_cancel₀ z (by rw [this]; ring)
theorem w471465 {P P' A M : Matrix ι ι k} {d : ι → k} (e : P * P' = 1) (h : A * P = P * diagonal d)
    (s : ∀ i j, d i = d j → i = j ∨ d i = 0) (r : A * M = M * A) {μ : k} (z : ∀ v, A *ᵥ v = 0 → M *ᵥ v = μ • v) :
    ∃ γ, M * P = P * diagonal γ ∧ ∀ i, d i = 0 → γ i = μ := by
  classical
  refine ⟨fun i => if d i = 0 then μ else (P' * M * P) i i, (w844219 _ _ _).2 fun i => ?_, fun i a => if_pos a⟩
  split_ifs with p
  · exact z _ (by rw [(w844219 _ _ _).1 h, p, zero_smul])
  · have : M * P = P * (P' * M * P) := by simp only [← mul_assoc, e, one_mul]
    funext a
    refine (congrFun (congrFun this a) i).trans ((Finset.sum_eq_single i (fun j _ q => ?_) (by simp)).trans (mul_comm _ _))
    refine mul_eq_zero_of_right _ (by_contra fun t => ?_)
    have := w536605 e h (u := 1) (v := 0) (by simpa using r) t
    exact (s i j (by simpa using this.symm)).elim q.symm p

section
variable [Algebra K k]
theorem w423360 (φ : k →ₗ[K] K) (M : Matrix ι ι K) (y : ι → k) : φ ∘ (M.map (algebraMap K k) *ᵥ y) = M *ᵥ (φ ∘ y) := by
  ext; simp [mulVec, dotProduct, ← Algebra.smul_def]
theorem w577332 {y : ι → k} (h : ∀ φ : k →ₗ[K] K, φ ∘ y = 0) : y = 0 :=
  funext fun i => (forall_dual_apply_eq_zero_iff K _).1 fun φ => congrFun (h φ) i
variable (k) in
def ex (U : Submodule K (ι → K)) : Submodule k (ι → k) := .span k ((fun x => algebraMap K k ∘ x) '' U)
variable {U : Submodule K (ι → K)}
theorem w659246 {x} (h : x ∈ U) : algebraMap K k ∘ x ∈ ex k U := Submodule.subset_span ⟨x, h, rfl⟩
theorem w222813 {W : Submodule k (ι → k)} (h : ∀ x ∈ U, algebraMap K k ∘ x ∈ W) : ex k U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem w376827 {N : Matrix ι ι k} (h : ∀ x ∈ U, N *ᵥ (algebraMap K k ∘ x) = 0) {y} (m : y ∈ ex k U) : N *ᵥ y = 0 :=
  w222813 (W := LinearMap.ker N.mulVecLin) h m
theorem w466064 {y} : y ∈ ex k U ↔ ∀ φ : k →ₗ[K] K, φ ∘ y ∈ U := by
  obtain ⟨f, hf⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let π := LinearMap.toMatrix' (U.subtype ∘ₗ f)
  have p1 : ∀ x, π *ᵥ x = (f x).1 := fun x => by simp [π]
  have p2 : ∀ x ∈ U, (π - 1) *ᵥ x = 0 := fun x a => by
    rw [sub_mulVec, p1, one_mulVec, sub_eq_zero]; exact congrArg Subtype.val (LinearMap.congr_fun hf ⟨x, a⟩)
  refine ⟨fun h φ => ?_, fun h => ?_⟩
  · have := w423360 φ (π - 1) y
    rw [w376827 (fun x a => by rw [← w026011, p2 x a]; ext; simp) h, sub_mulVec, p1, one_mulVec,
      show φ ∘ (0 : ι → k) = 0 from funext fun _ => φ.map_zero, eq_comm, sub_eq_zero] at this
    exact this ▸ (f _).2
  · have : (π - 1).map (algebraMap K k) *ᵥ y = 0 := w577332 fun φ => by rw [w423360, p2 _ (h φ)]
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), sub_mulVec, one_mulVec, sub_eq_zero] at this
    rw [← this, show π.map (algebraMap K k) *ᵥ y = ∑ j, y j • algebraMap K k ∘ (π *ᵥ Pi.single j 1) by
      ext; simp [mulVec, dotProduct, mul_comm, Pi.single_apply]]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (w659246 (p1 _ ▸ (f _).2))
theorem w572076 {M : Matrix ι ι K} (h : ∀ x, M *ᵥ x = 0 → x ∈ U) {y : ι → k} (e : M.map (algebraMap K k) *ᵥ y = 0) : y ∈ ex k U :=
  w466064.2 fun φ => h _ (by rw [← w423360, e]; exact funext fun _ => φ.map_zero)
theorem w088624 : ∃ φ : k →ₗ[K] K, ∀ a, φ (algebraMap K k a) = a :=
  ((Algebra.linearMap K k).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap K k).injective)).imp
    fun _ h => LinearMap.congr_fun h
theorem w621835 {x} (h : algebraMap K k ∘ x ∈ ex k U) : x ∈ U :=
  let ⟨φ, a⟩ := w088624 (K := K) (k := k); (funext fun i => a (x i) : φ ∘ algebraMap K k ∘ x = x) ▸ w466064.1 h φ
end

variable (c) in
structure w670450 : Prop where
  alt : ∀ (R : Type) [CommRing R] (x y : ι → R), w196419 c R x *ᵥ y = -(w196419 c R y *ᵥ x)
  w059037 : ∀ (R : Type) [CommRing R] (x y : ι → R), w196419 c R (w196419 c R x *ᵥ y) = w196419 c R x * w196419 c R y - w196419 c R y * w196419 c R x
  nd : ∀ (K : Type) [Field K] [CharZero K] (y : ι → K), (∀ x, (w196419 c K x * w196419 c K y).trace = 0) → y = 0
def w776725 (_ : w670450 c) (R : Type) := ι → R
variable (h : w670450 c)
section
variable [Algebra ℚ R]
instance : LieRing (w776725 h R) :=
  { (inferInstance : AddCommGroup (ι → R)) with
    bracket := fun x y => w196419 c R x *ᵥ y
    add_lie := fun x y z => (congrArg (· *ᵥ z) ((w031982 c R).map_add x y)).trans (add_mulVec _ _ _)
    lie_add := fun _ _ _ => mulVec_add _ _ _
    lie_self := fun x : ι → R => (smul_eq_zero_iff_right (two_ne_zero (α := ℚ))).1
      ((two_smul ℚ (w196419 c R x *ᵥ x)).trans (add_eq_zero_iff_eq_neg.2 (h.alt R x x)))
    leibniz_lie := fun x y z : ι → R => show _ *ᵥ _ *ᵥ z = _ *ᵥ z + _ *ᵥ _ *ᵥ z by
      rw [h.w059037, sub_mulVec, mulVec_mulVec, mulVec_mulVec]; exact (sub_add_cancel (G := ι → R) _ _).symm }
instance : LieAlgebra R (w776725 h R) :=
  { (inferInstance : Module R (ι → R)) with lie_smul := fun _ _ _ => mulVec_smul _ _ _ }
instance : Module ℚ (w776725 h R) := inferInstanceAs (Module ℚ (ι → R))
instance : Module.Finite R (w776725 h R) := inferInstanceAs (Module.Finite R (ι → R))
include h in
theorem w670450.w232733 {x : ι → R} (n : IsNilpotent (w196419 c R x)) (y) :
    exp (w196419 c R x) * w196419 c R y = w196419 c R (exp (w196419 c R x) *ᵥ y) * exp (w196419 c R x) := by
  have e : ∀ v, exp (w196419 c R x) *ᵥ v = exp (toLinAlgEquiv' (w196419 c R x)) v := fun v => LinearMap.congr_fun (n.map_exp toLinAlgEquiv') v
  refine ext_iff_mulVec.2 fun z => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, e]
  have q : (LieDerivation.ad R (w776725 h R) x).toLinearMap = toLinAlgEquiv' (w196419 c R x) := LieDerivation.coe_ad_apply_eq_ad_apply _
  have := ((LieDerivation.ad R (w776725 h R) x).exp (q ▸ n.map toLinAlgEquiv')).map_lie y z
  have r := fun v => (LieDerivation.exp_map_apply (LieDerivation.ad R (w776725 h R) x) (q ▸ n.map toLinAlgEquiv') v).trans
    (congrArg (fun f : End R (w776725 h R) => exp f v) q)
  exact (r _).symm.trans (this.trans (congrArg₂ _ (r y) (r z)))
end
variable [CharZero k] [CharZero K]
include h
theorem w670450.inj (x : ι → k) (e : w196419 c k x = 0) : x = 0 := h.nd k x fun _ => by rw [e, mul_zero, trace_zero]
theorem w670450.w346350 (x : ι → k) : w196419 c k x *ᵥ x = 0 := lie_self (L := w776725 h k) x
theorem w670450.v124797 {x : ι → k} (n : IsNilpotent (w196419 c k x)) : exp (w196419 c k x) ∈ w591428 k c := by
  let y : ι → w678882 k := algebraMap k[X] (w678882 k) X • algebraMap k (w678882 k) ∘ x
  have m : IsNilpotent (w196419 c _ y) := by
    rw [w386937, map_smul, ← w386937, ← w600122]; exact (n.map (algebraMap k (w678882 k)).mapMatrix).smul _
  refine ⟨_, m.isUnit_exp, h.w232733 m, (m.map_exp (v994369 k).toRingHom.mapMatrix).trans ?_, (m.map_exp (v357555 k).toRingHom.mapMatrix).trans ?_⟩
  · rw [← IsNilpotent.exp_zero, ← (w031982 c k).map_zero]
    exact congrArg _ ((w600122 _ _).trans (congrArg _ (funext fun i => (map_mul (v994369 k) _ _).trans (by simp [w867895]))))
  · exact congrArg _ ((w600122 _ _).trans (congrArg _ (funext fun i => (map_mul (v357555 k) _ _).trans (by simp [w382692]))))
instance : IsKilling k (w776725 h k) := ⟨eq_bot_iff.2 fun x a => h.nd k x fun y => by
  have := (killingForm_apply_apply k (w776725 h k) y x).symm.trans ((LieIdeal.mem_killingCompl k _ _).1 a y trivial)
  rw [← trace_toLin'_eq, toLin'_mul]; exact this⟩
theorem w670450.w821038 [IsAlgClosed k] (𝔥 : Submodule k (ι → k)) (w085426 : ∀ a ∈ 𝔥, ∀ b ∈ 𝔥, w196419 c k a *ᵥ b = 0)
    (w831843 : ∀ x, (∀ a ∈ 𝔥, w196419 c k a *ᵥ x ∈ 𝔥) → x ∈ 𝔥) : ∃ (P P' : Matrix ι ι k) (d : 𝔥 → ι → k), P * P' = 1 ∧
      (∀ a, w196419 c k a.1 * P = P * diagonal (d a)) ∧ ∀ i j, (∀ a, d a i = d a j) → i = j ∨ ∀ a, d a i = 0 := by
  let H : LieSubalgebra k (w776725 h k) := ⟨𝔥, fun a b => (congrArg (· ∈ 𝔥) (w085426 _ a _ b)).mpr 𝔥.zero_mem⟩
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (w085426 _ x.2 _ y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => w831843 y ((LieSubalgebra.mem_normalizer_iff' H y).1 m)) H.le_normalizer⟩
  obtain ⟨P, P', d, e, f⟩ := w839832 (fun a : 𝔥 => w196419 c k a.1) (fun a b => sub_eq_zero.1 (by
    rw [← h.w059037, w085426 _ a.2 _ b.2]; exact (w031982 c k).map_zero)) fun a => IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (H := H) a.2
  refine ⟨P, P', d, e, f, fun i j q => or_iff_not_imp_right.2 fun z => by_contra fun n => ?_⟩
  have e' : ∀ j, P' *ᵥ Pᵀ j = Pi.single j 1 := fun j => funext fun a =>
    show (P' * P) a j = _ by rw [mul_eq_one_comm.1 e, Pi.single_apply]; rfl
  have m : ∀ l, (∀ a, d a i = d a l) → (Pᵀ l : w776725 h k) ∈ rootSpace H fun a => d a i := fun l r =>
    weightSpace_le_genWeightSpace (w776725 h k) _ ((mem_weightSpace (M := w776725 h k) _ _).2 fun a => r a ▸ (w844219 _ _ _).1 (f a) l)
  have n0 : Pᵀ i ≠ 0 := fun p => by simpa [p] using congrFun (e' i) i
  have s := IsKilling.finrank_rootSpace_eq_one (H := H) ⟨fun a => d a i, fun p => n0 (p.le (m i fun _ => rfl))⟩
    fun p => z (congrFun p)
  obtain ⟨u, hu⟩ := (finrank_eq_one_iff_of_nonzero' (⟨_, m i fun _ => rfl⟩ : rootSpace H fun a => d a i)
    fun p => n0 (congrArg Subtype.val p)).1 s ⟨_, m j q⟩
  have hu : u • Pᵀ i = Pᵀ j := congrArg Subtype.val hu
  have := congrFun (e' j) j
  rw [← hu, mulVec_smul, e'] at this
  simp [Ne.symm n] at this

end w581521.w367924
