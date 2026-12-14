import P.M53575
import P.M13170
import P.M95035

set_option autoImplicit false
noncomputable section
namespace w581521.LT.A.K
open Matrix w581521.L Module Polynomial
open w581521.w209888 (w579530 wt v817048 w831843 w415322 w219048)
open Algebra (adjoin)
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {A M N : w427199 n K} {ψ : K → K} {V W I : w579530 n K} {a b c s h u v w x y z : w295602 n K}
  {μ : K} {p q r : ℤ → Prop}

def w751243 (A M : w427199 n K) (ψ : K → K) : Prop := ∀ μ v, A *ᵥ v = μ • v → M *ᵥ v = ψ μ • v
def v593690 (A : w427199 n K) : Prop := ∀ W : w579530 n K, (∀ (μ : K) v, A *ᵥ v = μ • v → v ∈ W) → ∀ v, v ∈ W
theorem w468006 (A : w427199 n K) (f : K[X]) : w751243 A (aeval A f) fun μ => f.eval μ := fun μ v e => by
  have : ∀ k : ℕ, A ^ k *ᵥ v = μ ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  simp only [aeval_eq_sum_range, eval_eq_sum_range, sum_mulVec, smul_mulVec, this, Finset.sum_smul, mul_smul]
theorem w309092 : μ ∈ spectrum K A ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec, eq_comm]
theorem w732004 (A : w427199 n K) (ψ : K → K) : ∃ M ∈ adjoin K {A}, w751243 A M ψ := by
  classical
  refine ⟨_, aeval_mem_adjoin_singleton K A (p := Lagrange.interpolate A.finite_spectrum.toFinset id ψ), fun μ v e => ?_⟩
  obtain rfl | d := eq_or_ne v 0
  · simp
  exact (w468006 A _ μ v e).trans (congrArg (· • v) (Lagrange.eval_interpolate_at_node ψ (Set.injOn_id _)
    ((Set.Finite.mem_toFinset _).2 (w309092.2 ⟨v, d, e⟩))))
theorem w804949 (m : M ∈ adjoin K {A}) : ∃ ψ, w751243 A M ψ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨f, rfl⟩ := m
  exact ⟨_, w468006 A f⟩
theorem v593690.ext (d : v593690 A) (e : ∀ (μ : K) v, A *ᵥ v = μ • v → M *ᵥ v = N *ᵥ v) : M = N :=
  ext_iff_mulVec.2 (d (LinearMap.eqLocus M.mulVecLin N.mulVecLin) e)
theorem v593690.v376620 (d : v593690 A) (m : M ∈ adjoin K {A}) : v593690 M := fun W e => (w804949 m).elim fun _ k => d W fun μ v f => e _ v (k μ v f)
theorem v593690.v509008 (d : v593690 A) (e : w751243 A M ψ) : M ∈ adjoin K {A} := by
  obtain ⟨N, m, f⟩ := w732004 A ψ
  rwa [d.ext fun μ v k => (e μ v k).trans (f μ v k).symm]
theorem w006465 (m : M ∈ adjoin K {A}) (e : ∀ v ∈ W, A *ᵥ v ∈ W) : ∀ v ∈ W, M *ᵥ v ∈ W := by
  induction m using Algebra.adjoin_induction with
  | mem x k => rwa [show x = A from k]
  | algebraMap t => exact fun v k => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem t k
  | add _ _ _ _ f g => exact fun v k => by rw [add_mulVec]; exact add_mem (f v k) (g v k)
  | mul _ _ _ _ f g => exact fun v k => by rw [← mulVec_mulVec]; exact f _ (g v k)
theorem w547646 (m : M ∈ adjoin K {A}) (k : N ∈ adjoin K {M}) : N ∈ adjoin K {A} :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 m) k
theorem v593690.v308409 (d : v593690 A) (μ : K) : ∃ M ∈ adjoin K {A}, ∀ v, M *ᵥ (A - μ • 1) *ᵥ (A - μ • 1) *ᵥ v = (A - μ • 1) *ᵥ v := by
  obtain ⟨M, m, f⟩ := w732004 A fun t => (t - μ)⁻¹
  refine ⟨M, m, d (LinearMap.eqLocus (M.mulVecLin ∘ₗ (A - μ • 1).mulVecLin ∘ₗ (A - μ • 1).mulVecLin) (A - μ • 1).mulVecLin)
    fun t v e => show M *ᵥ (A - μ • 1) *ᵥ (A - μ • 1) *ᵥ v = (A - μ • 1) *ᵥ v from ?_⟩
  have : (A - μ • 1) *ᵥ v = (t - μ) • v := by rw [sub_mulVec, smul_mulVec, one_mulVec, e, sub_smul]
  simp only [this, mulVec_smul, f t v e, smul_smul]
  rw [mul_self_mul_inv]
theorem v593690.w883369 (d : v593690 A) : ∃ M ∈ adjoin K {A}, ∀ v, A *ᵥ (v - M *ᵥ A *ᵥ v) = 0 ∧ M *ᵥ A *ᵥ v = A *ᵥ M *ᵥ v := by
  obtain ⟨M, m, f⟩ := d.v308409 0
  have c : ∀ v, M *ᵥ A *ᵥ v = A *ᵥ M *ᵥ v := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute m (.refl A)).eq]
  simp only [zero_smul, sub_zero] at f
  exact ⟨M, m, fun v => ⟨by rw [mulVec_sub, ← c, f, sub_self], c v⟩⟩
theorem v593690.v072991 (d : v593690 A) : ∃ (m : ℕ) (e : Basis (Fin m) K (w295602 n K)) (t : Fin m → K), ∀ i, A *ᵥ e i = t i • e i := by
  have k : ⊤ ≤ Submodule.span K {v | ∃ μ : K, A *ᵥ v = μ • v} := fun v _ => d _ (fun μ v e => Submodule.subset_span (by exact ⟨μ, e⟩)) v
  have := FiniteDimensional.fintypeBasisIndex (Basis.ofSpan k)
  choose t ht using fun i => Basis.ofSpan_subset k ⟨(Fintype.equivFin _).symm i, rfl⟩
  exact ⟨_, (Basis.ofSpan k).reindex (Fintype.equivFin _), t, fun i => by rw [Basis.reindex_apply]; exact ht i⟩
theorem w767590 {m : ℕ} (e : Basis (Fin m) K (w295602 n K)) {t : Fin m → K} (k : ∀ i, A *ᵥ e i = t i • e i) : A.trace = ∑ i, t i := by
  rw [← trace_toLin'_eq, LinearMap.trace_eq_matrix_trace K e]
  exact Finset.sum_congr rfl fun i _ => by simp [LinearMap.toMatrix_apply, k]
theorem w210519 : IsNilpotent A ↔ A.charpoly = X ^ n :=
  ⟨fun k => by simpa [sub_eq_zero] using (isNilpotent_charpoly_sub_pow_of_isNilpotent k).eq_zero,
    fun k => ⟨n, by simpa [k] using A.aeval_self_charpoly⟩⟩
section
variable [IsAlgClosed K]
theorem w450410 (k : End.IsSemisimple (toLinAlgEquiv' A)) : v593690 A := fun W e _ =>
  (k.iSup_eigenspace_eq_top.ge.trans (iSup_le fun μ v f => e μ v (End.mem_eigenspace_iff.1 f))) trivial
theorem w210344 (k : (minpoly K A).Separable) : v593690 A := w450410 (End.isSemisimple_of_squarefree_aeval_eq_zero k.squarefree (by
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]))
theorem w448031 (e : ∀ v ∈ W, A *ᵥ v ∈ W) (m : w ∈ W) (d : w ≠ 0) : ∃ v ∈ W, v ≠ 0 ∧ ∃ μ : K, A *ᵥ v = μ • v := by
  have : Nontrivial W := ⟨⟨⟨w, m⟩, 0, fun k => d (congrArg Subtype.val k)⟩⟩
  obtain ⟨μ, k⟩ := End.exists_eigenvalue (A.mulVecLin.restrict e)
  obtain ⟨v, f⟩ := k.exists_hasEigenvector
  exact ⟨v, v.2, fun z => f.2 (Subtype.ext z), μ, congrArg Subtype.val f.apply_eq_smul⟩
end

variable (L) in
def w760178 : w295602 n K →ₗ[K] w295602 n K →ₗ[K] w295602 n K := LinearMap.mk₂ K (fun x y => ad L K x *ᵥ y) (fun x y z => by rw [w512220, add_mulVec])
  (fun c x y => by rw [w758509, smul_mulVec]) (fun _ _ _ => mulVec_add _ _ _) fun _ _ _ => mulVec_smul _ _ _
variable (L) in
def w496529 : w295602 n K →ₗ[K] w295602 n K →ₗ[K] K := LinearMap.mk₂ K (fun x y => x ⬝ᵥ w825663 L K *ᵥ y) (fun _ _ _ => add_dotProduct _ _ _)
  (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => by rw [mulVec_add, dotProduct_add]) fun _ _ _ => by rw [mulVec_smul, dotProduct_smul]
theorem w405808 (x y : w295602 n K) : w496529 L x y = w496529 L y x := w198395 x y
theorem w090977 (x u v : w295602 n K) : w496529 L (ad L K x *ᵥ u) v = -w496529 L u (ad L K x *ᵥ v) := w519622 x u v
theorem w820623 (e : ad L K x *ᵥ y = 0) : ad L K y *ᵥ x = 0 := by rw [w605519, e, neg_zero]
theorem w244791 (e : ad L K x *ᵥ y = 0) : Commute (ad L K x) (ad L K y) := sub_eq_zero.1 (by rw [← w343292, e, w611040])
theorem w999931 (e : ad L K x *ᵥ y = 0) (k : IsNilpotent (ad L K y)) : w496529 L x y = 0 :=
  (w891079 x y).trans (isNilpotent_trace_of_isNilpotent ((w244791 e).isNilpotent_mul_left k)).eq_zero
variable (L h p) in
def w997872 : w579530 n K := ⨆ i, ⨆ _ : p i, wt L h i
theorem w399985 {i : ℤ} (k : p i) (e : ad L K h *ᵥ v = (i : K) • v) : v ∈ w997872 L h p :=
  Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem k (End.mem_eigenspace_iff.2 e))
theorem w346857 (W : w579530 n K) (e : ∀ i, p i → ∀ v, ad L K h *ᵥ v = (i : K) • v → v ∈ W) (m : v ∈ w997872 L h p) : v ∈ W :=
  (show w997872 L h p ≤ W from iSup_le fun i => iSup_le fun k v f => e i k v (End.mem_eigenspace_iff.1 f)) m
theorem w315486 (e : ∀ i, p i → q i) (m : v ∈ w997872 L h p) : v ∈ w997872 L h q := w346857 (w997872 L h q) (fun i k _ f => w399985 (e i k) f) m
theorem w033576 : v ∈ v817048 L h ↔ v ∈ w997872 L h fun _ => True := by
  rw [show v817048 L h = w997872 L h fun _ => True from iSup_congr fun i => (iSup_pos (f := fun _ : True => wt L h i) trivial).symm]
theorem w545043 (f : v817048 L h = ⊤) (v : w295602 n K) : v ∈ w997872 L h fun _ => True := w033576.1 (by rw [f]; trivial)
theorem w629544 {k : ℤ} (e : ∀ i, p i → i = k) (m : v ∈ w997872 L h p) : ad L K h *ᵥ v = (k : K) • v :=
  End.mem_eigenspace_iff.1 (w346857 (wt L h k) (fun i t _ f => End.mem_eigenspace_iff.2 (by rw [← e i t]; exact f)) m)
theorem w055699 (e : ∀ i, p i → i = 0) (m : v ∈ w997872 L h p) : ad L K h *ᵥ v = 0 := by simpa using w629544 e m
theorem w624824 (k : p 0) (e : ad L K h *ᵥ v = 0) : v ∈ w997872 L h p := w399985 k (by simpa using e)
theorem w372890 {T : Type} [AddCommGroup T] [Module K T] (β : w295602 n K →ₗ[K] w295602 n K →ₗ[K] T) (W : Submodule K T) (e : ∀ i j x y, p i → q j →
    ad L K h *ᵥ x = (i : K) • x → ad L K h *ᵥ y = (j : K) • y → β x y ∈ W) (m : x ∈ w997872 L h p) (m' : y ∈ w997872 L h q) : β x y ∈ W :=
  w346857 (W.comap (β.flip y)) (fun i k x f => w346857 (W.comap (β x)) (fun j t y g => e i j x y k t f g) m') m
theorem w991451 (e : ∀ i j, p i → q j → r (i + j)) (m : x ∈ w997872 L h p) (m' : y ∈ w997872 L h q) : ad L K x *ᵥ y ∈ w997872 L h r :=
  w372890 (w760178 L) _ (fun i j x y k t f g => w399985 (e i j k t) (show ad L K h *ᵥ ad L K x *ᵥ y = _ • ad L K x *ᵥ y by
    rw [v511422, f, g, w758509, smul_mulVec, mulVec_smul, Int.cast_add, add_smul])) m m'
variable [CharZero K]
theorem w676869 (e : ∀ i j, p i → q j → i + j ≠ 0) (m : x ∈ w997872 L h p) (m' : y ∈ w997872 L h q) : w496529 L x y = 0 :=
  w372890 (w496529 L) ⊥ (fun i j x y k t f g => mul_left_cancel₀ (Int.cast_ne_zero.2 (e i j k t)) (by
    have := w090977 (L := L) h x y
    rw [f, g, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
    push_cast; linear_combination this)) m m'
variable (L h p) in
theorem w314679 : ∃ M ∈ adjoin K {ad L K h}, ∀ q, ∀ v ∈ w997872 L h q,
    M *ᵥ v ∈ w997872 L h (fun i => q i ∧ p i) ∧ v - M *ᵥ v ∈ w997872 L h fun i => q i ∧ ¬ p i := by
  classical
  obtain ⟨M, m, f⟩ := w732004 (ad L K h) fun μ => if ∃ i : ℤ, p i ∧ μ = i then 1 else 0
  refine ⟨M, m, fun q v => w346857 ((w997872 L h fun i => q i ∧ p i).comap M.mulVecLin ⊓ (w997872 L h fun i => q i ∧ ¬ p i).comap
    (.id - M.mulVecLin)) fun i k v e => ?_⟩
  simp only [Submodule.mem_inf, Submodule.mem_comap, mulVecLin_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [f _ v e]
  by_cases t : p i
  · simp only [if_pos (⟨i, t, rfl⟩ : ∃ j : ℤ, p j ∧ (i : K) = j), one_smul, sub_self]
    exact ⟨w399985 ⟨k, t⟩ e, zero_mem _⟩
  · simp only [if_neg fun (⟨j, g, g'⟩ : ∃ j : ℤ, p j ∧ (i : K) = j) => t (Int.cast_injective g' ▸ g), zero_smul, sub_zero]
    exact ⟨zero_mem _, w399985 ⟨k, t⟩ e⟩
theorem w065835 (f : v817048 L h = ⊤) (nd : ∀ x ∈ V, (∀ y ∈ V, w496529 L x y = 0) → x = 0) (e : ∀ v ∈ V, ad L K h *ᵥ v ∈ V) (m : z ∈ V)
    (k : ∀ y ∈ V, y ∈ w997872 L h (fun i => ¬ p (-i)) → w496529 L z y = 0) : z ∈ w997872 L h p := by
  obtain ⟨M, m1, w066881⟩ := w314679 L h p
  obtain ⟨N, n1, w570428⟩ := w314679 L h fun i => ¬ p (-i)
  obtain ⟨w617143, w020316⟩ := w066881 _ z (w545043 f z)
  rw [sub_eq_zero.1 (nd _ (sub_mem m (w006465 m1 e z m)) fun y t => ?_)]
  · exact w315486 (fun _ => And.right) w617143
  obtain ⟨w223984, y2⟩ := w570428 _ y (w545043 f y)
  rw [← sub_add_cancel y (N *ᵥ y), map_add, w676869 (fun i j g g' o => g'.2 (by rw [neg_eq_of_add_eq_zero_left o]; exact g.2)) w020316 y2,
    map_sub, LinearMap.sub_apply, k _ (w006465 n1 e y t) (w315486 (fun _ => And.right) w223984),
    w676869 (fun i j g g' o => g'.2 (by rw [neg_eq_of_add_eq_zero_left o]; exact g.2)) w617143 w223984, sub_self, add_zero]
theorem w617935 {P : Type} [AddCommGroup P] [Module K P] [FiniteDimensional K P] (T : End K P) :
    ∃ k : ℕ, ∀ i : ℤ, k ≤ i.natAbs → T.eigenspace i = ⊥ := by
  obtain ⟨k, e⟩ := ((T.finite_hasEigenvalue.preimage (Int.cast_injective (α := K)).injOn).image Int.natAbs).bddAbove
  exact ⟨k + 1, fun i t => by_contra fun g => by have := e ⟨i, End.hasEigenvalue_iff.2 g, rfl⟩; omega⟩
variable (L x y) in
def w249114 : Prop := ∀ (m : ℕ) (ρ : w295602 n K →ₗ[K] w427199 m K), (∀ u v, ρ (Lie.w059037 L K u v) = ρ u * ρ v - ρ v * ρ u) →
  (ρ x).charpoly = (ρ y).charpoly
omit [CharZero K] in
theorem w249114.trans (e : w249114 L x y) (f : w249114 L y z) : w249114 L x z := fun m ρ k => (e m ρ k).trans (f m ρ k)
omit [CharZero K] in
theorem w249114.symm (e : w249114 L x y) : w249114 L y x := fun m ρ k => (e m ρ k).symm
omit [CharZero K] in
theorem w249114.ad (e : w249114 L x y) : (ad L K x).charpoly = (ad L K y).charpoly := e n (w447472 L K) w343292
theorem w458059 (m : x ∈ w997872 L h (0 ≤ ·)) (m' : y - x ∈ w997872 L h (· > 0)) : w249114 L y x := fun k ρ e => by
  obtain ⟨G, g1, g2, l, w731638⟩ : ∃ G : ℤ → Submodule K (w427199 k K), (∀ (i j : ℤ) X, i ≤ j → ρ h * X - X * ρ h = (j : K) • X → X ∈ G i) ∧
      (∀ i (W : Submodule K (w427199 k K)), (∀ (j : ℤ) X, i ≤ j → ρ h * X - X * ρ h = (j : K) • X → X ∈ W) → ∀ ⦃X⦄, X ∈ G i → X ∈ W) ∧
      ∃ l : ℕ, G l ≤ ⊥ := ⟨fun i => ⨆ j, ⨆ _ : i ≤ j, End.eigenspace (LinearMap.mulLeft K (ρ h) - LinearMap.mulRight K (ρ h)) j,
    fun i j X t f => Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem t (End.mem_eigenspace_iff.2 f)),
    fun i W t => SetLike.le_def.1 (iSup_le fun j => iSup_le fun f X g => t j X f (End.mem_eigenspace_iff.1 g)),
    (w617935 _).imp fun l t => iSup₂_le fun j f => (t j (by omega)).le⟩
  have w969539 : ∀ i j, ∀ X ∈ G i, ∀ Y ∈ G j, X * Y ∈ G (i + j) := fun i j X f Y g => g2 i ((G (i + j)).comap (LinearMap.mulRight K Y))
    (fun i' X t f => g2 j ((G (i + j)).comap (LinearMap.mulLeft K X)) (fun j' Y t' g => g1 _ (i' + j') (X * Y) (add_le_add t t') (by
      rw [Int.cast_add, add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← f, ← g]; noncomm_ring)) g) f
  have w120277 : ∀ i, ∀ v ∈ w997872 L h (i ≤ ·), ρ v ∈ G i := fun i v => w346857 ((G i).comap ρ) fun j t v f =>
    g1 i j _ t (by rw [← e, Lie.w059037, f, map_smul])
  have w393090 : 1 ∈ G 0 := g1 0 0 1 le_rfl (by simp)
  refine eq_of_infinite_eval_eq _ _ ((ρ x).finite_spectrum.infinite_compl.mono fun t f => ?_)
  have f' : IsUnit (t • 1 - ρ x) := Algebra.algebraMap_eq_smul_one (A := w427199 k K) t ▸ spectrum.notMem_iff.1 f
  obtain ⟨⟨Y, w223984⟩, y2⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft K (t • 1 - ρ x)).restrict (p := G 1) (q := G 1)
    fun Y g => w969539 0 1 _ (sub_mem ((G 0).smul_mem t w393090) (w120277 0 x m)) Y g) (fun Y Z g => Subtype.ext (f'.mul_left_cancel
      (congrArg Subtype.val g))) ⟨_, w120277 1 _ m'⟩
  replace y2 : (t • 1 - ρ x) * Y = ρ (y - x) := congrArg Subtype.val y2
  have w501625 : ∀ j : ℕ, Y ^ j ∈ G j := fun j => by
    induction j with
    | zero => exact w393090
    | succ j ih => rw [pow_succ]; exact w969539 _ _ _ ih _ w223984
  have w822701 := congrArg (eval 1) (w210519.1 ⟨l, w731638 (w501625 l)⟩)
  rw [eval_charpoly, map_one, eval_pow, eval_X, one_pow] at w822701
  rw [Set.mem_setOf, eval_charpoly, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal, ← mul_one (t • 1 - ρ x).det, ← w822701, ← det_mul,
    mul_sub, y2, mul_one, map_sub, sub_sub, add_sub_cancel]
theorem w268214 (m : y ∈ w997872 L h (· > 0)) : IsNilpotent (ad L K y) :=
  w210519.2 ((w458059 (zero_mem _) (by rwa [sub_zero])).ad.trans (w210519.1 (by rw [w611040]; exact .zero)))
omit [CharZero K] in
theorem w232229 (s : Lie.Sub L V) (k : ∀ x ∈ V, IsNilpotent (ad L K x)) (e : ∀ x ∈ V, ad L K z *ᵥ x ∈ V) (m : x ∈ V) : w496529 L z x = 0 := by
  obtain ⟨l, f⟩ := w459507 s k
  exact (w891079 _ _).trans (w961110 (fun k => (w111890 L V)^[k] ⊤) rfl (f ⊤) fun k v c => by
    rw [← mulVec_mulVec]; exact w530081 e (fun _ _ => Submodule.mem_top) _ _ (w097356 k x m v c))

variable {J : w295602 n ℝ} (w513829 : J ∈ w715738 L)
include w513829
theorem w490907 (e : ∀ y, w496529 L x y = 0) : x = 0 := eq_zero_of_mulVec_eq_zero (w084195 w513829) (funext fun i => by
  have := (w405808 (Pi.single i 1) x).trans (e _)
  rwa [show w496529 L _ x = _ from single_dotProduct _ _ i, one_mul] at this)
theorem w063307 (m : ad L K s ∈ adjoin K {ad L K b}) (e : ad L K b *ᵥ y = 0) : ad L K s *ᵥ y = 0 := w128633 w513829 (by
  rw [w343292, (Algebra.commute_of_mem_adjoin_singleton_of_commute m (w244791 e).symm).eq, sub_self])
theorem w810068 (s : Lie.Sub L V) (u : ∀ x ∈ V, IsNilpotent (ad L K x)) : ∃ h, v817048 L h = ⊤ ∧ V ≤ w997872 L h (· > 0) ∧
    ∀ z, (∀ x ∈ V, ad L K z *ᵥ x ∈ V) → z ∈ w997872 L h (0 ≤ ·) := by
  obtain ⟨N, ⟨n1, w570428, w074350, w809400⟩, w382937⟩ := (wellFounded_gt (α := w579530 n K)).has_min {N | V ≤ N ∧ Lie.Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ z, (∀ x ∈ V, ad L K z *ᵥ x ∈ V) → ∀ x ∈ N, ad L K z *ᵥ x ∈ N}
    ⟨V, le_rfl, s, u, fun _ => id⟩
  obtain ⟨m, e⟩ := w459507 w570428 w074350
  obtain ⟨o, w802905, w538570⟩ := w373250 (K := K) w513829
  obtain ⟨Q, w087246, w105579⟩ := w354120 L N
  have l1 : N ≤ Q := fun x a => (w105579 x).2 (w570428 x a)
  have w079641 : N ≤ o Q := fun x a => (w802905 _ x).2 fun z b => w232229 w570428 w074350 ((w105579 z).1 b) a
  have w166225 : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (w802905 _ _).2 fun w c =>
    neg_eq_zero.1 ((w519622 z w x).symm.trans ((w802905 _ x).1 b _ (w087246 z a w c)))
  have w285968 : Q ⊓ o Q = N := ((le_inf l1 w079641).eq_of_not_lt (w382937 _ ⟨n1.trans (le_inf l1 w079641), fun x a z b =>
    ⟨w087246 x a.1 z b.1, w166225 x a.1 z b.2⟩, fun x a => w701478 w513829 ((w105579 x).1 a.1) fun w c => (w802905 _ x).1 a.2 w ((w105579 w).2 c),
    fun z a x b => ⟨w087246 z ((w105579 z).2 (w809400 z a)) x b.1, w166225 z ((w105579 z).2 (w809400 z a)) x b.2⟩⟩)).symm
  have w924829 : ∀ k, (w111890 L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => w285968.le ⟨(w105579 v).2 fun x b => w605519 v x ▸ neg_mem (c (w097356 k x b v a)),
        w142468 (fun x b => w166225 x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := w090213 w513829 (e N) (fun x a z b => (w802905 _ z).1 (w079641 b) x (l1 a)) fun z c =>
    (w105579 z).1 ((w538570 Q).le ((w802905 _ z).2 fun x a => c x (w924829 m ((e _).trans_le bot_le) a)))
  exact ⟨h, h1, n1.trans_eq h2, fun z a => w065835 (V := ⊤) h1 (fun x _ k => w490907 w513829 fun y => k y trivial) (fun _ _ => trivial) trivial
    fun y _ k => w232229 w570428 w074350 (w809400 z a) (h2.ge (w315486 (q := (· > 0)) (fun i t => by omega) k))⟩
theorem w652621 (e : ad L K x *ᵥ y = 0) (k : IsNilpotent (ad L K (y - x))) : w249114 L y x := by
  have z : ∀ w, ad L K w *ᵥ (y - x) = 0 → ∀ v ∈ K ∙ (y - x), ad L K w *ᵥ v ∈ K ∙ (y - x) := fun w f v g => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 g
    rw [mulVec_smul, f, smul_zero]; exact zero_mem _
  obtain ⟨h, -, h2, h3⟩ := w810068 w513829 (V := K ∙ (y - x)) (fun w f => z w (by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [w758509, smul_mulVec, w567354, smul_zero])) fun w f => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [w758509]; exact k.smul t
  exact w458059 (h3 x (z x (by rw [mulVec_sub, e, w567354, sub_self]))) (h2 (Submodule.mem_span_singleton_self _))

end w581521.LT.A.K
