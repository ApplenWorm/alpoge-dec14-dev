import P.M85682
noncomputable section
open MvPolynomial w341306
namespace w675311.w101995
variable {s N d : ℕ} {A : Type} [CommRing A]
def w353116 : w572068 s N A →ₐ[A] MvPolynomial (Fin s × Fin N) (v288669 N A) := aeval fun q => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1
theorem w586118 (F : w572068 s N A) (β : v167553 s N d) : w553143 d F β = (w353116 F).coeff β.1 := rfl
theorem w974619 (i : Fin N) : w353116 (X (0, i) : w572068 s N A) = C (X i) := aeval_X _ _
theorem w936609 (l : Fin s) (i : Fin N) : w353116 (X (l.succ, i) : w572068 s N A) = X (l, i) := aeval_X _ _
theorem w987188 (a : A) : w353116 (C a : w572068 s N A) = C (C a) := aeval_C _ _
def ex (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) : v973332 s N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun q => Fin.cases (α q.2) (fun l => β (l, q.2)) q.1
theorem w720762 (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (i : Fin N) : ex β α (0, i) = α i := rfl
theorem w780557 (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (l : Fin s) (i : Fin N) : ex β α (l.succ, i) = β (l, i) := rfl
theorem w788311 (γ : v973332 s N →₀ ℕ) : ∃ β α, ex β α = γ :=
  ⟨Finsupp.equivFunOnFinite.symm fun q => γ (q.1.succ, q.2), Finsupp.equivFunOnFinite.symm fun i => γ (0, i),
    Finsupp.ext fun ⟨l, i⟩ => Fin.cases rfl (fun _ => rfl) l⟩
theorem w712045 {β β' : Fin s × Fin N →₀ ℕ} {α α' : Fin N →₀ ℕ} (h : ex β α = ex β' α') : β = β' ∧ α = α' :=
  ⟨Finsupp.ext fun q => DFunLike.congr_fun h (q.1.succ, q.2), Finsupp.ext fun i => DFunLike.congr_fun h (0, i)⟩
theorem w318914 (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (c : A) : w353116 (monomial (ex β α) c) = monomial β (monomial α c) := by
  simp only [monomial_eq, Finsupp.prod_pow, map_mul, map_prod, map_pow, Fintype.prod_prod_type, Fin.prod_univ_succ, w974619, w936609, w987188, w720762, w780557,
    mul_assoc]
theorem v325187 (F : w572068 s N A) (β α) : ((w353116 F).coeff β).coeff α = F.coeff (ex β α) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq]
  | monomial γ c =>
    obtain ⟨β', α', rfl⟩ := w788311 γ
    rw [w318914, coeff_monomial, coeff_monomial]
    by_cases h : β' = β
    · subst h
      rw [if_pos rfl, coeff_monomial]
      exact if_congr ⟨fun h => h ▸ rfl, fun h => (w712045 h).2⟩ rfl rfl
    · rw [if_neg h, if_neg fun e => h (w712045 e).1]
      rfl
theorem wt {σ : Type} [Fintype σ] (β : σ →₀ ℕ) : Finsupp.weight (1 : σ → ℕ) β = ∑ i, β i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp
theorem w457948 {β : Fin s × Fin N →₀ ℕ} {α : Fin N →₀ ℕ} (h : ex β α ∈ w141595 s N d) : ∑ i, α i = d ∧ ∑ q, β q = s * d := by
  have := (Finset.mem_filter.1 h).2
  refine ⟨this 0, ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun l _ => show ∑ i, β (l, i) = d from this l.succ]
  simp
theorem hom {F : w572068 s N A} (h : w294144 d F) : (w353116 F).IsHomogeneous (s * d) := fun β n => by
  obtain ⟨α, hα⟩ := ne_zero_iff.1 n
  exact (wt β).trans (w457948 (h (mem_support_iff.2 (v325187 F β α ▸ hα)))).2
theorem v657442 {F : w572068 s N A} (h : (w353116 F).IsHomogeneous (s * d)) (T : v288669 N A →ₐ[A] v288669 N A) (β) :
    T ((w353116 F).coeff β) ∈ Submodule.span A (Set.range fun β => T (w553143 d F β)) := by
  by_cases z : (w353116 F).coeff β = 0
  · rw [z, map_zero]
    exact zero_mem _
  · exact Submodule.subset_span ⟨⟨β, Finset.mem_finsuppAntidiag.2 ⟨(wt β).symm.trans (h z), Finset.subset_univ _⟩⟩, rfl⟩
def w603763 (g : Matrix (Fin N) (Fin N) A) : MvPolynomial (Fin s × Fin N) (v288669 N A) →ₐ[v288669 N A] MvPolynomial (Fin s × Fin N) (v288669 N A) :=
  aeval fun q => map C (∑ j, C (g q.2 j) * X (q.1, j))
theorem w891402 (g : Matrix (Fin N) (Fin N) A) {Q : MvPolynomial (Fin s × Fin N) (v288669 N A)} {U : Submodule A (v288669 N A)} (h : ∀ β, Q.coeff β ∈ U) (β) :
    (w603763 g Q).coeff β ∈ U := by
  rw [w603763, aeval_def, eval₂_eq', coeff_sum]
  refine sum_mem fun γ _ => ?_
  simp only [← map_pow, ← map_prod]
  rw [algebraMap_eq, coeff_C_mul, coeff_map, mul_comm, C_mul']
  exact U.smul_mem _ (h γ)
theorem w836067 {g h : Matrix (Fin N) (Fin N) A} (e : g * h = 1) (Q : MvPolynomial (Fin s × Fin N) (v288669 N A)) : w603763 h (w603763 g Q) = Q := by
  refine AlgHom.congr_fun (φ₁ := (w603763 h).comp (w603763 g)) (φ₂ := AlgHom.id _ _) (algHom_ext fun q => ?_) Q
  simp only [w603763, AlgHom.comp_apply, aeval_X, map_sum, map_mul, map_C, map_X, aeval_C, algebraMap_eq, AlgHom.id_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_mul, ← map_sum, ← Matrix.mul_apply, e, Matrix.one_apply]
  rw [Finset.sum_eq_single q.2 (fun j _ n => by simp [n.symm]) (by simp)]
  simp
theorem w564943 (g : Matrix (Fin N) (Fin N) A) {Q : MvPolynomial (Fin s × Fin N) (v288669 N A)} {n : ℕ} (h : Q.IsHomogeneous n) : (w603763 g Q).IsHomogeneous n :=
  one_mul n ▸ h.aeval _ fun q => IsHomogeneous.map (IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _) _
def w582664 (g : Matrix (Fin N) (Fin N) A) : v288669 N A →ₐ[A] v288669 N A := aeval fun i => ∑ j, C (g i j) * X j
theorem w242200 (g : Matrix (Fin N) (Fin N) A) (F : w572068 s N A) : w353116 (w547636 g F) = w603763 g (map (w582664 g : v288669 N A →+* v288669 N A) (w353116 F)) := by
  unfold w547636
  induction F using MvPolynomial.induction_on with
  | C a => simp [w987188, w603763, w582664]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp =>
    obtain ⟨l, i⟩ := q
    simp only [map_mul, hp]
    refine congrArg _ (Fin.cases ?_ (fun l => ?_) l) <;> simp [w974619, w936609, w987188, w603763, w582664]
theorem w489252 (F : w572068 s N A) (i : Fin N) (β) : (w353116 (pderiv (0, i) F)).coeff β = pderiv i ((w353116 F).coeff β) := by
  ext α
  rw [v325187, coeff_pderiv, coeff_pderiv, v325187, w720762]
  refine congrArg (F.coeff · * _) (Finsupp.ext fun ⟨l, j⟩ => Fin.cases ?_ (fun l => ?_) l) <;>
    simp [w720762, w780557, Finsupp.single_apply, (Fin.succ_ne_zero _).symm]
theorem w565009 (F : w572068 s N A) (l : Fin s) (i : Fin N) (β) :
    (w353116 (pderiv (l.succ, i) F)).coeff β = ((β (l, i) : A) + 1) • (w353116 F).coeff (β + Finsupp.single (l, i) 1) := by
  ext α
  rw [v325187, coeff_pderiv, MvPolynomial.coeff_smul, v325187, w780557, smul_eq_mul, mul_comm]
  refine congrArg (_ * F.coeff ·) (Finsupp.ext fun ⟨l, j⟩ => Fin.cases ?_ (fun l => ?_) l) <;>
    simp [w720762, w780557, Finsupp.single_apply]
theorem v044035 : w416430 := by
  classical
  refine fun s N d => ⟨⟨fun β => ex β.1, fun γ h => ?_, fun A _ F β => v325187 F β.1⟩, fun A _ F h => ⟨fun β α n =>
    (wt α).trans (w457948 (h (mem_support_iff.2 (v325187 F β.1 α ▸ n)))).1, fun g => le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun Y β => ?_⟩⟩
  · obtain ⟨β, α, rfl⟩ := w788311 γ
    exact ⟨⟨β, Finset.mem_finsuppAntidiag.2 ⟨(w457948 h).2, Finset.subset_univ _⟩⟩, α, rfl⟩
  · rintro _ ⟨β, rfl⟩
    rw [w586118, w242200]
    exact w891402 _ (fun β => by rw [coeff_map]; exact v657442 (hom h) (w582664 g.val) β) _
  · rintro _ ⟨β, rfl⟩
    have := w891402 (g⁻¹).val (v657442 (F := w547636 g.val F) (d := d) (w242200 g.val F ▸ w564943 _ ((hom h).map _)) (AlgHom.id _ _)) β.1
    rwa [w242200, w836067 g.mul_inv, coeff_map] at this
  · simp only [w586118, w393319, v089970, Fin.sum_univ_succ, map_add, map_sum, map_mul, w987188, w974619, w936609, MvPolynomial.coeff_add, coeff_sum, coeff_C_mul, w489252,
      add_sub_cancel_left]
    refine sum_mem fun l _ => sum_mem fun i _ => sum_mem fun j _ => ?_
    rw [C_mul', coeff_X_mul']
    split_ifs
    · rw [w565009]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (v657442 (hom h) (AlgHom.id _ _) _))
    · exact Submodule.smul_mem _ _ (zero_mem _)
end w675311.w101995
