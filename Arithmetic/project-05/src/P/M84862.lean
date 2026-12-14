module
public import P.M94209

public section

noncomputable section

namespace w439130.v861911.w063824

open MvPolynomial Module w408040.w064542

namespace w815601

variable {K : Type} [Field K] {q N : ℕ}

theorem v782885 : Function.Injective (w420116.v896921 : w420116 q N → Fin q →₀ ℕ) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have := congrArg (fun d : Fin q →₀ ℕ => d i) h
  simpa [w420116.v896921] using this

theorem w338247 (μ : w420116 q N) : μ.v896921.degree = N := by
  rw [Finsupp.degree_eq_sum]
  simpa [w420116.v896921] using μ.2

theorem w898756 {d : Fin q →₀ ℕ} (hd : d.degree = N) : ∃ μ : w420116 q N, μ.v896921 = d := by
  rw [Finsupp.degree_eq_sum] at hd
  have hle : ∀ i, d i < N + 1 := fun i =>
    Nat.lt_succ_of_le (hd ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i))
  refine ⟨⟨fun i => ⟨d i, hle i⟩, hd⟩, ?_⟩
  ext i
  simp [w420116.v896921]

def v716576 : homogeneousSubmodule (Fin q) K N →ₗ[K] w420116 q N → K where
  toFun p μ := (p : MvPolynomial (Fin q) K).coeff μ.v896921
  map_add' p p' := by ext μ; simp
  map_smul' c p := by ext μ; simp

theorem w507589 : Function.Injective (v716576 : homogeneousSubmodule (Fin q) K N →ₗ[K] _) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  apply Subtype.ext
  ext d
  by_cases hd : d.degree = N
  · obtain ⟨μ, rfl⟩ := w898756 hd
    exact congrFun hp μ
  · exact ((mem_homogeneousSubmodule N _).1 p.2).coeff_eq_zero hd

theorem w759007 : Function.Surjective (v716576 : homogeneousSubmodule (Fin q) K N →ₗ[K] _) := by
  intro c
  refine ⟨⟨∑ μ, monomial μ.v896921 (c μ), ?_⟩, ?_⟩
  · refine Submodule.sum_mem _ fun μ _ => ?_
    rw [mem_homogeneousSubmodule]
    exact isHomogeneous_monomial _ (w338247 μ)
  · funext ν
    simp only [v716576, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      simp [v782885.ne hμ]
    · simp

def w537575 : Basis (w420116 q N) K (homogeneousSubmodule (Fin q) K N) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective v716576 ⟨w507589, w759007⟩)

theorem w743996 (p : homogeneousSubmodule (Fin q) K N) (μ : w420116 q N) :
    w537575.repr p μ = (p : MvPolynomial (Fin q) K).coeff μ.v896921 := by
  simp [w537575, v716576]

theorem w309538 (v : w420116 q N → homogeneousSubmodule (Fin q) K N) :
    w996708 (fun k => (v k : MvPolynomial (Fin q) K)) = w537575.toMatrix v := by
  ext μ k
  rw [Basis.toMatrix_apply, w743996]
  rfl

theorem v671289 {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module K M] (b : Basis ι K M)
    (f : M →ₗ[K] M) (v : ι → M) : b.toMatrix (fun k => f (v k)) = LinearMap.toMatrix b b f * b.toMatrix v := by
  ext i k
  simp only [Basis.toMatrix_apply, Matrix.mul_apply, LinearMap.toMatrix_apply]
  calc b.repr (f (v k)) i = b.repr (f (∑ j, b.repr (v k) j • b j)) i := by rw [b.sum_repr]
    _ = ∑ j, b.repr (f (b j)) i * b.repr (v k) j := by
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
        mul_comm]

end w815601

open w815601 in
theorem w756007 : w815601 := by
  intro K _ q N
  refine ⟨finrank_eq_card_basis w537575, fun G e he => ?_⟩
  classical
  let v : w420116 q N → homogeneousSubmodule (Fin q) K N := fun k =>
    ⟨e k, (mem_homogeneousSubmodule N _).2 (he k)⟩
  have h1 : w996708 e = w537575.toMatrix v := w309538 v
  have h2 : (w996708 fun k => subst G (e k)) = w537575.toMatrix (fun k => w185053 G N (v k)) :=
    w309538 (fun k => w185053 G N (v k))
  rw [h2, v671289, Matrix.det_mul, LinearMap.det_toMatrix, h1]

end w439130.v861911.w063824
