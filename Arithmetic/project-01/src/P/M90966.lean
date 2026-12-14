import Mathlib

noncomputable section
open MvPolynomial Set

namespace w675311.w843129
variable {K L σ ι B : Type} [Field K] [Field L] [Algebra K L]

theorem v080706 {π : L →ₗ[K] K} {g : MvPolynomial σ L} {g' : MvPolynomial σ K} (e : ∀ α, g'.coeff α = π (g.coeff α)) {d : ℕ} (h : g.IsHomogeneous d) :
    g'.IsHomogeneous d := fun α n => h fun z => n (by rw [e, z, map_zero])
theorem v891008 [Fintype ι] (β : Module.Basis B K L) (g : ι → MvPolynomial σ L) (g' : B → ι → MvPolynomial σ K)
    (e : ∀ b i α, (g' b i).coeff α = β.coord b ((g i).coeff α)) : ∃ s : Finset B, ∀ i, g i = ∑ b ∈ s, C (β b) * map (algebraMap K L) (g' b i) := by
  classical
  refine ⟨Finset.univ.biUnion fun i => (g i).support.biUnion fun α => (β.repr ((g i).coeff α)).support, fun i => MvPolynomial.ext _ _ fun α => ?_⟩
  simp only [coeff_sum, coeff_C_mul, coeff_map, e, Module.Basis.coord_apply]
  conv_lhs => rw [← β.linearCombination_repr ((g i).coeff α), Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [Algebra.smul_def, mul_comm]
  refine Finset.sum_subset (fun b m => ?_) fun b _ n => by rw [Finsupp.notMem_support_iff.1 n, map_zero, mul_zero]
  refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨α, mem_support_iff.2 fun z => ?_, m⟩⟩
  simp [z] at m

variable {I : Ideal (MvPolynomial σ K)} (fb : ∀ (ι κ : Type) [Fintype ι] (M : κ → ι → MvPolynomial σ K) (g : ι → MvPolynomial σ L) (π : L →ₗ[K] K),
  (∀ j, ∑ i, map (algebraMap K L) (M j i) * g i ∈ I.map (map (algebraMap K L))) →
    ∃ g' : ι → MvPolynomial σ K, (∀ i α, (g' i).coeff α = π ((g i).coeff α)) ∧ ∀ j, ∑ i, M j i * g' i ∈ I)
include fb
theorem v642264 [Fintype σ] (h : ∀ (e : ℕ) (g : σ → MvPolynomial σ K), (∀ l, (g l).IsHomogeneous (e + 1)) → (∀ l l', X l' ^ e * g l - X l ^ e * g l' ∈ I) →
      ∃ f : MvPolynomial σ K, f.IsHomogeneous 1 ∧ ∀ l, g l - X l ^ e * f ∈ I) (e : ℕ) (g : σ → MvPolynomial σ L) (a : ∀ l, (g l).IsHomogeneous (e + 1))
    (r : ∀ l l', X l' ^ e * g l - X l ^ e * g l' ∈ I.map (map (algebraMap K L))) :
    ∃ f : MvPolynomial σ L, f.IsHomogeneous 1 ∧ ∀ l, g l - X l ^ e * f ∈ I.map (map (algebraMap K L)) := by
  classical
  let β := Module.Basis.ofVectorSpace K L
  choose g' c m using fun b => fb σ (σ × σ) (fun j i => (if i = j.1 then X j.2 ^ e else 0) - if i = j.2 then X j.1 ^ e else 0) g (β.coord b)
    fun j => by simpa [sub_mul, apply_ite (map (algebraMap K L))] using r j.1 j.2
  choose f f1 f2 using fun b => h e (g' b) (fun l => v080706 (c b l) (a l)) fun l l' => by simpa [sub_mul] using m b (l, l')
  obtain ⟨s, hs⟩ := v891008 β g g' c
  refine ⟨∑ b ∈ s, C (β b) * map (algebraMap K L) (f b), .sum _ _ _ fun b _ => ((f1 b).map _).C_mul _, fun l => ?_⟩
  rw [hs l, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun b _ => ?_
  have := Ideal.mul_mem_left _ (C (β b)) (Ideal.mem_map_of_mem (map (algebraMap K L)) (f2 b l))
  rwa [map_sub, map_mul, map_pow, map_X, mul_sub, mul_left_comm] at this
theorem v657442 {G : ι → MvPolynomial σ K} {d : ℕ} (h : ∀ f ∈ I, f.IsHomogeneous d → f ∈ Submodule.span K (range G)) (f : MvPolynomial σ L)
    (m : f ∈ I.map (map (algebraMap K L))) (a : f.IsHomogeneous d) : f ∈ Submodule.span L (range fun j => map (algebraMap K L) (G j)) := by
  let β := Module.Basis.ofVectorSpace K L
  choose g' c q using fun b => fb Unit Unit (fun _ _ => 1) (fun _ => f) (β.coord b) fun _ => by simpa using m
  obtain ⟨s, hs⟩ := v891008 β (fun _ => f) g' c
  rw [hs ()]
  refine sum_mem fun b _ => ?_
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  have := h (g' b ()) (by simpa using q b ()) (v080706 (c b ()) a)
  generalize g' b () = u at this
  induction this using Submodule.span_induction with
  | mem u m => obtain ⟨j, rfl⟩ := m; exact Submodule.subset_span ⟨j, rfl⟩
  | zero => simp
  | add u v _ _ x y => rw [map_add]; exact add_mem x y
  | smul r u _ x => rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ x

end w675311.w843129
