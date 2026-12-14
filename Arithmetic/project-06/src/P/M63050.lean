module
public import P.M57610
public import P.M91553

@[expose] public section
namespace w387988

open UpperHalfPlane

variable {N : ℕ} {I J K : AddSubgroup ℂ} {f g : ℍ → ℂ}

theorem w431735.mul (hN : 0 < N) (hIJ : ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K) (hf : w431735 N I f)
    (hg : w431735 N J g) : w431735 N K fun τ => f τ * g τ := by
  obtain ⟨A, β, hβ, hfd, w596599⟩ := hf
  obtain ⟨B, γ, hγ, hgd, hgs⟩ := hg
  refine ⟨A + B,
    fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, β kl.1 * γ kl.2,
    fun n => K.sum_mem fun kl _ => hIJ _ (hβ _) _ (hγ _), hfd.mul hgd, fun τ => ?_⟩
  have hsa := w935909.w258938 hN ⟨hfd, w596599⟩ τ
  have w718680 := w935909.w258938 hN ⟨hgd, hgs⟩ τ
  set q := Function.Periodic.qParam N τ
  have key :
      (fun n => (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, β kl.1 * γ kl.2) * q ^ n) =
        fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
          β kl.1 * q ^ kl.1 * (γ kl.2 * q ^ kl.2) := by
    funext n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl w794563 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at w794563
    rw [← w794563, pow_add]
    ring
  rw [key]
  convert (summable_norm_sum_mul_antidiagonal_of_summable_norm hsa w718680).of_norm.hasSum using 1
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsa w718680, (w596599 τ).tsum_eq,
    (hgs τ).tsum_eq, pow_add]
  ring


theorem w431735.pow (hN : 0 < N) {S : Subring ℂ} (hf : w431735 N S.toAddSubgroup f) (n : ℕ) :
    w431735 N S.toAddSubgroup fun τ => f τ ^ n := by
  induction n with
  | zero => simpa using w431735.const (N := N) (I := S.toAddSubgroup) (c := 1) S.one_mem
  | succ n ih =>
    simp only [pow_succ]
    exact w431735.mul hN (fun x hx y hy => S.mul_mem hx hy) ih hf

end w387988
