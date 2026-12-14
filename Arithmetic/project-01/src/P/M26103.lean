module
public import P.M04227
public import P.M90723

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open v160468 Matrix

public theorem w109524 : w249991 := by
  intro p _ k E T T' _ _ _ _ _ _ _ 𝒮 M M' φ η η' u v s P₀ P δ' w778160 hcol hc hη w472162 w010919 l f e
  obtain ⟨δ, w287526, ϖ, hδ, hϖ, hP⟩ := hcol
  have : Nontrivial T := φ.w830426.domain_nontrivial
  have : CharP T p := charP_of_injective_algebraMap' k p
  have : CharP T' p := charP_of_injective_algebraMap' k p
  have : CharP M'.Total p := charP_of_injective_algebraMap M'.w335355.injective p
  set W := algebraMap 𝒮.Base M.w270233 (𝒮.jacobian f) with hW
  set x : 𝒮.Coord → M.w270233 := fun i => algebraMap 𝒮.Base M.w270233 (𝒮.frame f i) with hx
  set w := φ.w830426 (M.w335355.base W) ^ p with hw
  have w554030 : ∀ b, w * δ' b = φ.w830426 ((M.w802952 f).w900221 p M.w335355.base δ b) +
      ∑ i, δ' (x i) * φ.w830426 ((M.w802952 f).w293335 p M.w335355.base i b) := fun b => by
    simpa using (w102153 p M.w270233 T 𝒮.Coord x W (M.w802952 f) M.w335355.base δ hδ).2.2.2.2 T'
      φ.w830426 1 δ' w472162 b
  have hT := v412612 p 𝒮.dim 𝒮.order 𝒮.w987364 𝒮.w289150 M.w270233 M.Lift T M.Total M'.w270233 M'.Lift T'
    M'.Total (Option 𝒮.Coord) M.w335355 M'.w335355 φ (fun i => i.elim (M.w335355.base W ^ p) fun _ => 0)
    (fun i => i.elim ((M.w802952 f).w900221 p M.w335355.base δ) ((M.w802952 f).w293335 p M.w335355.base))
    (fun i => i.elim (w287526 f) (ϖ f)) 1 δ' w778160 (fun i => i.elim 1 fun j => δ' (x j)) w
    (fun i => by cases i; exacts [(hϖ f).1, (hϖ f).2 _]) w010919 (by simp [Fintype.sum_option, hw])
    (fun b => by simp [Fintype.sum_option, w554030 b])
  choose z hz using hT
  have key : ∀ a, w238639 M' l (φ.push (w287526 f a)) + ∑ i, δ' (x i) * w238639 M' l (φ.push (ϖ f i a)) =
      w * ∑ c, φ.matrix c a ^ p * w238639 M' l (w778160 c) := by
    intro a
    have h := congrArg (w492406 M' l) (hz a)
    simp only [map_add, map_sum, map_smul, w439907, w928759, smul_eq_mul,
      Fintype.sum_option, Option.elim, one_mul, add_zero] at h
    exact h.symm
  have w721131 : M.w335355.base W = M.coord (𝒮.red (𝒮.jacobian f)) := M.w698718 _
  have w908846 : ∀ c, ∑ a, φ.matrix c a * φ.w830426 (M.w335355.base (η e a)) = s * M'.w335355.base (η' e c) :=
    fun c => congrFun (hη e) c
  set C := u ^ 𝒮.rank * v ^ (𝒮.rank + 1)
  calc φ.w830426 (P₀ l f e) + ∑ i, φ.w830426 (P l f e i) * δ' (x i)
      = ∑ a, C * φ.w830426 (M.w335355.base (η e a)) ^ p *
          (w238639 M' l (φ.push (w287526 f a)) + ∑ i, δ' (x i) * w238639 M' l (φ.push (ϖ f i a))) := by
        simp only [(hP l f e).1, (hP l f e).2, w158790, map_sum, map_mul, map_pow, w322440 M hc,
          Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := Finset.univ (α := 𝒮.Coord))]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = C * w * ∑ c, (∑ a, φ.matrix c a * φ.w830426 (M.w335355.base (η e a))) ^ p * w238639 M' l (w778160 c) := by
        simp only [key, sum_pow_char, mul_pow, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [w908846, mul_pow, w158790, Finset.mul_sum, hw, w721131]
        exact Finset.sum_congr rfl fun _ _ => by ring

end w439130.w611278.w960669
