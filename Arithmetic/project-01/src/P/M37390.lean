module
public import P.M95747

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {ι : Type} {d : ℕ}

public theorem w629398 : w017007 := by
  intro hN hF ι _ P h d 𝒢 hP hpres g p hg
  obtain ⟨N, w595136, w374197⟩ := hN ι P h d 𝒢 hP hpres g hg
  choose E w132949 w169809 using hpres.2.2.2.2.1
  filter_upwards [hF ι d 𝒢.coord E N w132949 w595136 p] with a ha
  intro x hx hgx
  exact ha x ⟨fun i => w169809 i x hx.1, w374197 x hx.1 hgx⟩ hx.2

private lemma w266848 {Z : Type} [TopologicalSpace Z]
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) {s : Z → Fin d → ℂ} {y : Z → ℂ}
    (hs : Continuous s) (hy : Continuous y) : Continuous fun z => w588340 F (s z) (y z) := by
  have : (fun z => w588340 F (s z) (y z)) = fun z =>
      ∑ k ∈ Finset.range (F.natDegree + 1), eval (s z) (F.coeff k) * y z ^ k := by
    funext z
    rw [w588340, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [this]
  exact continuous_finsetSum _ fun k _ =>
    ((MvPolynomial.continuous_eval _).comp hs).mul (hy.pow k)

private lemma w938236 (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) :
    IsClosed (w633099 coord E N) := by
  have hs : Continuous fun x : ι → ℂ => fun j => eval x (coord j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have : w633099 coord E N =
      (⋂ i, {x | w588340 (E i) (fun j => eval x (coord j)) (x i) = 0}) ∩
        {x | eval (fun j => eval x (coord j)) N = 0} := by
    ext x
    simp [w633099]
  rw [this]
  exact (isClosed_iInter fun i =>
    isClosed_eq (w266848 (E i) hs (continuous_apply i)) continuous_const).inter
    (isClosed_eq ((MvPolynomial.continuous_eval N).comp hs) continuous_const)

public theorem w035580 :
    w949331 := by
  intro hA hB ι _ d coord E N hE hN p
  exact hA ι d _ p (w938236 coord E N)
    fun i₀ b => hB ι d coord E N hE hN p i₀ b

end w439130.w611278
