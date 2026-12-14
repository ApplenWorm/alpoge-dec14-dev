module
public import P.M32611
import P.M58529
import P.M50897
import P.M63911
import P.M79849

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory Filter w977985

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}

private theorem w827847 (hτ : w137641 τ) (hρ : w099430 L i τ M F ρ) :
    w192698 i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.1 (w459582 g M τ hτ c).differentiableOn
  w720348 Q hQ :=
    w329383 w459582 w578327 g M τ hτ L i Q hQ

private theorem w665418 (hτ : w137641 τ) (P : MvPolynomial (w935068 g M) L) :
    AnalyticOnNhd ℂ (w477323 i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : w477323 i τ (C a : MvPolynomial (w935068 g M) L) = fun _ => i a :=
      funext fun z => w273468 a z
    rw [h]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have h : w477323 i τ (p + q) = fun z => w477323 i τ p z + w477323 i τ q z :=
      funext fun z => w498385 p q z
    rw [h]
    exact fun z hz => (hp z hz).add (hq z hz)
  | mul_X p c hp =>
    have h : w477323 i τ (p * X c) = fun z => w477323 i τ p z * w304546 M τ z c := by
      funext z
      rw [w902085]
      simp [w477323, w029429]
    rw [h]
    exact fun z hz => (hp z hz).mul (w459582 g M τ hτ c z hz)

private theorem w886281 {hM : 0 < M} (hS : w192698 i τ ρ)
    (k : w508860 hM ρ) (p : Polynomial L) (hp : Polynomial.aeval k p = 0) :
    ∀ᶠ z in w725946 g, Polynomial.eval (w912755 i τ k z) (p.map i) = 0 := by
  set n := p.natDegree + 1
  have w220495 : ∀ᶠ z in w725946 g, ∀ j ∈ Finset.range n,
      w912755 i τ (p.coeff j • k ^ j) z = i (p.coeff j) * w912755 i τ k z ^ j := by
    refine (eventually_all_finset _).2 fun j _ => ?_
    filter_upwards [w518967 hS (algebraMap L (w508860 hM ρ) (p.coeff j)) (k ^ j),
      w784208 hS (p.coeff j), w058991 hS k j] with z h1 h2 h3
    rw [Algebra.smul_def, h1, h2, h3]
  filter_upwards [w220495, w462716 hS (Finset.range n) (fun j => p.coeff j • k ^ j),
    w784208 hS (0 : L)] with z hz hsum w579418
  have hk : ∑ j ∈ Finset.range n, p.coeff j • k ^ j = algebraMap L (w508860 hM ρ) 0 := by
    rw [map_zero, ← hp, Polynomial.aeval_eq_sum_range]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
  rw [hk, w579418, Finset.sum_congr rfl hz] at hsum
  rw [map_zero] at hsum
  simpa [Polynomial.coeff_map] using hsum.symm

theorem w559743 : w576574 := by
  intro g M hM hC τ hτ L _ _ i y hy w799057 hζ F _ _ ρ hρ k hk
  have hS : w192698 i τ ρ := w827847 hτ hρ
  have w441061 : RingHom.ker ρ = w669031 L i τ M (Equiv.refl _) (fun _ => 1) := by
    rw [show RingHom.ker ρ = w798904 L i τ M from hρ]
    simp [w798904, w669031]
  refine hC τ hτ L i y hy hζ w799057 F ρ hρ i τ (Equiv.refl _) (fun _ => 1) hτ (fun _ => norm_one)
    w441061 k ?_
  obtain ⟨p, hp0, hpk⟩ := hk
  obtain ⟨P, Q, hQ, w142534⟩ := w137020 k
  have w432456 := w886281 hS k p hpk
  have w157548 := w300931 hS hQ w142534
  have hpi : p.map i ≠ 0 := (Polynomial.map_ne_zero_iff i.injective).2 hp0
  have w372540 := w665418 (i := i) hτ P
  have w020564 := w665418 (i := i) hτ Q
  set S := (p.map i).roots.toFinset
  have hex : ∃ c ∈ S, ∀ z, w477323 i τ P z = c * w477323 i τ Q z := by
    by_contra w713276
    push Not at w713276
    have w532567 : ∀ c ∈ S,
        volume {z | w477323 i τ P z - c * w477323 i τ Q z = 0} = 0 := fun c hc =>
      w578327 g _ (fun z hz => (w372540 z hz).sub (analyticAt_const.mul (w020564 z hz)))
        (let ⟨z, hz⟩ := w713276 c hc; ⟨z, sub_ne_zero.2 hz⟩)
    set U := ⋃ c ∈ S, {z | w477323 i τ P z - c * w477323 i τ Q z = 0}
    have w264725 : ∀ᵐ z, z ∈ U := by
      filter_upwards [w290909 (w432456.and w157548)] with z hz
      obtain ⟨w922698, hz2, hz3⟩ := hz
      refine Set.mem_biUnion (x := w912755 i τ k z) ?_ ?_
      · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hpi).2 w922698)
      · change w477323 i τ P z - w130615 i τ ρ (k : F) z * w477323 i τ Q z = 0
        rw [hz3, div_mul_cancel₀ _ hz2, sub_self]
    have hU : volume U = 0 := (measure_biUnion_null_iff S.countable_toSet).2 w532567
    rw [ae_iff] at w264725
    have h0 : volume (Set.univ : Set (Fin g → ℂ)) = 0 :=
      measure_mono_null (fun z _ => em (z ∈ U)) (measure_union_null hU w264725)
    exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty h0
  obtain ⟨c, -, hc⟩ := hex
  refine ⟨c, ?_⟩
  filter_upwards [w290909 w157548] with z hz
  obtain ⟨w922698, hz2⟩ := hz
  change w130615 i τ ρ (k : F) z = c
  rw [hz2, hc z, mul_div_cancel_right₀ _ w922698]

end w439130.w611278
