import Mathlib
import P.M33870
import P.M20871
import P.M71685
import P.M59208

namespace v648205
namespace w636409

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem w311673 {σ : Gal(L/K)} {Q : Ideal (𝓞 L)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) (x : 𝓞 L) :
    Ideal.Quotient.mk Q ((σ ^ j) • x) =
      Ideal.Quotient.mk Q x ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_smul, pow_succ, pow_mul, ← ih]
    exact hσ.mk_apply _

private theorem w030634 {σ : Gal(L/K)} {Q : Ideal (𝓞 L)}
    [Q.IsMaximal] (hσ : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) :
    σ ^ j ∈ Q.inertia Gal(L/K) ↔ Q.inertiaDeg (𝓞 K) ∣ j := by
  have w527694 : (Q.under (𝓞 K)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q
  let : Field (𝓞 K ⧸ Q.under (𝓞 K)) := Ideal.Quotient.field _
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let : Fintype (𝓞 K ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
  have : Q.LiesOver (Q.under (𝓞 K)) := ⟨rfl⟩
  rw [Ideal.inertiaDeg_eq_of_isMaximal (Q.under (𝓞 K)) Q,
    ← FiniteField.orderOf_frobeniusAlgHom (𝓞 K ⧸ Q.under (𝓞 K)) (𝓞 L ⧸ Q),
    orderOf_dvd_iff_pow_eq_one, Ideal.mem_inertia]
  constructor
  · intro h
    refine AlgHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply,
      ← Nat.card_eq_fintype_card]
    beta_reduce
    rw [← w311673 hσ]
    exact Ideal.Quotient.eq.2 (h x)
  · intro h x
    rw [← Ideal.Quotient.eq, w311673 hσ, Nat.card_eq_fintype_card]
    have := DFunLike.congr_fun h (Ideal.Quotient.mk Q x)
    rwa [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply] at this

open scoped Classical in
theorem w214772 (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (v : HeightOneSpectrum (𝓞 K)) {j : ℕ} (hj : 1 ≤ j) :
    ∑ ψ ∈ w203552 K L, (w043416 hr ψ).toFun v.asIdeal ^ j =
      if v.asIdeal.inertiaDegIn (𝓞 L) ∣ j then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℂ) else 0 := by
  set p := v.asIdeal
  have : p.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, w703124, hQp⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have w563765 : Q.under (𝓞 K) = p := (Ideal.LiesOver.over (P := Q) (p := p)).symm
  have w107972 : ∀ ψ : Gal(L/K) →* ℂˣ, (w043416 hr ψ).toFun p =
      if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then ((ψ σ : ℂˣ) : ℂ) else 0 := by
    intro ψ
    rw [← w563765]
    exact (hr K L ψ).choose_spec.1 Q σ hσ
  have hsum : ∑ ψ ∈ w203552 K L, (w043416 hr ψ).toFun p ^ j =
      ∑ ψ ∈ w203552 K L, (if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then
        ((ψ (σ ^ j) : ℂˣ) : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [w107972]
    split_ifs
    · simp [map_pow]
    · exact zero_pow (by omega)
  rw [hsum]
  have w118788 := w720869 hab (Q.inertia Gal(L/K)) (σ ^ j)
  trans (if σ ^ j ∈ Q.inertia Gal(L/K) then
    ((Nat.card Gal(L/K) / Nat.card (Q.inertia Gal(L/K)) : ℕ) : ℂ) else 0)
  · convert w118788
    ext ψ
    simp [w203552]
  have w795580 : p.inertiaDegIn (𝓞 L) = Q.inertiaDeg (𝓞 K) :=
    Ideal.inertiaDegIn_eq_inertiaDeg p Q Gal(L/K)
  by_cases hf : p.inertiaDegIn (𝓞 L) ∣ j
  · rw [ite_eq_left ((w030634 hσ j).2 (w795580 ▸ hf)), ite_eq_left hf]
    congr 1
    have key := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(L/K)) p Q
    rw [← w795580] at key
    have hI : 0 < Nat.card (Q.inertia Gal(L/K)) := Nat.card_pos
    rw [← key, mul_right_comm, Nat.mul_div_cancel _ hI]
  · rw [ite_eq_right (fun h => hf (w795580 ▸ (w030634 hσ j).1 h)), ite_eq_right hf]

end

end w636409
end v648205
