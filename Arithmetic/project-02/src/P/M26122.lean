import P.M20203
import P.M85140
import P.M32220

noncomputable section

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w719236 : w075061 := by
  intro hC L _ S
  have inj : ∀ i, Function.Injective fun P : w877358 L (S.K i) => (⟨i, P⟩ : S.w931005) := fun i _ _ h =>
    eq_of_heq (Sigma.mk.inj h).2
  have w144888 : ∀ i P, S.w426872 i P = if ⟨i, P⟩ ∈ S.v259673 then 1 else 0 := fun i P =>
    v211053.w436091 _ ((S.v259673.preimage _ (inj i).injOn).finite_toSet.subset fun Q h => by simpa using h) P
  have ge : ∀ β, S.gen β ≠ 0 ∧ β.2.v121985 (S.gen β) = (S.X β.1).K β.2 + S.w426872 β.1 β.2 := fun β => by
    have p1 := β.2.w768506 hC.w477299
    have p0 := β.2.w211839 hC.w477299
    obtain ⟨d0, d1⟩ := (S.X β.1).w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 β.2 p1
    rw [w753444.gen, w144888, d1]
    split_ifs
    · exact ⟨div_ne_zero p0 d0, by rw [β.2.w620740 hC.w633397 p0 d0, p1]; ring⟩
    · exact ⟨div_ne_zero one_ne_zero d0, by rw [β.2.w620740 hC.w633397 one_ne_zero d0, β.2.v976526 hC.w633397]; ring⟩
  refine ⟨fun i => ?_, w144888, ge, fun n E q hE => ?_⟩
  · rw [w753444.d, v211053.w763942, hC.w350606, v211053.v957260, Finsupp.sum_of_support_subset _
      (s := S.v259673.preimage _ (inj i).injOn) (fun P h => by simpa [w144888] using h) _ fun _ _ => rfl,
      Finset.sum_congr rfl fun P h => (w144888 i P).trans (if_pos (Finset.mem_preimage.mp h)), Finset.sum_const,
      Finset.card_preimage, nsmul_one, w753444.val]
    congr 3
    exact Finset.filter_congr fun β _ => ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => h ▸ ⟨β.2, rfl⟩⟩
  have reg : ∀ {q : ∀ i, S.K i}, (∀ i, q i ∈ (S.X i).R n (n • S.w426872 i + E i)) → ∀ β ∈ S.v259673,
      β.2.v494659 0 (q β.1 * S.gen β ^ n) := fun h β hβ => by
    have := β.2.w058150 hC.w633397 ((hC.w335429 _ _ _ _).mp (h β.1) β.2) (.inr (le_refl (β.2.v121985 (S.gen β ^ n))))
    rw [β.2.w674486 hC.w633397 (ge β).1, (ge β).2] at this
    simpa [hE β hβ, mul_add] using this
  let U : Submodule L (∀ i, S.K i) :=
    { carrier := {q | (∀ i, q i ∈ (S.X i).R n (n • S.w426872 i + E i)) ∧ ∀ β ∈ S.v259673,
        β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.w224517 β).2.val (q (S.w224517 β).1 * S.gen (S.w224517 β) ^ n)}
      add_mem' := fun h h' => ⟨fun i => add_mem (h.1 i) (h'.1 i), fun β hβ => by
        have va := fun γ hγ => w877358.v854966 _ hC.w633397 hC.w252861 hC.w041664 hC.w701526 (reg h.1 γ hγ) (reg h'.1 γ hγ)
        rw [Pi.add_apply, Pi.add_apply, add_mul, add_mul, va β hβ, va _ (S.w093545.mpr hβ), h.2 β hβ,
          h'.2 β hβ, mul_add]⟩
      zero_mem' := ⟨fun i => zero_mem _, fun β _ => by
        have z := fun γ : S.w931005 => (γ.2.v089108 hC (.inl rfl)).mpr (.inl rfl)
        simp [z]⟩
      smul_mem' := fun c _ h => ⟨fun i => Submodule.smul_mem _ c (h.1 i), fun β hβ => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, smul_mul_assoc, w877358.v210575 _ hC c (reg h.1 β hβ),
          w877358.v210575 _ hC c (reg h.1 _ (S.w093545.mpr hβ)), h.2 β hβ, mul_left_comm]⟩ }
  exact SetLike.ext_iff.mp (Submodule.span_eq U) q

end w439130.w902588.v349236
