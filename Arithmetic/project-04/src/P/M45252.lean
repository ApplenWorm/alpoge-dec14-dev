import P.M66415

noncomputable section

open Set Filter Topology

namespace w439130.w705092.Core

section w209100

variable {X Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {n : ℕ}
  {U : w166840 X n} {π' : Y → X} {π : Y' → X} {s : Y' → Y}

private lemma w071436 (hs : Continuous s) (w699383 : ∀ w, π' (s w) = π w) {f : Y → ℂ}
    (hf : (U.pull π').w750543 f) : (U.pull π).w750543 (f ∘ s) := by
  intro O σ hσ
  have w291618 : (U.pull π').w166675 O (s ∘ σ) := by
    refine ⟨hσ.1, hs.comp_continuousOn hσ.2.1, fun ξ hξ => ?_⟩
    obtain ⟨h₁, h₂⟩ := hσ.2.2 ξ hξ
    refine ⟨?_, ?_⟩
    · show π' (s (σ ξ)) ∈ U.Ω
      rw [w699383]
      exact h₁
    · show U.p (π' (s (σ ξ))) = ξ
      rw [w699383]
      exact h₂
  exact hf O (s ∘ σ) w291618

private lemma w913821 (hs : Continuous s) (w699383 : ∀ w, π' (s w) = π w) {c : ℕ} {f : Y → ℂ}
    (hf : f ∈ (U.pull π').v832321 ((c : ℝ) • (U.pull π').α)) :
    f ∘ s ∈ (U.pull π).v832321 ((c : ℝ) • (U.pull π).α) := by
  obtain ⟨w938110, w579418, C, hC⟩ := hf
  refine ⟨w071436 hs w699383 w938110, fun w hw => w579418 _ ?_, C, fun w hw => ?_⟩
  · show π' (s w) ∉ U.Ω
    rw [w699383]
    exact hw
  · have hα : (U.pull π).α w = (U.pull π').α (s w) := by
      show Real.log (1 + w772194.w142498 (U.p (π w))) = Real.log (1 + w772194.w142498 (U.p (π' (s w))))
      rw [w699383]
    have hb := hC (s w) (show π' (s w) ∈ U.Ω by rw [w699383]; exact hw)
    show ‖f (s w)‖ ^ 2 ≤ C * Real.exp ((c : ℝ) * (U.pull π).α w)
    rw [hα]
    exact hb

private lemma w100710 (hs : Continuous s) (w699383 : ∀ w, π' (s w) = π w) {f : Y → ℂ}
    {y : Y'} {μ : ℕ} (hf : (U.pull π').w593040 f (s y) μ) : (U.pull π).w593040 (f ∘ s) y μ := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  have ht : Tendsto s (𝓝[(U.pull π).Ω] y) (𝓝[(U.pull π').Ω] (s y)) :=
    hs.continuousWithinAt.tendsto_nhdsWithin fun w hw => show π' (s w) ∈ U.Ω by rw [w699383]; exact hw
  have hp : ∀ w, (U.pull π).p w = (U.pull π').p (s w) := fun w => by
    show U.p (π w) = U.p (π' (s w))
    rw [w699383]
  filter_upwards [ht.eventually hC] with w hw
  rw [Function.comp_apply, hp, hp]
  exact hw

end w209100

private lemma w577739 {n : ℕ} {S : Set (Fin n → ℂ)} {Q : MvPolynomial (Fin n) ℂ} :
    Q ∈ MvPolynomial.vanishingIdeal ℂ S ↔ ∀ ξ ∈ S, MvPolynomial.eval ξ Q = 0 :=
  Iff.rfl

theorem w297056 : w422988 := by
  intro hl w573381 w794032 hnorm hunc n c μ X _ A U z hU hno hsep hz
  by_contra hfin
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Set (Fin n → ℂ), ∀ j,
      S j = (U.pull (A.proj j)).p '' (U.pull (A.proj j)).v929462 c (Quotient.mk'' z) μ := ⟨_, fun _ => rfl⟩
  have hx : ∀ j, (Quotient.mk'' z : A.v752461 j) ∈ (U.pull (A.proj j)).Ω := fun _ => hz
  have w660042 : ∀ j, (U.pull (A.proj j)).w169128 := fun j =>
    (hl.cover n X (A.v752461 j) U (A.proj j) _ hU ((w573381 X A j).2.1 n U)).1
  have w245098 : ∀ j f, f ∈ (U.pull (A.proj j)).v832321 ((c : ℝ) • (U.pull (A.proj j)).α) →
      (U.pull (A.proj j)).w418478 f := by
    intro j f hf
    have w559697 := (hl.w998366 n _ _ (w660042 j)).2.2.2.2.2.2.1
    have w123776 : (U.pull (A.proj j)).w021741 ((c : ℝ) • (U.pull (A.proj j)).α) :=
      Submodule.smul_mem _ _ (Submodule.subset_span w559697)
    exact ((hl.w329465 n _ _ (w660042 j)).2 _ w123776).2.2.1 f (Or.inr hf)
  have w715262 : ∀ j, ∀ ξ ∈ S j, MvPolynomial.eval ξ U.Δ ≠ 0 := by
    intro j ξ hξ
    rw [hS] at hξ
    obtain ⟨w, hw, rfl⟩ := hξ
    exact (w660042 j).2.1 w hw.1
  have hmono : ∀ i j, i ≤ j → S j ⊆ S i := by
    intro i j hij
    rw [hS i, hS j]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hcomm, hcov, -⟩ := (w573381 X A j).2.2.2.2.2 i hij
    have w699383 : ∀ w, A.proj i (A.v791119 hij w) = A.proj j w := fun w => congrFun hcomm w
    refine ⟨A.v791119 hij w, ⟨?_, fun f hf w307406 => hw.2 (f ∘ A.v791119 hij)
      (w913821 hcov.continuous w699383 hf)
      (w100710 (y := Quotient.mk'' z) hcov.continuous w699383 w307406)⟩, ?_⟩
    · show A.proj i (A.v791119 hij w) ∈ U.Ω
      rw [w699383]
      exact hw.1
    · show U.p (A.proj i (A.v791119 hij w)) = U.p (A.proj j w)
      rw [w699383]
  have hclosed : ∀ j ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
      (∀ Q ∈ MvPolynomial.vanishingIdeal ℂ (S j), MvPolynomial.eval ξ Q = 0) → ξ ∈ S j := by
    intro j ξ hΔ hQ
    obtain ⟨-, r, g, hg, hbase⟩ :=
      w794032 n c μ (A.v752461 j) (U.pull (A.proj j)) (w660042 j) (hsep j) _ (hx j)
    obtain ⟨I, hI, -⟩ := hnorm n r (A.v752461 j) (U.pull (A.proj j)) g (w660042 j) fun i => w245098 j _ (hg i).1
    have w291150 : S j = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0} := by
      rw [hS j, hbase]
      exact hI
    rw [w291150]
    refine ⟨hΔ, fun Q w687786 => hQ Q (w577739.2 fun w005195 w474137 => ?_)⟩
    rw [w291150] at w474137
    exact w474137.2 Q w687786
  obtain ⟨j₀, w095346⟩ := (monotone_stabilizes_iff_noetherian (R := MvPolynomial (Fin n) ℂ)).mpr inferInstance
    ⟨fun j => MvPolynomial.vanishingIdeal ℂ (S j), fun i j hij => MvPolynomial.vanishingIdeal_anti_mono (hmono i j hij)⟩
  have hstab : ∀ j, j₀ ≤ j →
      MvPolynomial.vanishingIdeal ℂ (S j₀) = MvPolynomial.vanishingIdeal ℂ (S j) := w095346
  have hinf : (S j₀).Infinite := by
    intro w136883
    refine hfin ⟨j₀, (w136883.biUnion fun ξ _ => (w660042 j₀).2.2.2 ξ).subset fun w hw => ?_⟩
    refine mem_biUnion (x := (U.pull (A.proj j₀)).p w) ?_ ⟨hw.1, rfl⟩
    rw [hS]
    exact ⟨w, hw, rfl⟩
  have w896121 : {ξ : Fin n → ℂ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧
      ∀ Q ∈ MvPolynomial.vanishingIdeal ℂ (S j₀), MvPolynomial.eval ξ Q = 0}.Infinite :=
    hinf.mono fun ξ hξ => ⟨w715262 j₀ ξ hξ, fun Q hQ => w577739.1 hQ ξ hξ⟩
  obtain ⟨j, w137697, w610183⟩ := ((hunc n ((μ + n - 1).choose n) X A U
    (MvPolynomial.vanishingIdeal ℂ (S j₀)) hU hno w896121).and (eventually_ge_atTop j₀)).exists
  obtain ⟨w725415, r, g, hg, hbase⟩ :=
    w794032 n c μ (A.v752461 j) (U.pull (A.proj j)) (w660042 j) (hsep j) _ (hx j)
  obtain ⟨ξ, hΔ, hQ, hnone⟩ := w137697 r g (fun i => w245098 j _ (hg i).1) fun ξ => by
    have w181343 : {w ∈ (U.pull (A.proj j)).v288850 ξ | ∀ i, g i w = 0} =
        (U.pull (A.proj j)).v929462 c (Quotient.mk'' z) μ ∩ (U.pull (A.proj j)).v288850 ξ := by
      rw [hbase]
      ext w
      exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨h₁, h₃⟩, h₁, h₂⟩, fun ⟨⟨h₁, h₃⟩, _, h₂⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩
    rw [w181343]
    exact w725415 ξ
  have hξ : ξ ∈ S j := hclosed j ξ hΔ (by rw [← hstab j w610183]; exact hQ)
  rw [hS, hbase] at hξ
  obtain ⟨w, hw, rfl⟩ := hξ
  obtain ⟨i, hi⟩ := hnone w ⟨hw.1, rfl⟩
  exact hi (hw.2 i)

end w439130.w705092.Core
