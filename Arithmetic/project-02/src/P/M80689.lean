import P.M27596
noncomputable section
namespace w439130.w618655.w364211
open w902588
set_option linter.unusedSectionVars false

theorem w422103 {K : Type} [Field K] [Algebra ℂ K] {f : K} {m : ℕ} (Qs : Fin m → w877358 ℂ K)
    (hinj : ∀ i j, Qs i = Qs j → i = j) (hz : ∀ P, P.v494659 1 f ↔ ∃ i, Qs i = P) (ψ : w877358 ℂ K → ℂ) :
    ∑ᶠ (y) (_ : y.v494659 1 f), ψ y = ∑ i, ψ (Qs i) := by
  have hS : {y : w877358 ℂ K | y.v494659 1 f} = Set.range Qs := Set.ext hz
  have hi : Function.Injective Qs := by
    intro i j h
    exact hinj i j h
  calc ∑ᶠ (y) (_ : y.v494659 1 f), ψ y = ∑ᶠ y ∈ {y : w877358 ℂ K | y.v494659 1 f}, ψ y := rfl
    _ = ∑ᶠ y ∈ Set.range Qs, ψ y := by rw [hS]
    _ = ∑ᶠ i, ψ (Qs i) := finsum_mem_range hi
    _ = ∑ i, ψ (Qs i) := finsum_eq_sum_of_fintype _

theorem w038476 (pl : w300994) {K : Type} [Field K] [Algebra ℂ K] [w030724 ℂ K] {f : K} {e : ℕ}
    (hf : f ≠ 0) (he : w668302 ℂ f ≤ e) (ψ : w877358 ℂ K → ℂ) (a : ℂ) :
    a = ∑ᶠ (y) (_ : y.v494659 1 f), ψ y ↔ ∃ m ≤ e, ∃ Qs : Fin m → w877358 ℂ K,
      (∀ i j, Qs i = Qs j → i = j) ∧ (∀ P, P.v494659 1 f ↔ ∃ i, Qs i = P) ∧ a = ∑ i, ψ (Qs i) := by
  constructor
  · rintro rfl
    obtain ⟨hfin, hcard, -⟩ := (pl ℂ K).zeros f hf
    have hz : ∀ P, P.v494659 1 f ↔ ∃ i, (hfin.toFinset.equivFin.symm i : w877358 ℂ K) = P := by
      intro P
      constructor
      · intro hP
        exact ⟨hfin.toFinset.equivFin ⟨P, hfin.mem_toFinset.2 hP⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm i).2
    have hinj : ∀ i j, (hfin.toFinset.equivFin.symm i : w877358 ℂ K) = hfin.toFinset.equivFin.symm j →
        i = j := fun i j h => hfin.toFinset.equivFin.symm.injective (Subtype.ext h)
    have hm : hfin.toFinset.card ≤ e := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard.trans he
    exact ⟨_, hm, _, hinj, hz, w422103 _ hinj hz ψ⟩
  · rintro ⟨m, -, Qs, hinj, hz, rfl⟩
    exact (w422103 Qs hinj hz ψ).symm

variable {Γ : w289150} {C : ∀ π, Γ.X π → w523303} {φ : ∀ π x, (C π x).K}

theorem w876448 (L : w325526) (dl : w081967) (pl : w300994) (fd : w050295) (kl : w123192)
    (pb : w141098) {e : Γ.P → ℕ} (hc : w628217 Γ C) (w654577 : w733139 e) (hφ : w490344 Γ C φ) :
    v282432 Γ fun π x => w668302 ℂ (φ π x) ≤ e π := by
  refine v282432.congr ?_ fun π x => (pl ℂ (C π x).K).list (φ π x) (e π)
  refine pb.ex (W := fun π => Fin (e π)) hc (w133511.fin w654577) fun Γ' ρ Qs hQs => ?_
  refine w023249 dl pb (hc.pull ρ) fun Γ'' ρ' P hP => ?_
  refine dl.w568832 (w133511.fin (w654577.comp (ρ'.trans ρ).w050328)).v735358 fun w845002 w099963 A => ?_
  refine dl.and (dl.w342952 (w133511.fin (w654577.comp ((w099963.trans ρ').trans ρ).w050328)) fun w052140 w353073 i =>
    dl.imp (dl.pure _) (w157902 fd dl kl pb ((hc.pull ρ).pull ((w353073.trans w099963).trans ρ'))
      (hQs.v601682 ((w353073.trans w099963).trans ρ') i) (hP.pull (w353073.trans w099963)))) ?_
  exact w664995 L dl fd kl pb ((hc.pull ρ).pull (w099963.trans ρ'))
    (w733139.w410809 (w733139.w163916 (w733139.v558824 (w654577.comp ((w099963.trans ρ').trans ρ).w050328)
      fun π => (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))))
    (hP.pull w099963) ((hφ.pull ρ).pull (w099963.trans ρ'))

theorem w846092 (L : w325526) (dl : w081967) (w344057 : w285275) (pl : w300994) (fd : w050295)
    (kl : w123192) (pb : w141098) {ψ : ∀ π x, w877358 ℂ (C π x).K → ℂ} (hc : w628217 Γ C) (hφ : w490344 Γ C φ)
    (h0 : ∀ π x, φ π x ≠ 0)
    (hψ : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) Q, w507035 Γ' (ρ.v539520 C) Q →
      w537421 Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) :
    w537421 Γ fun π x => ∑ᶠ (y : w877358 ℂ (C π x).K) (_ : y.v494659 1 (φ π x)), ψ π x y := by
  obtain ⟨e, w654577, he⟩ := hφ.1
  refine w344057.graph fun Γ' ρ a ha => ?_
  refine v282432.congr ?_ fun π x => w038476 pl (h0 _ _) (he _ _) _ (a π x)
  refine dl.w605090 (w654577.comp ρ.w050328) fun w360639 w468430 m tm => ?_
  have w009678 := hc.pull (w468430.trans ρ)
  refine pb.ex (W := fun π => Fin (m π)) w009678 (w133511.fin tm) fun w845002 w099963 Qs hQs => ?_
  have hc3 := w009678.pull w099963
  refine dl.and ?_ (dl.and ?_ ?_)
  · refine dl.w342952 (w133511.fin (tm.comp w099963.w050328)) fun w052140 w353073 i => ?_
    refine dl.w342952 (w133511.fin (tm.comp (w353073.trans w099963).w050328)) fun w237882 w009500 j => ?_
    exact dl.imp (w157902 fd dl kl pb (hc3.pull (w009500.trans w353073)) (hQs.v601682 (w009500.trans w353073) fun π => i (w009500.par π))
      (hQs.v601682 (w009500.trans w353073) j)) (dl.pure _)
  · refine w023249 dl pb hc3 fun w052140 w353073 P hP => ?_
    exact dl.iff (pb.zero (hc3.pull w353073) hP ((hφ.pull (w468430.trans ρ)).pull (w353073.trans w099963)))
      (dl.w568832 (w133511.fin (tm.comp (w353073.trans w099963).w050328)) fun w237882 w009500 i =>
        w157902 fd dl kl pb (hc3.pull (w009500.trans w353073)) (hQs.v601682 (w009500.trans w353073) i) (hP.pull w009500))
  · exact w344057.eq (ha.pull (w099963.trans w468430))
      (w344057.sum (w733139.v558824 (tm.comp w099963.w050328) fun π => (Finset.card_univ.trans (Fintype.card_fin _)).le)
        fun w052140 w353073 i _ => hψ w052140 (((w353073.trans w099963).trans w468430).trans ρ) _ (hQs.v601682 w353073 i))

end w439130.w618655.w364211
