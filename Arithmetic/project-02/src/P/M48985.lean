import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w567495

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem w281257 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a : E) :
    (O.comap φ).valuation a = 1 ↔ O.valuation (φ a) = 1 := by
  have h1 := w637928 φ O a 1
  have h2 := w637928 φ O 1 a
  simp only [map_one] at h1 h2
  constructor
  · intro h
    exact le_antisymm (h1.1 h.le) (h2.1 h.ge)
  · intro h
    exact le_antisymm (h1.2 h.le) (h2.2 h.ge)

end w567495

theorem w567495 : w276716 := by
  intro w164342 trdeg centre w110700 finiteSupport restriction refine w410111 w508267
  rintro L K _ _ _ _ X E hX ⟨Y₀⟩
  classical
  obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
  obtain ⟨p, hp⟩ := trdeg L E ⟨Y₀⟩
  obtain ⟨T, w712439, hT⟩ := w508267 L K X E Y₀ n p hn hp hX
  have hS : {O : ValuationSubring K | w561641 X O ∧ ∃ a ∈ T, O.valuation a ≠ 1}.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion T.finite_toSet fun a ha =>
      finiteSupport L K X a fun h0 => w712439 (h0 ▸ ha)) ?_
    rintro O ⟨hO, a, ha, w573381⟩
    exact Set.mem_biUnion (x := a) ha ⟨hO, w573381⟩
  let w733844 : ValuationSubring K → Fin (p - 1) → E := fun O =>
    if h : w556954 L p (O.comap (algebraMap E K)) then Classical.choose h.2.2 else 0
  have hzf : ∀ O, w556954 L p (O.comap (algebraMap E K)) →
      w026923 L (O.comap (algebraMap E K)) (w733844 O) := by
    intro O h
    have hs := (Classical.choose_spec h.2.2).2
    have he : w733844 O = Classical.choose h.2.2 := by simp only [w733844, h, dite_true]
    rw [he]
    exact hs
  let w642718 : Finset E := hS.toFinset.biUnion fun O => Finset.univ.image (w733844 O)
  obtain ⟨Y₁, w606600, w019538⟩ := refine L E Y₀ w642718
  obtain ⟨Y, hY, w887274⟩ := w164342 L E Y₁
  refine ⟨Y, hY, fun O hO => ?_⟩
  by_cases htop : O.comap (algebraMap E K) = ⊤
  · exact Or.inl htop
  right
  have w157548 := w110700 L K X n O hn hX hO
  have hL : ∀ a : L, algebraMap L E a ∈ O.comap (algebraMap E K) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact w157548.1 a
  obtain ⟨b, q, -, hq⟩ := centre L E Y (O.comap (algebraMap E K)) hL
  have w003287 : ∀ a ∈ Y.w667821 b, a ∈ O.comap (algebraMap E K) := fun a ha =>
    hq (w784135 q ha)
  obtain ⟨b₁, hb₁⟩ := w887274 b
  by_cases hgen : ∀ a ∈ T, O.valuation a = 1
  ·
    obtain ⟨hx, σ, w559697⟩ := hT O hO hgen
    obtain ⟨b₀, hb₀⟩ := w606600 b₁
    have hunit : ∀ i, (O.comap (algebraMap E K)).valuation (Y₀.x i) = 1 := fun i =>
      (w567495.w281257 (algebraMap E K) O (Y₀.x i)).2 (hx i)
    refine w410111 L E Y p b _ (fun i => Y₀.x (σ i)) hp hY htop w003287 ?_ ?_
    · intro P hP
      rw [w567495.w281257, ← MvPolynomial.aeval_algebraMap_apply]
      exact w559697 P hP
    · intro i
      refine ⟨Y₀.x (σ i) / Y₀.x b₀, hb₁ (hb₀ (w752264 Y₀ b₀ _)), Y₀.x 0 / Y₀.x b₀,
        hb₁ (hb₀ (w752264 Y₀ b₀ _)), ?_, ?_⟩
      · rw [map_div₀, hunit 0, hunit b₀, div_one]
      · have := Y₀.x_ne b₀
        rw [Y₀.x_zero]
        field_simp
  ·
    simp only [not_forall] at hgen
    obtain ⟨a, ha, hva⟩ := hgen
    have w538962 : O ∈ {O : ValuationSubring K | w561641 X O ∧ ∃ a ∈ T, O.valuation a ≠ 1} :=
      ⟨hO, a, ha, hva⟩
    have w559697 := hzf O (restriction L K E n p O hn hp w157548 htop)
    refine w410111 L E Y p b _ (w733844 O) hp hY htop w003287 w559697 fun i => ?_
    have hmem : w733844 O i ∈ w642718 := Finset.mem_biUnion.2
      ⟨O, hS.mem_toFinset.2 w538962, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hunit : (O.comap (algebraMap E K)).valuation (w733844 O i) = 1 := by
      have := w559697 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
      rwa [MvPolynomial.aeval_X] at this
    rcases w019538 b₁ _ hmem with h | h
    · exact ⟨w733844 O i, hb₁ h, 1, one_mem _, map_one _, (div_one _).symm⟩
    · refine ⟨1, one_mem _, (w733844 O i)⁻¹, hb₁ h, ?_, ?_⟩
      · rw [map_inv₀, hunit, inv_one]
      · rw [one_div, inv_inv]

end w439130.w633140
