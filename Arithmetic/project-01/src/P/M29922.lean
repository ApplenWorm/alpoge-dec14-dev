module
public import P.M18511
import P.M12768
import P.M59562
import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

noncomputable section

namespace w439130.w611278

open MeasureTheory MvPolynomial Filter Topology w254082

theorem w090941 : w860365 := by
  intro hshift w111471 g M hM L _ F _ _ ρ s τ σ ε m w926297 w003287
  obtain ⟨hτ, hε, w441061, w775088, himage, hsep⟩ := w926297
  have w966046 := w435531 hM w441061 hε m
  set w461042 : F := ((m.coeff : w508860 hM ρ) : F) with w369937
  set w943003 : Fin g → F := fun j => ((m.coord j : w508860 hM ρ) : F) with hxF
  set U := w152585 s τ σ ε ρ w461042 ∩ ⋂ j, w152585 s τ σ ε ρ (w943003 j) with hU
  set w946805 : (Fin g → ℂ) → Fin g → ℂ := fun u j => w385235 s τ σ ε ρ (w943003 j) u with w636690
  set H := w385235 s τ σ ε ρ w461042 with hH
  have hrep : ∀ r : m.ring, ∃ PQ : MvPolynomial (w935068 g M) L ×
      MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ ((r : w508860 hM ρ) : F) = ρ PQ.1 / ρ PQ.2 := by
    intro r
    obtain ⟨d, A, B, -, -, hB, hr, -⟩ := w003287.2 (r : w508860 hM ρ) r.2
    exact ⟨(A, B), hB, hr⟩
  have w490418 : ∀ r : m.ring,
      ∀ᵐ u, u ∈ w152585 s τ σ ε ρ ((r : w508860 hM ρ) : F) := by
    intro r
    obtain ⟨⟨A, B⟩, hB, hr⟩ := hrep r
    filter_upwards [w748866 hτ w441061 hB] with u hu
    exact ⟨(A, B), hB, hr, hu⟩
  have w660390 : DifferentiableOn ℂ w946805 U := differentiableOn_pi.2 fun j u hu =>
    (w663256 hτ w441061 (Set.mem_iInter.1 hu.2 j)).differentiableWithinAt
  refine ⟨U, w946805, H, ?_, ?_, w660390, ?_, ?_, ?_, ?_⟩
  · exact (w080010 hτ _).inter (isOpen_iInter_of_finite fun j => w080010 hτ _)
  · have w833048 : ∀ᵐ u, u ∈ U := by
      filter_upwards [w490418 m.coeff, ae_all_iff.2 fun j => w490418 (m.coord j)] with u h1 h2
      exact ⟨h1, Set.mem_iInter.2 h2⟩
    exact measure_mono_null (fun u hu => hu.2) (ae_iff.1 w833048)
  · exact fun u hu => (w663256 hτ w441061 hu.1).differentiableWithinAt
  · obtain ⟨w553413, hQf, hf⟩ := w075749 hτ w441061 (hrep m.coeff)
    choose w430436 hQx hx using fun j => w075749 hτ w441061 (hrep (m.coord j))
    filter_upwards [hQf, ae_all_iff.2 hQx] with u hu1 hu2 _
    rw [w248793, (hf u hu1).eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [(hx j u (hu2 j)).fderiv_eq]
  · intro z
    choose w676579 w734126 w020529 using fun φ : {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} =>
      w055076 hM hτ hshift w111471 w441061 w775088 himage w003287 w966046 φ.1 φ.2.1
    let ψ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} →
        {u // u ∈ U ∩ w997552 τ M ∧ w946805 u = z} := fun φ =>
      ⟨w676579 φ, ⟨⟨(w020529 φ m.coeff).1, Set.mem_iInter.2 fun j => (w020529 φ (m.coord j)).1⟩, w734126 φ⟩,
        funext fun j => (w020529 φ (m.coord j)).2.symm.trans (φ.2.2 j)⟩
    have hinj : Function.Injective ψ := by
      intro φ₁ φ₂ h
      have hu : w676579 φ₁ = w676579 φ₂ := congrArg Subtype.val h
      apply Subtype.ext
      apply RingHom.ext
      intro r
      rw [(w020529 φ₁ r).2, (w020529 φ₂ r).2, hu]
    refine le_trans (le_of_eq (tsum_congr fun φ => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun u => (‖H u.1‖₊ : ENNReal) ^ 2)
    rw [(w020529 φ m.coeff).2]
  · obtain ⟨T, hT⟩ := m.w045900
    have hgen : ∀ k : (T : Set (w508860 hM ρ)),
        ∃ Q : MvPolynomial (w935068 g M) L,
          (∀ᵐ u, w029429 s τ σ ε Q u ≠ 0) ∧ ∀ u, w029429 s τ σ ε Q u ≠ 0 →
            u ∈ w152585 s τ σ ε ρ ((k : w508860 hM ρ) : F) := by
      intro k
      have hk : (k : w508860 hM ρ) ∈ m.ring := hT ▸ Algebra.subset_adjoin k.2
      obtain ⟨d, A, B, -, -, hB, hr, -⟩ := w003287.2 k hk
      exact ⟨B, w748866 hτ w441061 hB, fun u hu => ⟨(A, B), hB, hr, hu⟩⟩
    choose Q hQ w669174 using hgen
    choose R hR w599816 using fun c : w935068 g M =>
      w075749 (σ := σ) (ε := ε)
        (k := ρ (X c) / ρ (X (w450659 hM)))
        hτ w441061 ⟨(X c, X (w450659 hM)), w966046, rfl⟩
    obtain ⟨Z, w512847, w581691⟩ := hsep
    have w863869 : ∀ᵐ u, (∀ k, w029429 s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, w029429 s τ σ ε (R c) u ≠ 0 := by
      filter_upwards [ae_all_iff.2 hQ, ae_all_iff.2 hR] with u h1 h2
      exact ⟨h1, h2⟩
    set N : Set (Fin g → ℂ) := {u | ¬((∀ k, w029429 s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, w029429 s τ σ ε (R c) u ≠ 0)} ∪ Z with hN
    have w767186 : volume N = 0 := measure_union_null (ae_iff.1 w863869) w512847
    have w926297 : ∀ u ∉ N, (∀ k, w029429 s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, w029429 s τ σ ε (R c) u ≠ 0 := by
      intro u hu
      by_contra h
      exact hu (Set.mem_union_left Z h)
    have hreg : ∀ u ∉ N, ∀ r : m.ring,
        u ∈ w152585 s τ σ ε ρ ((r : w508860 hM ρ) : F) := by
      intro u hu r
      have hr : (r : w508860 hM ρ) ∈ Algebra.adjoin L (T : Set _) := by
        rw [hT]
        exact r.2
      exact w534329 w441061 (fun k hk => w669174 ⟨k, hk⟩ u ((w926297 u hu).1 ⟨k, hk⟩))
        hr
    have w102701 : volume (w946805 '' (N ∩ U)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((w660390.mono Set.inter_subset_right).restrictScalars ℝ)
        (measure_mono_null Set.inter_subset_left w767186)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 w102701] with z hz
    have hnot : ∀ u : {u // u ∈ U ∩ w997552 τ M ∧ w946805 u = z}, u.1 ∉ N :=
      fun u hu => hz ⟨u.1, ⟨hu, u.2.1.1⟩, u.2.2⟩
    let ψ : {u // u ∈ U ∩ w997552 τ M ∧ w946805 u = z} →
        {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} :=
      fun u => ⟨w084487 w441061 m u.1 (hreg u.1 (hnot u)),
        w734886 w441061 m u.1 _, fun j => congrFun u.2.2 j⟩
    have hinj : Function.Injective ψ := by
      intro u₁ w188269 h
      have hφ := congrArg Subtype.val h
      by_contra w713276
      have hne' : u₁.1 ≠ w188269.1 := fun h' => w713276 (Subtype.ext h')
      obtain ⟨c, hc⟩ := w581691 u₁.1 ⟨u₁.2.1.2, fun h' => hnot u₁ (Or.inr h')⟩
        w188269.1 ⟨w188269.2.1.2, fun h' => hnot w188269 (Or.inr h')⟩ hne'
      apply hc
      rw [(w599816 c u₁.1 ((w926297 u₁.1 (hnot u₁)).2 c)).eq_of_nhds,
        (w599816 c w188269.1 ((w926297 w188269.1 (hnot w188269)).2 c)).eq_of_nhds]
      exact congrArg (fun φ : m.ring →+* ℂ => φ ⟨w944897 hM ρ c, w003287.1 c⟩) hφ
    refine le_trans (le_of_eq (tsum_congr fun u => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2)
    rfl

end w439130.w611278
