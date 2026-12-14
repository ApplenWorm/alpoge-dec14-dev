import P.M19701
import P.M21188

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

theorem w765305 : w979921 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G c d hF hc hd
  have hpre := hP.model.pre
  set τ : Ω := t - algebraMap L Ω c with w357142
  obtain ⟨w396367, hdt, hdc, hlift⟩ := hE.lift
  have w224024 : w396367 τ = 1 := by simp [w357142, hdt, hdc]
  have w551961 : τ ≠ 0 := fun h => by simp [h] at w224024
  have w159317 : algebraMap Ω F τ ≠ 0 := by simpa using w551961
  have w288061 : E.a (algebraMap Ω F τ) = 1 := by rw [hlift, w224024, map_one]
  have w512329 : E.X.D (algebraMap Ω F τ) = 0 := E.X.D.map_algebraMap τ
  have w845943 : v231836 E.a E.X.D (algebraMap Ω F τ) = ((algebraMap Ω F τ)⁻¹, 0) := by
    simp [v231836, w288061, w512329]
  obtain ⟨⟨hK0, -, -⟩, -⟩ := o.w265582.w906912 L Ω F t hB E.X b S M hpre
  have w485161 : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have w734129 := o.k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := o.k.model.w140320 L Ω F t hB E.X b S M hpre
  have hbase : v231836 E.a E.X.D (algebraMap Ω F τ) ∈ w734887 E d := by
    obtain ⟨i, hi, hiφ⟩ := hd.base
    exact ⟨i, hi, by rw [hiφ]⟩
  refine ⟨fun β hβ => ?_, fun β V hV => ⟨w845943 ▸ hbase, ?_⟩⟩
  · have hn : β ∈ S.v259673 := hP.sub hβ
    have w655680 : S.w224517 β ∈ S.v259673 := by
      simp only [w753444.v259673, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.w460929] at hn ⊢
      exact fun e => hn e.symm
    have hgx : M.gen E.X β = M.par β / E.X.D (M.par β) := by simp [w289150.gen, hn]
    have hgy : M.gen E.X (S.w224517 β) = M.par (S.w224517 β) / E.X.D (M.par (S.w224517 β)) := by simp [w289150.gen, w655680]
    have w815993 := (hg1 β hn).1
    obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β).2.2 hn
    have hx0 : M.par β ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    have hy0 : M.par (S.w224517 β) ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    have w252782 : E.X.D (M.par β) ≠ 0 := fun h => w485161 β (by rw [hgx, h, div_zero])
    have w215061 : E.X.D (M.par (S.w224517 β)) ≠ 0 := fun h => w485161 (S.w224517 β) (by rw [hgy, h, div_zero])
    have hrel : M.par β * E.X.D (M.par (S.w224517 β)) + M.par (S.w224517 β) * E.X.D (M.par β) = 0 := by
      have := congrArg E.X.D hw
      rw [Derivation.leibniz, E.X.D.map_algebraMap] at this
      simpa [smul_eq_mul] using this
    have hA' : ∑ j, E.κ j • lam (S.w224517 β) j =
        ∑ j, E.κ j • lam β j + E.κ (io β) • (M.gen E.X β / (M.par β * M.par (S.w224517 β))) := by
      simp only [hF.w126701 β, smul_add, Finset.sum_add_distrib]
      congr 1
      simp [hβ, smul_ite]
    have w831488 := hc.lift β
    have hL2 := hc.lift (S.w224517 β)
    have w598112 : M.par (S.w224517 β) ∈ M.v129527 β := M.w873980 β ▸ (hpre.par (S.w224517 β)).1
    have hK := hc.keep β _ w598112
    rw [hA', w815993] at hL2
    have v1 := w831488.2.2
    have v2 := hL2.2.1
    have vK := hK.2.2
    have w280421 : M.v (S.w224517 β).1 (M.par (S.w224517 β)) = 1 := (w734129 (S.w224517 β)).2.2.1
    have w759487 : algebraMap Ω F (τ * E.κ (io β)) =
        -(M.par β * M.par (S.w224517 β)) * (τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) /
          M.gen E.X β + τ • (∑ j, E.κ j • lam β j + E.κ (io β) • (M.gen E.X β / (M.par β * M.par (S.w224517 β))) -
            E.a (M.par (S.w224517 β)) / E.X.D (M.par (S.w224517 β))) / -M.gen E.X β) -
          M.par β * τ • (E.a (M.par (S.w224517 β)) - E.a (M.par β) / E.X.D (M.par β) * E.X.D (M.par (S.w224517 β))) := by
      simp only [Algebra.smul_def, map_mul, hgx]
      linear_combination (norm := skip) (-(algebraMap Ω F τ) * (E.a (M.par β) / E.X.D (M.par β) -
        E.a (M.par (S.w224517 β)) / E.X.D (M.par (S.w224517 β)))) * hrel
      field_simp
      ring
    rw [← hpre.ext (S.w224517 β).1, w759487]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, map_mul, w280421, mul_one]
      exact mul_le_of_le_one_right zero_le ((Valuation.map_add _ _ _).trans (max_le v1 v2))
    · rw [map_mul]
      exact mul_le_of_le_one_right zero_le vK
  · set p := M.par β with hp
    set q := E.a p / E.X.D p with hq
    set g := M.gen E.X β with hgd
    set A : F := ∑ j, E.κ j • lam β j with w057948
    have hg0 : g ≠ 0 := w485161 β
    set T : Submodule V (F × F) := Submodule.span V (w734887 E d) with hT
    have w872831 : ∀ φ, (∃ j ∈ d, j.φ = φ) → ∀ z ∈ V, z • v231836 E.a E.X.D φ ∈ T := by
      rintro φ ⟨j, hj, rfl⟩ z hz
      exact T.smul_mem (⟨z, hz⟩ : V) (Submodule.subset_span ⟨j, hj, rfl⟩)
    have hcst : ∀ z ∈ V, (z / algebraMap Ω F τ, (0 : F)) ∈ T := by
      intro z hz
      obtain ⟨j, hj, w253056⟩ := hd.base
      have := w872831 _ ⟨j, hj, w253056⟩ z hz
      convert this using 1
      rw [w845943]
      simp [div_eq_mul_inv]
    have hw0 := hV _ (hc.lift β)
    have hX : (A / g, 1 / g) ∈ T := by
      have hsplit : (A / g, 1 / g) = (q / g, 1 / g) + ((τ • (A - q) / g) / algebraMap Ω F τ, 0) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Algebra.smul_def]
          field_simp
          ring
        · simp
      rw [hsplit]
      refine T.add_mem ?_ (hcst _ hw0)
      by_cases hn : β ∈ S.v259673
      · have hgen : g = p / E.X.D p := by simp [hgd, w289150.gen, hn, hp]
        rcases w263109.w302550 E.a E.X.D   p q hq with h | h
        · rw [hgen, h]
          obtain ⟨j, hj, w253056⟩ := hd.node β hn
          simpa using w872831 _ ⟨j, hj, w253056⟩ 1 V.one_mem
        · rw [hgen, h]
          exact T.zero_mem
      · obtain ⟨j, hj, w720060, w217055, -, hinv⟩ := hd.smooth β hn
        have hk := hV _ (hc.keep β j.φ w720060)
        have w018247 : j.φ ≠ 0 := fun h => w217055 (by simp [h])
        rw [w263109.w145730 E.a E.X.D j.φ q g (τ • (E.a j.φ - q * E.X.D j.φ)) (algebraMap Ω F τ) w159317 w018247 w217055
          (Algebra.smul_def _ _)]
        refine T.sub_mem (w872831 _ ⟨j, hj, rfl⟩ _ (mul_mem (hV _ w720060) (hV _ hinv))) ?_
        exact hcst _ (mul_mem hk (hV _ hinv))
    have w712491 : w687699 E.κ (lam β, 1) = g • (A / g, 1 / g) := by
      simp only [w687699, Prod.smul_mk, smul_eq_mul]
      refine Prod.ext ?_ ?_
      · simp only [w057948]
        field_simp
      · field_simp
    rw [w712491]
    exact w070911 g (fun s hs => w094216 g hs) hX

end w439130.w893729.v024315.w386538
