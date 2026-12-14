module
public import P.M60805
public import P.M59310
public import P.M99019
public import P.M16539

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494
open NumberField IsDedekindDomain w681870 Dual
open scoped NNReal ENNReal nonZeroDivisors

namespace w579866

theorem w067750 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : Subalgebra (𝓞 L) K) (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) :
    (∀ c : L, algebraMap L K c ∈ O) ∨
      ∃ w : HeightOneSpectrum (𝓞 L), ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
  classical
  by_cases h : ∀ c : L, algebraMap L K c ∈ O
  · exact Or.inl h
  right
  push_neg at h
  obtain ⟨c₀, hc₀⟩ := h
  let V : ValuationSubring L := (w901816.w109672 O hO).comap (algebraMap L K)
  have hV : ∀ c, c ∈ V ↔ algebraMap L K c ∈ O := fun c => by
    rw [ValuationSubring.mem_comap]
    exact Iff.rfl
  have hint : ∀ r : 𝓞 L, (r : L) ∈ V := fun r => by
    rw [hV, ← IsScalarTower.algebraMap_apply]
    exact O.algebraMap_mem r
  let p : Ideal (𝓞 L) :=
    { carrier := {r | V.valuation (algebraMap (𝓞 L) L r) < 1}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, map_add] at hx hy ⊢
        exact lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at hx ⊢
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hint c))) hx }
  have hp : ∀ r : 𝓞 L, r ∈ p ↔ V.valuation (r : L) < 1 := fun r => Iff.rfl
  have w827775 : ∀ x y : 𝓞 L, ((x * y : 𝓞 L) : L) = (x : L) * (y : L) := fun x y => map_mul (algebraMap (𝓞 L) L) x y
  have hprime : p.IsPrime := by
    refine ⟨fun h1 => ?_, fun {x y} hxy => ?_⟩
    · have := (hp 1).1 (h1 ▸ Submodule.mem_top)
      simp at this
    · rw [hp, w827775, map_mul] at hxy
      by_contra w713276
      push_neg at w713276
      rw [hp, hp, not_lt, not_lt] at w713276
      have hx1 := le_antisymm ((V.valuation_le_one_iff _).2 (hint x)) w713276.1
      have hy1 := le_antisymm ((V.valuation_le_one_iff _).2 (hint y)) w713276.2
      rw [hx1, hy1, one_mul] at hxy
      exact lt_irrefl _ hxy
  have w713276 : p ≠ ⊥ := by
    intro hbot
    apply hc₀
    obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.mk'_surjective (𝓞 L)⁰ c₀
    dsimp only at hrd
    rw [← hrd, ← hV, IsFractionRing.mk'_eq_div]
    have w579870 : (d : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero d.2
    have w110546 : V.valuation ((d : 𝓞 L) : L) = 1 := by
      refine le_antisymm ((V.valuation_le_one_iff _).2 (hint _)) (not_lt.1 fun hlt => w579870 ?_)
      have : (d : 𝓞 L) ∈ p := (hp _).2 hlt
      rw [hbot] at this
      exact this
    rw [div_eq_mul_inv]
    refine V.mul_mem _ _ (hint r) ((V.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀, w110546, inv_one]
  let w : HeightOneSpectrum (𝓞 L) := ⟨p, hprime, w713276⟩
  refine ⟨w, fun c => ?_⟩
  rw [← hV]
  refine w681870.w398652.w968185 L w V hint (fun r hr x hx hrx => ?_) c
  have h1 : V.valuation ((r : L) * x) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hx)) ((hp r).1 hr)
  rw [hrx, map_one] at h1
  exact lt_irrefl _ h1

theorem w104097 (hF : w872074) {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F]
    [Algebra w687479 F] (a : L →+* w687479) (ψ : K →+* F) (w005232 : w475692 a ψ) {g : ℕ} (m : w219925 L K g)
    (n : ℕ) (hn : ∀ s : w267866, s.v n * w922246 s (ψ m.coeff) (fun j => ψ (m.coord j)) ≤ 1)
    (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (hO : w605109 L O)
    (hw : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) :
    w620455 L (O : Set K) (algebraMap L K (n : L) • m.w876779 L K) := by
  obtain ⟨hxb, -⟩ := (hF.w566188 L K g).1 m
  obtain ⟨T, hT⟩ := w901816.w798887 L K g w O (fun j => (m.coord j : K))
    m.isTranscendenceBasis hO hw
  have w789912 : v359387 L T := ((hF.w625828 L K g (fun j => (m.coord j : K))).2.2 hxb).2.1 T hT.indep
  obtain ⟨w652736, w807459, -⟩ := ((hF.w625828 L K g T).2.2 w789912).1 (m.w876779 L K)
  obtain ⟨s, hs⟩ := (hF.w827251 L a).1 w
  obtain ⟨v, hvp, hvf, w772319⟩ := hF.w190199 L K F a ψ w005232 g s w O T hs hT w789912
  have w365541 : m.w876779 L K = v489398 L (m.coeff : K) (fun j => (m.coord j : K)) := by
    simp [w219925.w876779, v489398]
  have hrel := (hF.w188922 L K w687479 F a ψ g 2 ![(m.coeff : K), -w652736] ![fun j => (m.coord j : K), T] w005232.1).1 (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← w365541, w807459]
    simp [v489398, neg_smul])
  rw [Fin.sum_univ_two] at hrel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hrel
  have w810129 : v489398 w687479 (ψ m.coeff) (fun j => ψ (m.coord j)) = v489398 w687479 (ψ w652736) (ψ ∘ T) := by
    rw [← sub_eq_zero, ← hrel]
    simp [v489398, neg_smul, sub_eq_add_neg]
  have hnorm : w596148 s v (v489398 w687479 (ψ m.coeff) (fun j => ψ (m.coord j))) (v (ψ w652736)) :=
    ⟨hvp, ψ ∘ T, ψ w652736, hvf, w810129, rfl⟩
  have hle : ((v (ψ w652736) : ℝ≥0) : ℝ≥0∞) ≤ w922246 s (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    unfold w922246
    exact le_iSup_of_le v (le_iSup_of_le (v (ψ w652736)) (le_iSup_of_le hnorm le_rfl))
  have hmul : ((s.v n * v (ψ w652736) : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.coe_mul]
    exact (mul_le_mul' le_rfl hle).trans (hn s)
  have hv1 : v (ψ (algebraMap L K (n : L) * w652736)) ≤ 1 := by
    have w484146 : ψ (algebraMap L K (n : L)) = algebraMap w687479 F (n : w687479) := by simp
    rw [map_mul, w484146, map_mul, hvp.const]
    exact_mod_cast hmul
  have hmem : algebraMap L K (n : L) * w652736 ∈ O := (w772319 _).2 hv1
  rw [w807459, v489398, smul_smul]
  refine ⟨1, ![algebraMap L K (n : L) * w652736], ![T], fun j => ⟨?_, fun i => ?_⟩, by simp⟩
  · fin_cases j
    simpa using hmem
  · fin_cases j
    simpa using hT.mem i

theorem w123169 {L K S : Type} [Field L] [Field K] [Algebra L K] [CommRing S] [Algebra S K] {g : ℕ}
    {O : Subalgebra S K} {t : K}
    (ht : t ∈ O) {ω : ⋀[K]^g Ω[K⁄L]} (h : w620455 L (O : Set K) ω) : w620455 L (O : Set K) (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨mul_mem ht (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

theorem w258964 (hgen : w664163) : w575086 := by
  intro hF w751008 L K F _ _ _ _ _ _ a ψ w005232 g m hcov
  have w728969 := fun O hO hc => hgen hF L K F a ψ w005232 g m O hcov hO hc
  by_cases hs : Nonempty w267866
  · obtain ⟨s⟩ := hs
    obtain ⟨n, hn, hnb⟩ := (w751008 F s g (ψ m.coeff) (fun j => ψ (m.coord j))).2 hcov
    refine ⟨(n : L), fun O hO _ => ?_, by exact_mod_cast hn.ne'⟩
    rcases w067750 O hO.1 with hc | ⟨w, hw⟩
    · exact w123169 (hc n) (w728969 O hO hc)
    · exact w104097 hF a ψ w005232 m n hnb w O hO hw
  · refine ⟨1, fun O hO _ => ?_, one_ne_zero⟩
    rcases w067750 O hO.1 with hc | ⟨w, _⟩
    · rw [map_one, one_smul]
      exact w728969 O hO hc
    · exact absurd ⟨((hF.w827251 L a).1 w).choose⟩ hs

end w579866

public theorem w051070 : w575086 :=
  w579866.w258964 w579866.w327801

end w439130.w611278.w561494
