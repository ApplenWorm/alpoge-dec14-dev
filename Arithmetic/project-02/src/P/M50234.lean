import P.M34940
import P.M13228
import P.M69192

noncomputable section
namespace w439130.v240138
open w563048.V Polynomial Module IntermediateField IsLocalRing
open scoped Polynomial.Bivariate

namespace w926867
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]

theorem w842180 (h : w044286) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {z : L} (hz : z ∈ w163803 W.toSubring f) :
    ∃ G : W[X][Y], G.Monic ∧ G.map (w059637 W f) = (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) := by
  obtain ⟨G, hm, w325820, w428092⟩ := w955756 h W hW hf hz
  obtain ⟨G₀, h1, h2⟩ := v768555 W f hm w325820
  exact ⟨G₀, h1, h2.trans w428092⟩

theorem w409602 (h : w044286) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {g : L} {m : ℕ}
    {Q : Fin m → v921748 K L} (ν : w984841 W g Q) (hν : ν.w021741) (F : IntermediateField K L) (hF : K⟮g⟯ = F) :
    ∃ (B : PowerBasis F L) (D : K[X]), B.gen ∈ w163803 W.toSubring g ∧ W.valuation (D.coeff 0) = 1 ∧
      aeval g D = ((Algebra.discr F B.basis : F) : L) := by
  subst hF
  have := w275895 ν.tr
  obtain ⟨z, hz, S, hS, hSU⟩ := w055694 h W hW ν hν
  obtain ⟨G, hm, w428092⟩ := w842180 h W hW ν.tr hz
  have hd : G.natDegree = (minpoly K⟮g⟯ z).natDegree := by
    rw [← hm.natDegree_map (w059637 W g), w428092, natDegree_map]
  have w432456 : (G.map (w059637 W g)).eval z = 0 := by rw [w428092, eval_map_algebraMap, minpoly.aeval]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : W[X] →+* ResidueField W, ρ = (residue W).comp (evalRingHom 0) := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := w610482 (hm.map ρ) S (fun s hs => by
    obtain ⟨U, a, hU, hg, hza, rfl⟩ := hSU s hs
    exact hρ ▸ w355350 W hU a hg hza w432456) (by rw [hm.natDegree_map, hd, hS]; exact minpoly.natDegree_le z)
  rw [hm.natDegree_map] at h1 h2
  rw [Polynomial.derivative_map, resultant_map_map] at h2
  have htop : K⟮g⟯⟮z⟯ = ⊤ := (Field.primitive_element_iff_minpoly_natDegree_eq _ z).2 (by rw [← hd, h1, hS])
  obtain ⟨B, hB⟩ : ∃ B : PowerBasis K⟮g⟯ L, B.gen = z :=
    ⟨(adjoin.powerBasis (IsIntegral.of_finite K⟮g⟯ z)).map ((equivOfEq htop).trans topEquiv), rfl⟩
  subst hB
  obtain ⟨e, he⟩ := w814102 W g B hm w428092
  refine ⟨B, _, hz, ?_, (w406920 W g _).symm.trans he⟩
  generalize resultant G (derivative G) G.natDegree G.natDegree = r at h2
  have h3 : ρ ((-1) ^ e * r) ≠ 0 := by
    rw [map_mul, map_pow, map_neg, map_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h2
  generalize (-1) ^ e * r = s at h3
  rw [hρ, RingHom.comp_apply, coe_evalRingHom, ← coeff_zero_eq_eval_zero, Ne, residue_eq_zero_iff,
    W.valuation_lt_one_iff, not_lt] at h3
  rw [coeff_map]
  exact le_antisymm (W.valuation_le_one _) h3

theorem w126262 (h : w044286) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {m : ℕ} {Q : Fin m → v921748 K L} (ν : w984841 W f⁻¹ Q) (hν : ν.w021741) :
    ∃ (B : PowerBasis K⟮f⟯ L) (D : K[X]), B.gen ∈ w163803 W.toSubring f ∧ (∀ n, D.coeff n ∈ W) ∧
      W.valuation D.leadingCoeff = 1 ∧ aeval f D = ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L) := by
  have := w275895 hf
  have w085608 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  have hF : K⟮f⁻¹⟯ = K⟮f⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K f)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)))
  obtain ⟨B', D', hz', hD', w681963⟩ := w409602 h W hW ν hν _ hF
  obtain ⟨n, hn⟩ := w962091 h W hW hf ν.tr hz'
  obtain ⟨c, hc⟩ : ∃ c : K⟮f⟯, algebraMap K⟮f⟯ L c = f ^ n := ⟨⟨_, pow_mem (mem_adjoin_simple_self K f) n⟩, rfl⟩
  have c0 : c ≠ 0 := fun e => pow_ne_zero n w085608 (by rw [← hc, e, map_zero])
  obtain ⟨B, M, hB, hM⟩ := w130503 B' c0
  have hz : B.gen ∈ w163803 W.toSubring f := by rwa [hB, hc]
  obtain ⟨G, hm, w428092⟩ := w842180 h W hW hf hz
  obtain ⟨e, he⟩ := w814102 W f B hm w428092
  rw [w406920] at he
  refine ⟨B, _, hz, fun i => by rw [coeff_map]; exact Subtype.prop _, ?_, he⟩
  rw [w867146 hf (D' := D') (M := n * M) (fun e => by simp [e] at hD') ?_, hD']
  rw [he, w681963, hM, ← IntermediateField.algebraMap_apply, map_mul, map_pow, hc, pow_mul,
    IntermediateField.algebraMap_apply]

end w926867

theorem w480275 (h : w044286) : w518530 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hν d C hd hC k η hη
  obtain ⟨ν', -, -, hν'⟩ := (h.w961102 K L W hW f m Q ν hν d C hd hC).1
  obtain ⟨B, D, hz, w102958, w575570, hD⟩ := w926867.w126262 h W hW ν.tr ν' hν'
  exact w926867.w887238 h W hW ν hν d C hd hC k η hη B D hz w102958 w575570 hD

end w439130.v240138
