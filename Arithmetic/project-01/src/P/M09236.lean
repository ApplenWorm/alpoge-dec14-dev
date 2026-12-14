module
public import P.M05702

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w690830
open IsLocalRing w209940
open scoped NNReal

section w377882
variable {K : Type} [Field K] (u : Valuation K ℝ≥0)

theorem w556426 {σ : Type} (P : MvPolynomial σ K) (hP : P ≠ 0) :
    ∃ (c : K) (Q : MvPolynomial σ u.valuationSubring), c ≠ 0 ∧
      P = MvPolynomial.C c * Q.map u.valuationSubring.subtype ∧ ∃ d, u (Q.coeff d : K) = 1 := by
  classical
  have w713276 : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hP (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨d₀, h₀, hmax⟩ := P.support.exists_max_image (fun d => u (P.coeff d)) w713276
  set c := P.coeff d₀ with w839225
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.1 h₀
  have hpos : 0 < u c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff u).2 hc0)
  have hle : ∀ d, u (P.coeff d) ≤ u c := fun d => by
    by_cases hd : P.coeff d = 0
    · simp [hd]
    · exact hmax d (MvPolynomial.mem_support_iff.2 hd)
  have hmem : MvPolynomial.C c⁻¹ * P ∈ Set.range (MvPolynomial.map u.valuationSubring.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    refine ⟨⟨_, ?_⟩, rfl⟩
    show u ((MvPolynomial.C c⁻¹ * P).coeff d) ≤ 1
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    exact (inv_mul_le_one₀ hpos).2 (hle d)
  obtain ⟨Q, hQ⟩ := hmem
  refine ⟨c, Q, hc0, ?_, d₀, ?_⟩
  · rw [hQ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  · have := congrArg (fun p : MvPolynomial σ K => p.coeff d₀) hQ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, ← w839225] at this
    change u (u.valuationSubring.subtype (Q.coeff d₀)) = 1
    rw [this, map_mul, map_inv₀, inv_mul_cancel₀ hpos.ne']

end w377882

section Tower
variable {E F : Type} [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0)

def w847034 : (v.comap (algebraMap E F)).valuationSubring →+* v.valuationSubring :=
  ((algebraMap E F).comp (v.comap (algebraMap E F)).valuationSubring.subtype).codRestrict
    v.valuationSubring fun a => by
      show v (algebraMap E F (a : E)) ≤ 1
      exact a.2

theorem w022440 (a : (v.comap (algebraMap E F)).valuationSubring) :
    ((w847034 (E := E) v a : v.valuationSubring) : F) = algebraMap E F a := rfl

instance : IsLocalHom (w847034 (E := E) v) := ⟨fun a ha => by
  rw [w209940.v176407] at ha ⊢
  exact ha⟩

def w741080 : Subfield (ResidueField v.valuationSubring) :=
  (ResidueField.map (w847034 (E := E) v)).fieldRange

theorem w967764 {y : ResidueField v.valuationSubring} :
    y ∈ w741080 (E := E) v ↔ ∃ a, residue _ (w847034 (E := E) v a) = y := by
  rw [w741080, RingHom.mem_fieldRange]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective z
    exact ⟨c, (ResidueField.map_residue _ _).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨residue _ c, ResidueField.map_residue _ _⟩

def w361119 : (v.comap (algebraMap E F)).valuationSubring →+* w741080 (E := E) v :=
  (ResidueField.map (w847034 (E := E) v)).rangeRestrictField.comp (residue _)

theorem w497671 (a : (v.comap (algebraMap E F)).valuationSubring) :
    ((w361119 (E := E) v a : w741080 (E := E) v) : ResidueField v.valuationSubring) = residue _ (w847034 (E := E) v a) :=
  ResidueField.map_residue _ _

theorem w387995 (a : (v.comap (algebraMap E F)).valuationSubring) :
    w361119 (E := E) v a = 0 ↔ v (algebraMap E F a) < 1 := by
  rw [← ZeroMemClass.coe_eq_zero, w497671, w209940.v802981, w022440]

theorem w335240 {ι : Type} (y : ι → F) (hy : ∀ i, v (y i) ≤ 1)
    (h : AlgebraicIndependent (w741080 (E := E) v) fun i => residue v.valuationSubring ⟨y i, hy i⟩) :
    AlgebraicIndependent E y := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra w713276
  obtain ⟨c, Q, hc0, hPQ, d, hd⟩ := w556426 (v.comap (algebraMap E F)) P w713276
  let y' : ι → v.valuationSubring := fun i => ⟨y i, hy i⟩
  have hcoe : ((MvPolynomial.eval₂ (w847034 (E := E) v) y' Q : v.valuationSubring) : F) =
      MvPolynomial.aeval y (Q.map (v.comap (algebraMap E F)).valuationSubring.subtype) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype (w847034 (E := E) v) y' Q
  have hres : residue _ (MvPolynomial.eval₂ (w847034 (E := E) v) y' Q) =
      MvPolynomial.aeval (fun i => residue _ (y' i)) (Q.map (w361119 (E := E) v)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  have h0 : MvPolynomial.aeval y (Q.map (v.comap (algebraMap E F)).valuationSubring.subtype) = 0 := by
    rw [hPQ, map_mul, MvPolynomial.aeval_C] at hP
    exact (mul_eq_zero.1 hP).resolve_left ((map_ne_zero (algebraMap E F)).2 hc0)
  have h1 : MvPolynomial.aeval (fun i => residue _ (y' i)) (Q.map (w361119 (E := E) v)) = 0 := by
    rw [← hres, w209940.v802981, hcoe, h0, map_zero]
    exact zero_lt_one
  have h2 := congrArg (fun p : MvPolynomial ι (w741080 (E := E) v) => p.coeff d) ((algebraicIndependent_iff.1 h) _ h1)
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
  rw [w387995] at h2
  exact (ne_of_lt h2) hd

end Tower

theorem w416647 {K : Type} [Field K] [Algebra w687479 K] {n : ℕ} {y : Fin n → K}
    (h : v359387 w687479 y) : IsTranscendenceBasis w687479 y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance

theorem v728586 {F : Type} [Field F] [Algebra w687479 F] {s : w267866} {v : Valuation F ℝ≥0} {G : ℕ}
    {T : Fin G → F} (hG : w549286 s.v v T) (c : w687479) : v (algebraMap w687479 F c) = s.v c := by
  classical
  have h := hG (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h
  rw [h]
  by_cases h0 : c = 0
  · simp [h0]
  refine le_antisymm (Finset.sup_le fun d _ => ?_) (Finset.le_sup_of_le (b := 0) ?_ ?_)
  · rw [MvPolynomial.coeff_C]
    split_ifs <;> simp
  · simp [MvPolynomial.mem_support_iff, h0]
  · simp

theorem w527771 {F : Type} [Field F] [Algebra w687479 F] {s : w267866} {v : Valuation F ℝ≥0} {G : ℕ}
    {T : Fin G → F} (hG : w549286 s.v v T) (i : Fin G) : v (T i) ≤ 1 := by
  classical
  have h := hG (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X] at h
  rw [h]
  refine Finset.sup_le fun d _ => ?_
  rw [MvPolynomial.coeff_X']
  split_ifs <;> simp

end w690830

open w690830 w209940 IsLocalRing in
public theorem w300847 : w661782 := by
  intro w768197 E F _ _ _ _ _ _ s v g G x T hx hT hG
  classical
  have hc : ∀ c, v (algebraMap w687479 F c) = s.v c := v728586 hG
  have w857782 : ∀ i, v (T i) ≤ 1 := w527771 hG
  have w966832 : w283887 s v hc ≤ w741080 (E := E) v := by
    intro y hy
    obtain ⟨c, rfl⟩ := (w090316 s v hc).1 hy
    refine (w967764 v).2 ⟨⟨algebraMap w687479 E c, ?_⟩, ?_⟩
    · show v (algebraMap E F (algebraMap w687479 E c)) ≤ 1
      rw [← IsScalarTower.algebraMap_apply, hc]
      exact c.2
    · congr 1
      exact Subtype.ext (IsScalarTower.algebraMap_apply w687479 E F c).symm
  set k := w283887 s v hc
  set K := w741080 (E := E) v
  letI : Algebra k K := (Subfield.inclusion w966832).toAlgebra
  haveI : IsScalarTower k K (ResidueField v.valuationSubring) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hE : Algebra.trdeg w687479 E = g := by
    rw [← (w416647 hx).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hF : Algebra.trdeg w687479 F = G := by
    rw [← (w416647 hT).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hEF : (g : Cardinal) + Algebra.trdeg E F = G := by
    rw [← hE, ← hF]; exact trdeg_add_eq w687479 E (A := F)
  have hκ : (G : Cardinal) ≤ Algebra.trdeg k (ResidueField v.valuationSubring) := by
    simpa using (w199302 s v hc T w857782 hG).cardinalMk_le_trdeg
  have w206757 : Algebra.trdeg K (ResidueField v.valuationSubring) ≤ Algebra.trdeg E F := by
    obtain ⟨S, hS⟩ := exists_isTranscendenceBasis K (ResidueField v.valuationSubring)
    rw [← hS.cardinalMk_eq_trdeg]
    choose a ha using fun z : S => residue_surjective (z : ResidueField v.valuationSubring)
    have hind := w335240 (E := E) v (fun z => ((a z : v.valuationSubring) : F))
      (fun z => (a z).2) (by convert hS.1 using 1; funext z; exact ha z)
    exact hind.cardinalMk_le_trdeg
  have w081924 := trdeg_add_eq k K (A := ResidueField v.valuationSubring)
  have hg : (g : Cardinal) ≤ Algebra.trdeg k K := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (hlt.trans ((Cardinal.natCast_lt_aleph0 (n := g))))
    have hfin : Algebra.trdeg E F < Cardinal.aleph0 :=
      lt_of_le_of_lt (le_add_self.trans hEF.le) ((Cardinal.natCast_lt_aleph0 (n := G)))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
    obtain ⟨m', hm'⟩ := Cardinal.lt_aleph0.1 (w206757.trans_lt hfin)
    rw [hm] at hEF w206757
    rw [hm'] at w206757 w081924
    rw [hn] at hlt w081924
    rw [← w081924] at hκ
    norm_cast at hEF w206757 hlt hκ
    omega
  obtain ⟨S', hS'⟩ := exists_isTranscendenceBasis k K
  rw [← hS'.cardinalMk_eq_trdeg, ← Cardinal.mk_fin, Cardinal.le_def] at hg
  obtain ⟨f⟩ := hg
  have hz : AlgebraicIndependent k fun i => ((f i : S') : K) := hS'.1.comp f f.injective
  choose a ha using fun i => (w967764 (E := E) v).1 (f i : S').1.2
  set T' : Fin g → E := fun i => ((a i : (v.comap (algebraMap E F)).valuationSubring) : E)
  have w783926 : ∀ i, v ((algebraMap E F ∘ T') i) ≤ 1 := fun i => (a i).2
  have hres : AlgebraicIndependent k (w783352 v (algebraMap E F ∘ T') w783926) := by
    have := hz.map' (f := IsScalarTower.toAlgHom k K (ResidueField v.valuationSubring)) Subtype.val_injective
    convert this using 1
    funext i
    exact ha i
  have w927910 := w181085 s v hc _ w783926 hres
  have hGE : w549286 s.v (v.comap (algebraMap E F)) T' := fun P => by
    rw [Valuation.comap_apply, ← MvPolynomial.aeval_algebraMap_apply]
    exact w927910 P
  have hind : AlgebraicIndependent w687479 T' := by
    rw [algebraicIndependent_iff]
    intro P hP
    have h0 := hGE P
    rw [hP, map_zero] at h0
    by_contra w713276
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 w713276
    have hle := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h0] at hle
    exact hd ((Valuation.zero_iff _).1 (le_antisymm hle zero_le'))
  exact ⟨T', ((w768197 w687479 E g x).2.2 hx).2.1 T' hind, hGE⟩

end w439130.w611278.Dual
