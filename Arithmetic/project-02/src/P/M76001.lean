import P.M62569

noncomputable section
namespace w439130.v240138.w558538
open w563048.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} [IsAlgClosed K] [CharZero K]
  [w523590 K L] (h : w380274) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem w412264 (hf : Transcendental K f) {y : L} {p : K[X]} (hp : w388255 f y p) :
    (Algebra.trace K⟮f⟯ L y : L) = aeval f p := hp

theorem w502806 (hf : Transcendental K f) : ∀ y ∈ w163803 W.toSubring f, (∀ β ∈ w163803 W.toSubring f, ∀ p n,
    w388255 f (y * β) p → W.valuation (p.coeff n) < 1) → ∀ V ∈ w037300 W f, V.V.valuation y < 1 := by
  intro y hy ht V hV
  haveI : FiniteDimensional K⟮f⟯ L := w275895 hf
  have cl := h.closure K L W hW f hf
  refine w402970 (F := K⟮f⟯) V.V (fun q => by
    rw [← map_ratCast (algebraMap K L)]; exact (w509576 V _).2 (hW q)) (w839099 h hW hf hy V hV) fun k hk => ?_
  have hA : y ^ (k - 1) ∈ w163803 W.toSubring f := pow_mem hy _
  obtain ⟨p, hp, hpW⟩ := cl.2.2.2.2.2.1 _ (mul_mem hy hA)
  have e : y * y ^ (k - 1) = y ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [IntermediateField.algebraMap_apply, ← e, w412264 h hW hf hp]
  exact (w721925 h hW hf hV hpW).2 fun n => ht _ hA p n hp

theorem v237384 (hf : Transcendental K f) (Λ : v113175 W f) [Fintype (w037300 W f)] :
    Submodule.span K⟮f⟯ (Set.range Λ.b) = ⊤ := by
  classical
  haveI : FiniteDimensional K⟮f⟯ L := w275895 hf
  have cl := h.closure K L W hW f hf
  by_contra hS
  obtain ⟨φ, w018247, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hS)
  have hB := traceForm_nondegenerate K⟮f⟯ L
  set x := ((Algebra.traceForm K⟮f⟯ L).toDual hB).symm φ with w099048
  have hx : ∀ z, Algebra.trace K⟮f⟯ L (x * z) = φ z := fun z => by
    rw [← Algebra.traceForm_apply, ← LinearMap.BilinForm.toDual_def hB, w099048, LinearEquiv.apply_symm_apply]
  have x0 : x ≠ 0 := fun e => w018247 (by
    ext z; rw [LinearMap.zero_apply, ← hx z, e, zero_mul, map_zero])
  have w316684 : ∀ i, φ (Λ.b i) = 0 := fun i => hφ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, t0, ht, w105420, hV0, h1⟩ := v563462 h hW cl.1 cl.2.1 x0
  obtain ⟨p, hp1, w840784⟩ := cl.2.2.2.2.2.2.1 (x / algebraMap K L t) ht
  set x' := aeval f p * (x / algebraMap K L t) with w634853
  let g : K⟮f⟯ := aeval (AdjoinSimple.gen K f) p * (algebraMap K K⟮f⟯ t)⁻¹
  have hg : ∀ z, x' * z = g • (x * z) := fun z => by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_inv, IntermediateField.coe_algebraMap_apply, w634853]
    ring
  have hx' : ∀ z, Algebra.trace K⟮f⟯ L (x' * z) = g * φ z := fun z => by
    rw [hg, LinearMap.map_smul, smul_eq_mul, hx]
  have w132753 : w105420.V.valuation x' = 1 := by rw [w634853, Valuation.map_mul, hp1 w105420 hV0, h1, one_mul]
  refine (w502806 h hW hf x' w840784 ?_ w105420 hV0).ne w132753
  intro β hβ q n hq
  have w789355 : ∀ V ∈ w037300 W f, β ∈ V.V := w839099 h hW hf hβ
  have hμ : ∀ i : (Σ V : w037300 W f, Fin (Λ.d V)), (((Λ.c i.1).repr (i.1.1.v040221 β) i.2 : _) : i.1.1.v760515) ∈
      (ResidueField W)⟮i.1.1.v040221 f⟯ := fun i => ((Λ.c i.1).repr (i.1.1.v040221 β) i.2).2
  choose r w461320 w433663 w227885 using fun i => w772271 h hW i.1.2 (hμ i)
  set z := β - ∑ i, r i * Λ.b i with w080598
  have w919233 : ∀ i, ∀ V ∈ w037300 W f, r i ∈ V.V := fun i V hV => w718226 h hW hf (w461320 i) i.1.2 hV (w433663 i)
  have bV : ∀ i, ∀ V ∈ w037300 W f, Λ.b i ∈ V.V := fun i => w839099 h hW hf (Λ.mem i)
  have hz : ∀ V ∈ w037300 W f, V.V.valuation z < 1 := by
    intro V hV
    have sV : ∑ i, r i * Λ.b i ∈ V.V := sum_mem fun i _ => V.V.mul_mem _ _ (w919233 i V hV) (bV i V hV)
    refine (V.w149667 (sub_mem (w789355 V hV) sV)).1 ?_
    rw [V.w286203 (w789355 V hV) sV, w503447 _ _ _ fun i _ => V.V.mul_mem _ _ (w919233 i V hV) (bV i V hV),
      Fintype.sum_sigma, Finset.sum_eq_single (⟨V, hV⟩ : w037300 W f), sub_eq_zero]
    · conv_lhs => rw [← (Λ.c ⟨V, hV⟩).sum_repr (V.v040221 β)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.w574632 (w919233 _ V hV) (bV _ V hV), w227885 ⟨⟨V, hV⟩, j⟩, Algebra.smul_def]
      exact congrArg _ (Λ.self ⟨⟨V, hV⟩, j⟩).symm
    · intro V' _ hV'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.w574632 (w919233 _ V hV) (bV _ V hV), Λ.other ⟨V', j⟩ ⟨V, hV⟩ (Ne.symm hV'), mul_zero]
    · simp
  have w166949 : ∀ V ∈ w037300 W f, x' ∈ V.V := fun V hV => by
    rw [w634853]; exact V.V.mul_mem _ _ ((V.V.valuation_le_one_iff _).1 (hp1 V hV).le) (ht V hV)
  have w387345 := w102886 h hW hf (x := x' * z) (fun V hV => w629804 V.V (w166949 V hV) (hz V hV)) hV0
  have w592256 : Algebra.trace K⟮f⟯ L (x' * β) = Algebra.trace K⟮f⟯ L (x' * z) := by
    have e : x' * β = x' * z + ∑ i, (⟨r i, w461320 i⟩ : K⟮f⟯) • (x' * Λ.b i) := by
      simp only [w080598, Algebra.smul_def, IntermediateField.algebraMap_apply, mul_sub, Finset.mul_sum]
      have e2 : ∀ i, r i * (x' * Λ.b i) = x' * (r i * Λ.b i) := fun i => by ring
      simp only [e2, sub_add_cancel]
    rw [e, map_add, map_sum, add_eq_left]
    exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.map_smul, hx', w316684, mul_zero, smul_zero]
  obtain ⟨q', hq', w082384⟩ := cl.2.2.2.2.2.1 _ (mul_mem w840784 hβ)
  have qq : q = q' := (transcendental_iff_injective.1 hf) ((w412264 h hW hf hq).symm.trans (w412264 h hW hf hq'))
  subst qq
  refine (w721925 h hW hf hV0 w082384).1 ?_ n
  rw [← w412264 h hW hf hq, w592256]; exact w387345

theorem v547014 (hf : Transcendental K f) (Λ : v113175 W f) [Fintype (w037300 W f)] :
    Fintype.card (Σ V : w037300 W f, Fin (Λ.d V)) = finrank K⟮f⟯ L := by
  haveI : FiniteDimensional K⟮f⟯ L := w275895 hf
  exact (finrank_eq_card_basis (Basis.mk (v255836 h hW hf Λ) (v237384 h hW hf Λ).ge)).symm

end w439130.v240138.w558538
