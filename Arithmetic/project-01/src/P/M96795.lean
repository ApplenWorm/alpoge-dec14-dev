module
public import P.M32602

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.w361027
open scoped NNReal
open IsLocalRing

namespace w685249

variable {K L E F : Type} [Field K] [Field L] [Field E] [Field F]

theorem w042912 {a : K →+* L} {b : K →+* E} {c : L →+* F} {φ : E →+* F}
    (h : w765773 a b c φ) {ι : Type} {x : ι → E} (hx : letI := b.toAlgebra; LinearIndependent K x) :
    letI := c.toAlgebra; LinearIndependent L (φ ∘ x) := by
  classical
  letI := b.toAlgebra; letI := c.toAlgebra
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  have := h.2.1 s.card (x ∘ Subtype.val ∘ s.equivFin.symm)
    (hx.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
  exact (linearIndependent_equiv s.equivFin.symm).1 this

theorem v514655 {M : Type} [Field M] (v : Valuation M ℝ≥0) {x : v.valuationSubring}
    (hx : IsUnit x) : v x = 1 := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have hx1 : v x ≤ 1 := (v.mem_valuationSubring_iff _).1 x.2
  have hy1 : v y ≤ 1 := (v.mem_valuationSubring_iff _).1 y.2
  have hxy : v x * v y = 1 := by
    have := congrArg (fun z : v.valuationSubring => v (z : M)) hy
    simpa using this
  by_contra w713276
  have hlt : v x * v y < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_left zero_le (lt_of_le_of_ne hx1 w713276) hy1
  exact hlt.ne hxy

theorem w399461 {M : Type} [Field M] (v : Valuation M ℝ≥0) {x : v.valuationSubring}
    (hx : v x = 1) : IsUnit x := by
  have hx0 : (x : M) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    exact zero_ne_one hx
  have hinv : (x : M)⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hx, inv_one]
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

theorem w862851 {M : Type} [Field M] (v : Valuation M ℝ≥0) {x : v.valuationSubring}
    (hx : v x < 1) : residue v.valuationSubring x = 0 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  exact fun hu => hx.ne (v514655 v hu)

theorem w315687 {a : K →+* L} {b : K →+* E} {c : L →+* F} {ψ : E →+* F}
    (h : w765773 a b c ψ) (vK : Valuation K ℝ≥0) (w720879 : ValuationSubring L) (w489123 : ValuationSubring E)
    (w654381 : vK.valuationSubring →+* w720879) (w635820 : vK.valuationSubring →+* w489123)
    (ha : ∀ x, (w654381 x : L) = a x) (hb : ∀ x, (w635820 x : E) = b x)
    (ι' : ResidueField vK.valuationSubring →+* ResidueField w720879)
    (hι : ∀ r, ι' (residue _ r) = residue w720879 (w654381 r))
    (f : ResidueField w489123 →+ ResidueField vK.valuationSubring)
    (hf : ∀ r y, f (residue w489123 (w635820 r) * y) = residue _ r * f y)
    {ι : Type} [DecidableEq ι] (β : ι → w489123) (s : Finset ι) :
    ∀ α : ι → w720879, ∑ i ∈ s, c (α i) * ψ (β i) = 0 →
      ∑ i ∈ s, residue w720879 (α i) * ι' (f (residue w489123 (β i))) = 0 := by
  letI : Algebra K E := b.toAlgebra
  letI : Algebra L F := c.toAlgebra
  refine Finset.strongInduction (p := fun s => ∀ α : ι → w720879, ∑ i ∈ s, c (α i) * ψ (β i) = 0 →
      ∑ i ∈ s, residue w720879 (α i) * ι' (f (residue w489123 (β i))) = 0) ?_ s
  intro s ih α hα
  by_cases hind : LinearIndepOn K (fun i => (β i : E)) (s : Set ι)
  · have hL : LinearIndepOn L (fun i => ψ (β i : E)) (s : Set ι) :=
      w042912 h (x := fun i : (s : Set ι) => (β i : E)) hind
    rw [linearIndepOn_finset_iff] at hL
    have h0 := hL (fun i => (α i : L))
      (by simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hα)
    refine Finset.sum_eq_zero fun i hi => ?_
    have w229893 : α i = 0 := Subtype.ext (h0 i hi)
    simp [w229893]
  · rw [linearIndepOn_finset_iff] at hind
    push_neg at hind
    obtain ⟨g, hg, j, hj, w163131⟩ := hind
    obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => vK (g i)) ⟨j, hj⟩
    have hg₀ : g i₀ ≠ 0 := by
      intro h0
      have hle := hmax j hj
      simp only [h0, map_zero] at hle
      exact w163131 (vK.zero_iff.1 (nonpos_iff_eq_zero.1 hle))
    have hpos : 0 < vK (g i₀) := pos_iff_ne_zero.2 (vK.ne_zero_iff.2 hg₀)
    let k : ι → vK.valuationSubring := fun i =>
      if hi : i ∈ s then ⟨g i / g i₀, by
        rw [Valuation.mem_valuationSubring_iff, map_div₀, div_le_one₀ hpos]
        exact hmax i hi⟩ else 0
    have hk : ∀ i ∈ s, (k i : K) = g i / g i₀ := fun i hi => by simp [k, hi]
    have hk₀ : k i₀ = 1 := Subtype.ext (by rw [hk i₀ hi₀, div_self hg₀]; rfl)
    have w826590 : ∑ i ∈ s, b (k i) * (β i : E) = 0 := by
      have e : ∀ i ∈ s, b (k i : K) * (β i : E) = (b (g i₀))⁻¹ * (g i • (β i : E)) := by
        intro i hi
        rw [hk i hi, map_div₀, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hg, mul_zero]
    have hrel : ∑ i ∈ s.erase i₀, w635820 (k i) * β i = -β i₀ := by
      have h1 : ∑ i ∈ s, w635820 (k i) * β i = 0 := by
        apply Subtype.val_injective
        push_cast
        simp only [hb]
        exact w826590
      rw [← Finset.add_sum_erase s _ hi₀, hk₀, map_one, one_mul] at h1
      exact eq_neg_of_add_eq_zero_right h1
    have hE : ∑ i ∈ s.erase i₀, b (k i) * (β i : E) = -(β i₀ : E) := by
      have h2 := congrArg Subtype.val hrel
      push_cast at h2
      simpa only [hb] using h2
    have hcomm : ∀ x, c (a x) = ψ (b x) := fun x => (RingHom.congr_fun h.1 x).symm
    let α' : ι → w720879 := fun i => α i - w654381 (k i) * α i₀
    have hsum' : ∑ i ∈ s.erase i₀, c (α' i) * ψ (β i) = 0 := by
      have e1 : ∀ i, c (α' i : L) * ψ (β i) = c (α i) * ψ (β i) - c (α i₀) * ψ (b (k i) * β i) := by
        intro i
        simp only [α']
        push_cast
        simp only [ha, map_sub, map_mul, hcomm]
        ring
      rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, hE,
        map_neg]
      rw [← Finset.add_sum_erase s _ hi₀] at hα
      linear_combination hα
    have w213212 := ih (s.erase i₀) (Finset.erase_ssubset hi₀) α' hsum'
    have hres : ∑ i ∈ s.erase i₀, residue _ (k i) * f (residue w489123 (β i)) = -f (residue w489123 (β i₀)) := by
      simp_rw [← hf, ← map_mul, ← map_sum, hrel, map_neg]
    have e2 : ∀ i, residue w720879 (α' i) * ι' (f (residue w489123 (β i))) = residue w720879 (α i) * ι' (f (residue w489123 (β i)))
        - residue w720879 (α i₀) * ι' (residue _ (k i) * f (residue w489123 (β i))) := by
      intro i
      simp only [α', map_sub, map_mul, ← hι]
      ring
    rw [Finset.sum_congr rfl (fun i _ => e2 i), Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum ι', hres,
      map_neg] at w213212
    rw [← Finset.add_sum_erase s _ hi₀]
    linear_combination w213212

end w685249

open w685249 in
public theorem w155327 : w337125 := by
  intro K L E F _ _ _ _ a b c ψ u w h _ huw n α β hint w740289 hsum
  classical
  let vK : Valuation K ℝ≥0 := u.comap a
  let w720879 := u.valuationSubring
  let w489123 := w.valuationSubring
  let w654381 : vK.valuationSubring →+* w720879 := (a.comp vK.valuationSubring.subtype).codRestrict w720879 (fun x => x.2)
  let w635820 : vK.valuationSubring →+* w489123 := (b.comp vK.valuationSubring.subtype).codRestrict w489123 (fun x => by
    show w (b x) ≤ 1
    rw [← huw]
    exact x.2)
  haveI : IsLocalHom w654381 := ⟨fun x hx => w399461 vK (v514655 u hx)⟩
  haveI : IsLocalHom w635820 := ⟨fun x hx => w399461 vK (by
    show u (a x) = 1
    rw [huw]
    exact v514655 w hx)⟩
  letI : Algebra (ResidueField vK.valuationSubring) (ResidueField w489123) := (ResidueField.map w635820).toAlgebra
  obtain ⟨f, hf1⟩ := Module.Projective.exists_dual_eq_one (ResidueField vK.valuationSubring)
    (one_ne_zero : (1 : ResidueField w489123) ≠ 0)
  have hf : ∀ r y, f.toAddMonoidHom (residue w489123 (w635820 r) * y) = residue _ r * f.toAddMonoidHom y := by
    intro r y
    simp only [LinearMap.toAddMonoidHom_coe]
    rw [← ResidueField.map_residue]
    change f (algebraMap _ _ _ * y) = _
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  let α₁ : Option (Fin n) → w720879 := fun o => o.elim (-1) fun i => ⟨α i, (hint i).1⟩
  let β₁ : Option (Fin n) → w489123 := fun o => o.elim 1 fun i => ⟨β i, (hint i).2⟩
  have hz : ∑ o ∈ Finset.univ, c (α₁ o) * ψ (β₁ o) = 0 := by
    rw [Fintype.sum_option]
    simp [α₁, β₁, hsum]
  have key := w315687 h vK w720879 w489123 w654381 w635820 (fun _ => rfl) (fun _ => rfl) (ResidueField.map w654381)
    (ResidueField.map_residue w654381) f.toAddMonoidHom hf β₁ Finset.univ α₁ hz
  rw [Fintype.sum_option] at key
  have w579418 : ∑ i : Fin n, residue w720879 (α₁ (some i)) *
      ResidueField.map w654381 (f.toAddMonoidHom (residue w489123 (β₁ (some i)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases w740289 i with hi | hi
    · rw [show α₁ (some i) = ⟨α i, (hint i).1⟩ from rfl, w862851 u hi, zero_mul]
    · rw [show β₁ (some i) = ⟨β i, (hint i).2⟩ from rfl, w862851 w hi, map_zero, map_zero, mul_zero]
  rw [w579418, add_zero] at key
  simp [α₁, β₁, hf1] at key

end w439130.w611278.Dual.w361027
