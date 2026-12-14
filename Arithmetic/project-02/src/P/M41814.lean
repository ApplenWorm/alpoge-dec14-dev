import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w045816

open Submodule

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

theorem w738408 {V : ValuationSubring K} {S : Set W} {a : K} (ha : a ∈ V) {u : W}
    (hu : u ∈ span V S) : a • u ∈ span V S :=
  Submodule.smul_mem _ (⟨a, ha⟩ : V) hu

theorem w715700 {V : ValuationSubring K} {S : Set W} {u : W} (hu : u ∈ span V S) :
    u ∈ span K S :=
  Submodule.span_le_restrictScalars V K S hu

theorem w532121 {V : ValuationSubring K} {e : Finset W} {f : W → K}
    (hf : ∀ j ∈ e, f j ∈ V) : ∑ j ∈ e, f j • j ∈ span V (e : Set W) :=
  Submodule.sum_mem _ fun j hj => w738408 (hf j hj) (subset_span hj)

theorem w408226 {V : ValuationSubring K} {e : Finset W} (he : LinearIndepOn K id (e : Set W))
    (x : W → K) {u : W} (hx : u = ∑ j ∈ e, x j • j) (hu : u ∈ span V (e : Set W)) :
    ∀ j ∈ e, x j ∈ V := by
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hu
  have hf' : ∑ j ∈ e, (f j : K) • j = u := hf
  intro j hj
  have h0 := linearIndepOn_finset_iff.mp he (fun j => x j - (f j : K)) (by
    simp only [id, sub_smul, Finset.sum_sub_distrib]
    rw [← hx, hf', sub_self]) j hj
  have : x j = f j := sub_eq_zero.mp h0
  rw [this]
  exact (f j).2

theorem v059528 (V : ValuationSubring K) (G : Finset W) :
    ∃ e ⊆ G, LinearIndepOn K id (e : Set W) ∧ ∀ g ∈ G, g ∈ span V (e : Set W) := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨∅, subset_refl _, by simp, by simp⟩
  | insert g G hg ih =>
    obtain ⟨e, heG, he, w415612⟩ := ih
    by_cases h1 : g ∈ span V (e : Set W)
    · refine ⟨e, heG.trans (Finset.subset_insert _ _), he, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      exacts [h1, w415612 x hx]
    by_cases h2 : g ∈ span K (e : Set W)
    · obtain ⟨l, -, hl⟩ := Submodule.mem_span_finset.mp h2
      have w373821 : ∃ j ∈ e, l j ∉ V := by
        by_contra hc
        simp only [not_exists, not_and, not_not] at hc
        exact h1 (hl ▸ w532121 hc)
      obtain ⟨w630743, hj1, w789547⟩ := w373821
      obtain ⟨w271445, hj0, hmax⟩ := e.exists_max_image (fun j => V.valuation (l j)) ⟨w630743, hj1⟩
      have w308160 : l w271445 ∉ V := by
        intro h
        apply w789547
        rw [← V.valuation_le_one_iff] at h ⊢
        exact (hmax w630743 hj1).trans h
      have w713276 : l w271445 ≠ 0 := fun h => w308160 (h ▸ V.zero_mem)
      have hinv : (l w271445)⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left w308160
      have w961853 : V.valuation (l w271445) ≠ 0 := by simpa using w713276
      have w853608 : w271445 ∈ span V ((insert g (e.erase w271445) : Finset W) : Set W) := by
        have hsplit : g = l w271445 • w271445 + ∑ j ∈ e.erase w271445, l j • j := by
          rw [← hl]
          exact (Finset.add_sum_erase e (fun j => l j • j) hj0).symm
        have w532014 : w271445 = (l w271445)⁻¹ • g - ∑ j ∈ e.erase w271445, ((l w271445)⁻¹ * l j) • j := by
          rw [hsplit, smul_add, smul_smul, inv_mul_cancel₀ w713276, one_smul, Finset.smul_sum]
          simp [smul_smul]
        have hmem : (l w271445)⁻¹ • g - ∑ j ∈ e.erase w271445, ((l w271445)⁻¹ * l j) • j ∈
            span V ((insert g (e.erase w271445) : Finset W) : Set W) := by
          refine Submodule.sub_mem _ (w738408 hinv (subset_span (by simp)))
            (Submodule.sum_mem _ fun j hj => w738408 ?_ (subset_span ?_))
          · rw [← V.valuation_le_one_iff, map_mul, map_inv₀]
            exact (inv_mul_le_one₀ (zero_lt_iff.mpr w961853)).mpr
              (hmax j (Finset.mem_of_mem_erase hj))
          · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)
        rwa [← w532014] at hmem
      have w820018 : ∀ j ∈ e, j ∈ span V ((insert g (e.erase w271445) : Finset W) : Set W) := by
        intro j hj
        by_cases hj' : j = w271445
        · rw [hj']
          exact w853608
        · exact subset_span (by simp [hj', hj])
      refine ⟨insert g (e.erase w271445),
        Finset.insert_subset_insert _ ((Finset.erase_subset _ _).trans heG), ?_, ?_⟩
      · have hind : LinearIndepOn K id ((e.erase w271445 : Finset W) : Set W) :=
          he.mono (by simp [Finset.coe_erase])
        rw [Finset.coe_insert]
        refine hind.insert ?_
        simp only [id, Set.image_id']
        intro w659148
        apply he.notMem_span hj0
        have hsub : ((insert g (e.erase w271445) : Finset W) : Set W) ⊆
            span K ((e.erase w271445 : Finset W) : Set W) := by
          rw [Finset.coe_insert]
          exact Set.insert_subset w659148 subset_span
        have := Submodule.span_le.mpr hsub (w715700 w853608)
        simpa [Finset.coe_erase] using this
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact subset_span (by simp)
        · exact Submodule.span_le.mpr w820018 (w415612 x hx)
    · refine ⟨insert g e, Finset.insert_subset_insert _ heG, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact he.insert (by simpa using h2)
      · intro x hx
        have hmono : span V (e : Set W) ≤ span V ((insert g e : Finset W) : Set W) :=
          Submodule.span_mono (by simp [Set.subset_insert])
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact subset_span (by simp)
        · exact hmono (w415612 x hx)

variable {Ω : Type} [Field Ω] [Algebra Ω K]

variable (Ω) in
theorem w658870 (Y : Set K) (r : K) (hr : r ∈ Algebra.adjoin Ω Y) :
    ∃ A : Finset Ω, ∀ V : ValuationSubring K, Y ⊆ V → ∀ c ∈ V,
      (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → c * r ∈ V := by
  classical
  have h : r ∈ Subalgebra.toSubmodule (Algebra.adjoin Ω Y) := hr
  rw [Algebra.adjoin_eq_span] at h
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h
  refine ⟨Finset.univ.image f, fun V hY c hc hA => ?_⟩
  have w005232 : Submonoid.closure Y ≤ V.toSubring.toSubmonoid := Submonoid.closure_le.mpr hY
  rw [← hfg, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, ← mul_assoc]
  exact mul_mem (hA _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) (w005232 (g i).2)

theorem w836529 (V : ValuationSubring K) (R : Subring K) (p : Polynomial R) (hp : p.Monic)
    (x c : K) (hpx : Polynomial.aeval x p = 0) (hc : c ∈ V)
    (w639332 : ∀ i, c * (p.coeff i : K) ∈ V) : c * x ∈ V := by
  classical
  set q := p.map (algebraMap R K) with w072005
  have hq : q.Monic := hp.map _
  have w255491 : Polynomial.eval₂ (RingHom.id K) x q = 0 := by
    rw [w072005, Polynomial.eval₂_map]
    simpa [Polynomial.aeval_def] using hpx
  have h0 := Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id K) (s := c) w255491
  set Q := q.scaleRoots c with w880091
  have hQ : Q.Monic := (Polynomial.monic_scaleRoots_iff c).mpr hq
  have w656565 : (Q.coeffs : Set K) ⊆ V.toSubring := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hz
    show Q.coeff i ∈ V
    rw [w880091, Polynomial.coeff_scaleRoots]
    by_cases hi : i < q.natDegree
    · obtain ⟨k, hk⟩ : ∃ k, q.natDegree - i = k + 1 := ⟨q.natDegree - i - 1, by omega⟩
      rw [hk, pow_succ, w072005, Polynomial.coeff_map]
      have := mul_mem (w639332 i) (pow_mem hc k)
      convert this using 1
      show ((p.coeff i : R) : K) * (c ^ k * c) = c * (p.coeff i : K) * c ^ k
      ring
    · rw [Nat.sub_eq_zero_of_le (not_lt.mp hi), pow_zero, mul_one]
      rcases (not_lt.mp hi).eq_or_lt with h | h
      · rw [← h, hq.coeff_natDegree]
        exact V.one_mem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
        exact V.zero_mem
  have hint : IsIntegral V.toSubring (c * x) := by
    refine ⟨Q.toSubring _ w656565, (Polynomial.monic_toSubring _ _ _).mpr hQ, ?_⟩
    rw [← Polynomial.map_toSubring Q V.toSubring w656565, Polynomial.eval₂_map] at h0
    exact h0
  have w005232 : IsIntegrallyClosedIn V.toSubring K := inferInstanceAs (IsIntegrallyClosedIn V K)
  exact Subring.isIntegrallyClosedIn_iff.mp w005232 hint

variable (Ω) in
theorem v233583 (G e : Finset W) (w : W) (heG : e ⊆ G) (he : LinearIndepOn K id (e : Set W))
    (w415612 : ∀ g ∈ G, g ∈ span K (e : Set W))
    (hw : ∀ V : ValuationSubring K, (∀ a, algebraMap Ω K a ∈ V) → w ∈ w502884 G V) :
    ∃ A : Finset Ω, ∀ (V : ValuationSubring K) (c : K), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → (∀ g ∈ G, g ∈ span V (e : Set W)) →
        c • w ∈ w502884 G V := by
  classical
  have hy : ∀ g, ∃ y : W → K, g ∈ G → ∑ j ∈ e, y j • j = g := fun g => by
    by_cases hg : g ∈ G
    · obtain ⟨y, -, hy⟩ := Submodule.mem_span_finset.mp (w415612 g hg)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => (hg h).elim⟩
  choose y hy using hy
  have hwK : w ∈ span K (e : Set W) := by
    have h1 : w ∈ span K (G : Set W) := w715700 (hw ⊤ fun _ => trivial)
    exact Submodule.span_le.mpr (fun g hg => w415612 g hg) h1
  obtain ⟨x, -, hx⟩ := Submodule.mem_span_finset.mp hwK
  set Y : Finset K := G.biUnion fun g => e.image (y g) with w850221
  set s : Set K := Set.range (algebraMap Ω K) ∪ (Y : Set K) with w039754
  have w245214 : ∀ V : ValuationSubring K, (∀ g ∈ G, g ∈ span V (e : Set W)) → (Y : Set K) ⊆ V := by
    intro V hV z hz
    simp only [w850221, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨g, hg, j, hj, rfl⟩ := hz
    exact w408226 he (y g) (hy g hg).symm (hV g hg) j hj
  have hint : ∀ j ∈ e, IsIntegral (Subring.closure s) (x j) := by
    intro j hj
    have hmem : x j ∈ (⨅ V : {V : ValuationSubring K // s ⊆ V.toSubring}, V.1.toSubring) := by
      rw [Subring.mem_iInf]
      rintro ⟨V, hV⟩
      have w976298 : ∀ a, algebraMap Ω K a ∈ V := fun a => hV (Or.inl ⟨a, rfl⟩)
      have hG : ∀ g ∈ G, g ∈ span V (e : Set W) := by
        intro g hg
        rw [← hy g hg]
        refine w532121 fun j hj => hV (Or.inr ?_)
        simp only [w850221, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image]
        exact ⟨g, hg, j, hj, rfl⟩
      have hwV : w ∈ span V (e : Set W) := Submodule.span_le.mpr (fun g hg => hG g hg) (hw V w976298)
      exact w408226 he x hx.symm hwV j hj
    rw [iInf_valuationSubring_superset] at hmem
    exact hmem
  have hp : ∀ j, ∃ p : Polynomial (Subring.closure s), j ∈ e →
      p.Monic ∧ Polynomial.aeval (x j) p = 0 := fun j => by
    by_cases hj : j ∈ e
    · obtain ⟨p, hm, hpx⟩ := hint j hj
      exact ⟨p, fun _ => ⟨hm, by rw [Polynomial.aeval_def]; exact hpx⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose p hp using hp
  have w956423 : ∀ r : K, ∃ A : Finset Ω, r ∈ Subring.closure s → ∀ V : ValuationSubring K,
      (Y : Set K) ⊆ V → ∀ c ∈ V, (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → c * r ∈ V := by
    intro r
    by_cases hr : r ∈ Subring.closure s
    · have hr' : r ∈ Algebra.adjoin Ω (Y : Set K) := by
        rw [Algebra.mem_adjoin_iff]
        exact hr
      obtain ⟨A, hA⟩ := w658870 Ω _ r hr'
      exact ⟨A, fun _ => hA⟩
    · exact ⟨∅, fun h => (hr h).elim⟩
  choose Af w004698 using w956423
  refine ⟨e.biUnion fun j => (p j).support.biUnion fun i => Af ((p j).coeff i : K), ?_⟩
  intro V c hc w970366 w148780
  have hY := w245214 V w148780
  have hcx : ∀ j ∈ e, c * x j ∈ V := by
    intro j hj
    obtain ⟨hm, hpx⟩ := hp j hj
    refine w836529 V _ (p j) hm (x j) c hpx hc fun i => ?_
    by_cases hi : i ∈ (p j).support
    · exact w004698 _ ((p j).coeff i).2 V hY c hc fun a ha =>
        w970366 a (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr ⟨i, hi, ha⟩⟩)
    · rw [Polynomial.notMem_support_iff.mp hi]
      simp
  have hsum : ∑ j ∈ e, (c * x j) • j ∈ span V (e : Set W) := w532121 hcx
  rw [← hx, Finset.smul_sum]
  simp_rw [smul_smul]
  exact Submodule.span_mono (Finset.coe_subset.mpr heG) hsum

end w045816

theorem w045816 : w933725 := by
  intro Ω K W _ _ _ _ _ G w hw
  classical
  have hA : ∀ e : Finset W, ∃ A : Finset Ω, e ⊆ G → LinearIndepOn K id (e : Set W) →
      (∀ g ∈ G, g ∈ Submodule.span K (e : Set W)) → ∀ (V : ValuationSubring K) (c : K), c ∈ V →
        (∀ a ∈ A, c * algebraMap Ω K a ∈ V) →
          (∀ g ∈ G, g ∈ Submodule.span V (e : Set W)) → c • w ∈ w502884 G V := by
    intro e
    by_cases h : e ⊆ G ∧ LinearIndepOn K id (e : Set W) ∧
        ∀ g ∈ G, g ∈ Submodule.span K (e : Set W)
    · obtain ⟨A, hA⟩ := w045816.v233583 Ω G e w h.1 h.2.1 h.2.2 hw
      exact ⟨A, fun _ _ _ => hA⟩
    · exact ⟨∅, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose Af w004698 using hA
  refine ⟨G.powerset.biUnion Af, fun V c hc w970366 => ?_⟩
  obtain ⟨e, heG, he, w415612⟩ := w045816.v059528 V G
  exact w004698 e heG he (fun g hg => w045816.w715700 (w415612 g hg)) V c hc
    (fun a ha => w970366 a (Finset.mem_biUnion.mpr ⟨e, Finset.mem_powerset.mpr heG, ha⟩)) w415612

end w439130.w893729.v084879
