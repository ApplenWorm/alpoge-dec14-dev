import P.M26430
import P.M44677

namespace w439130.w902588.w306566

open IntermediateField Module
open scoped NNReal

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem w227137 {r s : ℕ} {e : Fin r → V} {u : Fin s → V} {c : Matrix (Fin r) (Fin s) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (a : Fin r → Ω) :
    ∑ i, a i • e i = ∑ j, (∑ i, a i * c i j) • u j := by
  simp_rw [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem w317505 {r s q : ℕ} {e : Fin r → V} {f : Fin s → V} {u : Fin q → V}
    {M : Matrix (Fin r) (Fin s) Ω} {Q : Matrix (Fin s) (Fin q) Ω}
    (hM : ∀ i, e i = ∑ j, M i j • f j) (hQ : ∀ j, f j = ∑ k, Q j k • u k) (i : Fin r) :
    e i = ∑ k, (M * Q) i k • u k := by
  rw [hM i, w227137 hQ]
  simp [Matrix.mul_apply]

theorem w367265 {r : ℕ} (e : Fin r → V) (i : Fin r) : ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • e j = e i := by
  simp [Matrix.one_apply]

theorem w533565 {r s : ℕ} {e : Fin r → V} (he : LinearIndependent Ω e)
    {A B : Matrix (Fin s) (Fin r) Ω} (h : ∀ i, ∑ j, A i j • e j = ∑ j, B i j • e j) : A = B := by
  ext i j
  have h0 := Fintype.linearIndependent_iff.mp he (fun k => A i k - B i k)
    (by simp [sub_smul, Finset.sum_sub_distrib, h i])
  exact sub_eq_zero.mp (h0 j)

theorem w535054 {r s : ℕ} {e : Fin r → V} {u : Fin s → V}
    (h : ∀ i, e i ∈ Submodule.span Ω (Set.range u)) :
    ∃ c : Matrix (Fin r) (Fin s) Ω, ∀ i, e i = ∑ j, c i j • u j := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (h i)
  exact ⟨c, fun i => (hc i).symm⟩

theorem v121621 {r : ℕ} {e f : Fin r → V} (he : LinearIndependent Ω e) {M : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i, e i = ∑ j, M i j • f j) (hf : ∀ i, f i ∈ Submodule.span Ω (Set.range e)) : M.det ≠ 0 := by
  obtain ⟨M', hM'⟩ := w535054 hf
  have h1 : M * M' = 1 := w533565 he fun i => by rw [← w317505 hM hM' i, w367265]
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

theorem w987154 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r s : ℕ} {e : Fin r → V} {u : Fin s → V}
    (hu : w430315 b ν u) {c : Matrix (Fin r) (Fin s) Ω} {d : Matrix (Fin s) (Fin r) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (hcd : c * d = 1) (hcb : ∀ i j, b (c i j) ≤ 1)
    (hdb : ∀ i j, b (d i j) ≤ 1) : w430315 b ν e := by
  intro a
  rw [w227137 hc a, hu]
  apply le_antisymm
  · refine Finset.sup_le fun j _ => b.map_sum_le fun i _ => ?_
    rw [map_mul]
    calc b (a i) * b (c i j) ≤ b (a i) * 1 := by gcongr; exact hcb i j
      _ = b (a i) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  · refine Finset.sup_le fun k _ => ?_
    have hk : a k = ∑ j, (∑ i, a i * c i j) * d j k := by
      have h1 : ∑ j, (∑ i, a i * c i j) * d j k = ∑ i, a i * (c * d) i k := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [h1, hcd]
      simp [Matrix.one_apply]
    rw [hk]
    refine b.map_sum_le fun j _ => ?_
    rw [map_mul]
    calc b (∑ i, a i * c i j) * b (d j k) ≤ b (∑ i, a i * c i j) * 1 := by gcongr; exact hdb j k
      _ = b (∑ i, a i * c i j) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun j => b (∑ i, a i * c i j)) (Finset.mem_univ j)

end Local

section w854257

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem w741243 (x : Ω) : w181039 (L := L) (t := t) fun b => b.1 x ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, fun b _ => by simp [hx]⟩
  · exact ⟨x, hx, fun _ hb => hb.le⟩

theorem w581092 (hB : ∀ p q : w267866 L t → Prop, w181039 p → w181039 q → w181039 fun b => p b ∧ q b)
    {ι : Type} [Fintype ι] (p : ι → w267866 L t → Prop) (h : ∀ i, w181039 (p i)) :
    w181039 fun b => ∀ i, p i b := by
  classical
  have key : ∀ s : Finset ι, w181039 fun b => ∀ i ∈ s, p i b := by
    intro s
    refine Finset.induction_on s ⟨1, one_ne_zero, fun _ _ i hi => by simp at hi⟩ fun a s _ ih => ?_
    obtain ⟨x, hx, hp⟩ := hB _ _ (h a) ih
    refine ⟨x, hx, fun b hb i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hp b hb).1
    · exact (hp b hb).2 i hi
  obtain ⟨x, hx, hp⟩ := key Finset.univ
  exact ⟨x, hx, fun b hb i => hp b hb i (Finset.mem_univ i)⟩

theorem w958554 {N : v752461 L t} {ν : w267866 L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (hr : v801307 N ν e) (γ : Ω ≃ₐ[N.1] Ω) {b b' : w267866 L t} (hm : b.w492574 γ b') :
    w907786 Ω (ν b') e = w907786 Ω (ν b) e := by
  let σ : Matrix.SpecialLinearGroup (Fin r) Ω ≃ Matrix.SpecialLinearGroup (Fin r) Ω :=
    { toFun := Matrix.SpecialLinearGroup.map (γ.toRingEquiv : Ω →+* Ω)
      invFun := Matrix.SpecialLinearGroup.map (γ.symm.toRingEquiv : Ω →+* Ω)
      left_inv := fun g => by ext; simp
      right_inv := fun g => by ext; simp }
  let F : Matrix.SpecialLinearGroup (Fin r) Ω → ℝ≥0 := fun g => ∏ i, ν b (∑ j, g.1 i j • e j)
  calc w907786 Ω (ν b') e = ⨅ g, F (σ g) := by
        unfold w907786
        congr 1
        funext g
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hr γ b b' hm (fun j => g.1 i j)]
        rfl
    _ = w907786 Ω (ν b) e := σ.iInf_comp

theorem w631169 {N N' : v752461 L t} (hle : N.1 ≤ N'.1) {ν : w267866 L t → V → ℝ≥0} {r s : ℕ}
    {e : Fin r → V} {u : Fin s → V} (hu : v801307 N ν u) {c : Matrix (Fin r) (Fin s) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (w133564 : ∀ i j, c i j ∈ N'.1) : v801307 N' ν e := by
  intro γ b b' hm a
  let γ₀ : Ω ≃ₐ[N.1] Ω := { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, hle x.2⟩ }
  have hfix : ∀ i j, γ (c i j) = c i j := fun i j => γ.commutes ⟨c i j, w133564 i j⟩
  rw [w227137 hc, w227137 hc, hu γ₀ b b' hm]
  congr 2
  funext j
  congr 1
  show γ (∑ i, a i * c i j) = _
  simp [map_sum, map_mul, hfix]

theorem w950651 (hN : ∀ b : Valuation Ω ℝ≥0, w241710 Ω V V b) (hM : w476863 L t)
    {ν : w267866 L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V} (hA : w092911 ν (.span Ω (Set.range e)))
    (he : LinearIndependent Ω e) :
    (∃ N, v801307 N ν e) ∧ (w181039 fun b => w430315 b.1 (ν b) e) ∧ v114827 fun b => w553964 (w907786 Ω (ν b) e) := by
  classical
  obtain ⟨-, N, s, u, hs, hr, ha⟩ := hA
  obtain ⟨c, hc⟩ := w535054 (u := u) fun i => by rw [hs]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨d, hd⟩ := w535054 (u := e) fun j => by rw [← hs]; exact Submodule.subset_span ⟨j, rfl⟩
  have hcd : c * d = 1 := w533565 he fun i => by rw [← w317505 hc hd i, w367265]
  obtain ⟨N', hle, w660186, -⟩ := hM.level N (Finset.univ.image fun p : Fin r × Fin s => c p.1 p.2)
  have w133564 : ∀ i j, c i j ∈ N'.1 := fun i j => w660186 _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hR : v801307 N' ν e := w631169 hle hr hc w133564
  have w041700 : w181039 fun b => w430315 b.1 (ν b) e := by
    have h1 := w581092 hM.both (fun p : Fin r × Fin s => fun b => b.1 (c p.1 p.2) ≤ 1)
      fun p => w741243 _
    have h2 := w581092 hM.both (fun p : Fin s × Fin r => fun b => b.1 (d p.1 p.2) ≤ 1)
      fun p => w741243 _
    obtain ⟨x, hx, hp⟩ := hM.both _ _ ha (hM.both _ _ h1 h2)
    refine ⟨x, hx, fun b hb => ?_⟩
    obtain ⟨hu, hc1, w110546⟩ := hp b hb
    exact w987154 hu hc hcd (fun i j => hc1 (i, j)) fun i j => w110546 (i, j)
  refine ⟨⟨N', hR⟩, w041700, ⟨N', fun b b' w789555 => ?_⟩, ?_⟩
  · obtain ⟨γ, hm⟩ := hM.conj N' b b' w789555
    show w553964 (w907786 Ω (ν b) e) = w553964 (w907786 Ω (ν b') e)
    rw [w958554 hR γ hm]
  · obtain ⟨x, hx, hp⟩ := w041700
    refine ⟨x, hx, fun b hb => ?_⟩
    show w553964 (w907786 Ω (ν b) e) = 0
    have h1 := (hN b.1).w267048 (ν b) r e 1 (hp b hb)
    rw [show (fun i => ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • e j) = e from funext (w367265 e)] at h1
    rw [h1, Matrix.det_one, map_one, w094607]

theorem w150251 (hN : ∀ b : Valuation Ω ℝ≥0, w241710 Ω V V b) {ν : w267866 L t → V → ℝ≥0}
    {W : Submodule Ω V} (hl : ∀ b : w267866 L t, v885827 b.1 (ν b) W) {r s : ℕ} {e : Fin r → V} {f : Fin s → V}
    (he : LinearIndependent Ω e) (hf : LinearIndependent Ω f) (w671154 : Submodule.span Ω (Set.range e) = W)
    (w827350 : Submodule.span Ω (Set.range f) = W) :
    ∃ x : Ω, x ≠ 0 ∧ ∀ b : w267866 L t, w553964 (w907786 Ω (ν b) e) = w553964 (b.1 x) + w553964 (w907786 Ω (ν b) f) := by
  have hrs : s = r := by
    have h1 := finrank_span_eq_card he
    have h2 := finrank_span_eq_card hf
    rw [w671154] at h1
    rw [w827350] at h2
    simpa using h2.symm.trans h1
  subst hrs
  have hfe : ∀ i, f i ∈ Submodule.span Ω (Set.range e) := fun i => by
    rw [w671154, ← w827350]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨M, hM⟩ := w535054 (u := f) fun i => by rw [w827350, ← w671154]; exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨M.det, v121621 he hM hfe, fun b => ?_⟩
  obtain ⟨q, u, w905690, hu⟩ := hl b
  have hq : q = s := by
    have h1 := finrank_span_eq_card hf
    rw [w827350, v885827.v596929 hu w905690] at h1
    simpa using h1
  subst hq
  obtain ⟨Q, hQ⟩ := w535054 (u := u) fun i => by rw [w905690, ← w827350]; exact Submodule.subset_span ⟨i, rfl⟩
  have w307765 : Q.det ≠ 0 := v121621 hf hQ fun i => by
    rw [w827350, ← w905690]; exact Submodule.subset_span ⟨i, rfl⟩
  have h1 := (hN b.1).w267048 (ν b) _ u (M * Q) hu
  have h2 := (hN b.1).w267048 (ν b) _ u Q hu
  rw [← funext (w317505 hM hQ)] at h1
  rw [← funext hQ] at h2
  rw [h1, h2, Matrix.det_mul, map_mul, w309752 ((b.1.ne_zero_iff).mpr (v121621 he hM hfe))
    ((b.1.ne_zero_iff).mpr w307765)]

end w854257

end w439130.w902588.w306566

namespace w439130.w902588

open Module
open scoped NNReal

theorem w102325 : w419349 := by
  intro hN hM _ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν r e hA he
  have w788802 : ∀ b : Valuation Ω ℝ≥0, w241710 Ω V V b := hN Ω V V
  have hML := hM L Ω t hb
  have hfin : FiniteDimensional Ω (Submodule.span Ω (Set.range e)) :=
    FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, w217862⟩ := w621096 (Submodule.span Ω (Set.range e))
  obtain ⟨w924505, w241061, w634621⟩ := w306566.w950651 w788802 hML hA he
  obtain ⟨-, -, w430589⟩ := w306566.w950651 w788802 hML (w217862 ▸ hA) hi
  obtain ⟨x, hx, hxe⟩ := w306566.w150251 w788802 hA.1 he hi rfl w217862
  have hp := hML.product x hx
  have w990265 : (fun b => w553964 (w907786 Ω (ν b) e)) =
      (fun b : w267866 L t => w553964 (b.1 x)) + fun b => w553964 (w907786 Ω (ν b) (v929462 (Submodule.span Ω (Set.range e)))) :=
    funext hxe
  refine ⟨w634621, ?_, w924505, w241061⟩
  unfold w180682
  rw [w990265, hML.w327158.add _ _ hp.1 w430589, hp.2, zero_add]

end w439130.w902588
