import P.M09808
import P.M50120

noncomputable section

namespace w439130.w902588.Pair.w913636

open Module IntermediateField w439130.w902588
open scoped NNReal Classical

section w515102

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w717094 (σ : Ω ≃ₐ[L⟮t⟯] Ω) (x : Ω) (hx : x ∈ L⟮t⟯) : σ x = x :=
  σ.commutes (⟨x, hx⟩ : L⟮t⟯)

def w734918 (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : w267866 L t) : w267866 L t :=
  ⟨b.1.comap (σ : Ω →+* Ω), fun a ha => by
      have h := b.2.1 a ha
      simpa [w717094 σ _ (IntermediateField.algebraMap_mem _ a)] using h, by
      have ht : σ t = t := w717094 σ t (mem_adjoin_simple_self L t)
      have h := b.2.2
      simpa [ht, w717094 σ _ (IntermediateField.algebraMap_mem _ _)] using h⟩

theorem w449176 (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b b' : w267866 L t) (h : b.w492574 σ b') : w734918 σ b = b' :=
  Subtype.ext (Valuation.ext fun a => (h a).symm)

theorem w110073 (N : v752461 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : w267866 L t) : 0 ≤ w824133 N σ b := by
  unfold w824133 w267866.v791575
  split_ifs
  · exact Real.sInf_nonneg fun x hx => hx.1.le
  · exact le_rfl

theorem w754250 (hB : v696127 L t) (N : v752461 L t) (x : Ω)
    (h : ∀ γ : Ω ≃ₐ[N.1] Ω, γ x = x) : x ∈ N.1 := by
  have := hB.char
  have := hB.closed
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have : CharZero N.1 := (algebraMap N.1 Ω).charZero
  have : Algebra.IsAlgebraic N.1 Ω := ⟨fun x => (hB.alg.isAlgebraic x).tower_top N.1⟩
  have : Normal N.1 Ω := normal_iff.mpr fun x =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, IsAlgClosed.splits _⟩
  have : IsGalois N.1 Ω := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hx := (InfiniteGalois.mem_bot_iff_fixed x).mpr h
  rw [IntermediateField.mem_bot] at hx
  obtain ⟨y, rfl⟩ := hx
  exact y.2

end w515102


section w889322

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}
  (C : v861911 L F t)

theorem w105036 (γ : Ω ≃ₐ[C.N.1] Ω) (c : Ω) (v : F) : C.ρ γ (c • v) = γ c • C.ρ γ v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.w144029]

theorem w208015 {r : ℕ} (γ : Ω ≃ₐ[C.N.1] Ω) (a : Fin r → Ω) (e : Fin r → F) :
    C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • C.ρ γ (e i) := by
  rw [map_sum]
  simp only [w105036]

theorem w561793 {r : ℕ} (N : v752461 L t) (e : Fin r → F) {q : F} (hq : q ∈ v343061 N e) :
    q ∈ Submodule.span Ω (Set.range e) := by
  obtain ⟨g, -, rfl⟩ := hq
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem w646710 {r : ℕ} (e : Fin r → F) (he : ∀ γ i, C.ρ γ (e i) = e i) {q : F} (hq : q ∈ v343061 C.N e)
    (γ : Ω ≃ₐ[C.N.1] Ω) : C.ρ γ q = q := by
  obtain ⟨g, hg, rfl⟩ := hq
  rw [w208015]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgi : γ (g i) = g i := γ.commutes ⟨g i, hg i⟩
  rw [he, hgi]

theorem w014646 (hB : v696127 L t) {r : ℕ} (e : Fin r → F) (hli : LinearIndependent Ω e)
    (he : ∀ γ i, C.ρ γ (e i) = e i) (q : F) :
    q ∈ v343061 C.N e ↔ q ∈ Submodule.span Ω (Set.range e) ∧ ∀ γ, C.ρ γ q = q := by
  refine ⟨fun hq => ⟨w561793 C.N e hq, w646710 C e he hq⟩, fun ⟨hq, hfix⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hq
  refine ⟨a, fun i => w754250 hB C.N (a i) fun γ => ?_, rfl⟩
  have h := hfix γ
  rw [w208015] at h
  simp only [he] at h
  have h0 := Fintype.linearIndependent_iff.mp hli (fun i => γ (a i) - a i)
    (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (h0 i)

theorem v808235 [w030724 Ω F] (hL : w325526) (X : Frame Ω F) {m m' : ℤ} {x y : F} (hx : x ∈ X.R m 0)
    (hy : y ∈ X.R m' 0) : x * y ∈ X.R (m + m') 0 := by
  unfold Frame.R at *
  rw [hL.w335429] at *
  intro P
  have h := P.w058150 hL.w633397 (hx P) (hy P)
  convert h using 1
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, add_mul]
  ring

variable {F' : Type} [Field F'] [Algebra Ω F'] (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F')

theorem w361921 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) (c : Ω) (v : F) :
    j (c • v) = σ c • j v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj]

theorem w327323 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {r : ℕ} (e : Fin r → F)
    {v : F} (w573381 : v ∈ Submodule.span Ω (Set.range e)) : j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp w573381
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [w361921 σ j hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem w888774 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {r : ℕ} (e : Fin r → F)
    {w : F'} (hw : w ∈ Submodule.span Ω (Set.range (j ∘ e))) : j.symm w ∈ Submodule.span Ω (Set.range e) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hw
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : a i • (j ∘ e) i = j (σ.symm (a i) • e i) := by
    rw [w361921 σ j hj, AlgEquiv.apply_symm_apply, Function.comp_apply]
  rw [h, RingEquiv.symm_apply_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def w955102 (n : ℤ) (b : w267866 L t) (q : F') : ℝ≥0 := C.hat n (w734918 σ b) (j.symm q)

theorem w134770 [w030724 Ω F] (w629235 : w277282) (hB : v696127 L t) (hg : 2 ≤ w236986 Ω F) {n : ℤ} (hn : 2 ≤ n) {q : F}
    (hq : q ∈ C.X.R n 0) (γ : Ω ≃ₐ[C.N.1] Ω) (b b' : w267866 L t) (h : b.w492574 γ b') :
    C.hat n b' q = C.hat n b (C.ρ γ q) := by
  obtain ⟨r, e, hs, hli, hinv, -, w775088⟩ := (w629235 L Ω F t hB hg C n hn).2.2.1
  rw [← hs] at hq
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hq
  rw [w775088 γ b b' h a, w208015]
  simp only [hinv]

theorem w312974 [w030724 Ω F] (hA : w900823) (w629235 : w277282) (hB : v696127 L t) (hg : 2 ≤ w236986 Ω F)
    (w248070 : ∃ c ∈ C.N.1, σ c ≠ c) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {n : ℤ}
    (hn : 2 ≤ n) {r : ℕ} (e : Fin r → F) (hli : LinearIndependent Ω e) (hR : ∀ i, e i ∈ C.X.R n 0)
    (hinv : ∀ γ i, C.ρ γ (e i) = e i) :
    w905897 C.N σ j.toAddEquiv (C.hat n) (w955102 C σ j n) e where
  w727026 := w248070
  w144029 c v := w361921 σ j hj c v
  conj b b' h v := by
    show C.hat n (w734918 σ b) (j.symm (j v)) = _
    rw [w449176 σ b b' h, RingEquiv.symm_apply_apply]
  ind := hli
  w246212 := (hA.degree L Ω t hB F F F).sub _ _ _ (w629235 L Ω F t hB hg C n hn).2.1
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR))
  w129731 γ b b' h a := by
    have hq : ∑ i, a i • e i ∈ C.X.R n 0 :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hR i)
    rw [w134770 C w629235 hB hg hn hq γ b b' h, w208015]
    simp only [hinv]
  value b v w573381 := ((w629235 L Ω F t hB hg C n hn).2.2.2.1 b v
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR) (w561793 C.N e w573381))).2
    (w646710 C e hinv w573381)

end w889322

section Agree

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}
  (C : v861911 L F t) {F' : Type} [Field F'] [Algebra Ω F'] (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F')

theorem w472508 (w u v : ℝ≥0) (ε : ℝ) (h : w ≤ u * v) (hu : u ≤ 1) (w573381 : v ≤ 1)
    (hε : (u : ℝ) ≤ ε ∨ (v : ℝ) ≤ ε) : (w : ℝ) ≤ ε := by
  have hw : (w : ℝ) ≤ u * v := by exact_mod_cast h
  have hu' : (u : ℝ) ≤ 1 := by exact_mod_cast hu
  have hv' : (v : ℝ) ≤ 1 := by exact_mod_cast w573381
  have hu0 := u.2
  have w961853 := v.2
  rcases hε with h1 | h1
  · nlinarith
  · nlinarith

theorem w048186 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ} {r : ℕ}
    (e : Fin r → F) (hR : ∀ i, e i ∈ C.X.R m 0) (b : w267866 L t) {p : F × F'}
    (hp : p ∈ v772921 C.N σ j.toAddEquiv (C.hat m) (w955102 C σ j m) e b) :
    p.1 ∈ C.X.R m 0 ∧ j.symm p.2 ∈ C.X.R m 0 ∧ C.hat m b p.1 ≤ 1 ∧ w955102 C σ j m b p.2 ≤ 1 ∧
      ((p.1 ∈ v343061 C.N e ∧ p.2 = j p.1) ∨
        ((C.hat m b p.1 : ℝ) ≤ Real.exp (-w824133 C.N σ b) ∧
          (w955102 C σ j m b p.2 : ℝ) ≤ Real.exp (-w824133 C.N σ b))) := by
  have w217862 : Submodule.span Ω (Set.range e) ≤ C.X.R m 0 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  have hε : Real.exp (-w824133 C.N σ b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (w110073 C.N σ b))
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · have h2' : p.2 = j p.1 := h2
    refine ⟨w217862 (w561793 C.N e h1), ?_, h3, h4, Or.inl ⟨h1, h2'⟩⟩
    rw [h2', RingEquiv.symm_apply_apply]
    exact w217862 (w561793 C.N e h1)
  · have ha : (C.hat m b p.1 : ℝ) ≤ Real.exp (-w824133 C.N σ b) :=
      le_trans (by exact_mod_cast le_sup_left) h3
    have hb : (w955102 C σ j m b p.2 : ℝ) ≤ Real.exp (-w824133 C.N σ b) :=
      le_trans (by exact_mod_cast le_sup_right) h3
    refine ⟨w217862 h1, w217862 (w888774 σ j hj e h2), ?_, ?_, Or.inr ⟨ha, hb⟩⟩
    · exact_mod_cast ha.trans hε
    · exact_mod_cast hb.trans hε

theorem w572390 [w030724 Ω F] (hL : w325526) (w629235 : w277282) (hB : v696127 L t) (hg : 2 ≤ w236986 Ω F)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m m' : ℤ} (hm : 2 ≤ m) (hm' : 2 ≤ m')
    {r r' r'' : ℕ} (e : Fin r → F) (e' : Fin r' → F) (e'' : Fin r'' → F) (hR : ∀ i, e i ∈ C.X.R m 0)
    (hR' : ∀ i, e' i ∈ C.X.R m' 0) (hinv : ∀ γ i, C.ρ γ (e i) = e i)
    (hinv' : ∀ γ i, C.ρ γ (e' i) = e' i) (w732685 : LinearIndependent Ω e'')
    (hs'' : Submodule.span Ω (Set.range e'') = C.X.R (m + m') 0) (w143529 : ∀ γ i, C.ρ γ (e'' i) = e'' i)
    (b : w267866 L t) {p p' : F × F'}
    (hp : p ∈ v772921 C.N σ j.toAddEquiv (C.hat m) (w955102 C σ j m) e b)
    (hp' : p' ∈ v772921 C.N σ j.toAddEquiv (C.hat m') (w955102 C σ j m') e' b) :
    p * p' ∈ v772921 C.N σ j.toAddEquiv (C.hat (m + m')) (w955102 C σ j (m + m')) e'' b := by
  obtain ⟨x1, w838305, w862646, w023185, w330657⟩ := w048186 C σ j hj e hR b hp
  obtain ⟨w223984, y2, w501625, w822701, w372155⟩ := w048186 C σ j hj e' hR' b hp'
  have hmul := (w629235 L Ω F t hB hg C m hm).2.2.2.2 m' hm'
  have hx := (hmul b p.1 x1 p'.1 w223984).2
  have hy := (hmul (w734918 σ b) (j.symm p.2) w838305 (j.symm p'.2) y2).2
  have hx' : C.hat (m + m') b (p * p').1 ≤ C.hat m b p.1 * C.hat m' b p'.1 := hx
  have hy' : w955102 C σ j (m + m') b (p * p').2 ≤ w955102 C σ j m b p.2 * w955102 C σ j m' b p'.2 := by
    show C.hat (m + m') (w734918 σ b) (j.symm (p.2 * p'.2)) ≤ _
    rw [map_mul]
    exact hy
  have hR1 : (p * p').1 ∈ C.X.R (m + m') 0 := v808235 hL C.X x1 w223984
  have w043364 : j.symm (p * p').2 ∈ C.X.R (m + m') 0 := by
    show j.symm (p.2 * p'.2) ∈ _
    rw [map_mul]
    exact v808235 hL C.X w838305 y2
  rcases w330657 with ⟨w291764, w252284⟩ | ⟨w291764, w252284⟩
  · rcases w372155 with ⟨w556408, w620099⟩ | ⟨w556408, w620099⟩
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · refine (w014646 C hB e'' w732685 w143529 _).mpr ⟨hs'' ▸ hR1, fun γ => ?_⟩
        show C.ρ γ (p.1 * p'.1) = p.1 * p'.1
        rw [map_mul, w646710 C e hinv w291764, w646710 C e' hinv' w556408]
      · show p.2 * p'.2 = j (p.1 * p'.1)
        rw [map_mul, w252284, w620099]
      · exact hx'.trans (mul_le_one' w862646 w501625)
      · exact hy'.trans (mul_le_one' w023185 w822701)
    · refine Or.inr ⟨hs'' ▸ hR1, ?_, ?_⟩
      · have h := w327323 σ j hj e'' (hs'' ▸ w043364)
        rwa [RingEquiv.apply_symm_apply] at h
      · rw [NNReal.coe_max, max_le_iff]
        exact ⟨w472508 _ _ _ _ hx' w862646 w501625 (Or.inr w556408), w472508 _ _ _ _ hy' w023185 w822701 (Or.inr w620099)⟩
  · refine Or.inr ⟨hs'' ▸ hR1, ?_, ?_⟩
    · have h := w327323 σ j hj e'' (hs'' ▸ w043364)
      rwa [RingEquiv.apply_symm_apply] at h
    · rw [NNReal.coe_max, max_le_iff]
      exact ⟨w472508 _ _ _ _ hx' w862646 w501625 (Or.inl w291764), w472508 _ _ _ _ hy' w023185 w822701 (Or.inl w252284)⟩

theorem w192201 (hB : v696127 L t) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ}
    {r s : ℕ} (e : Fin r → F) (f : Fin s → F) (hR : ∀ i, e i ∈ C.X.R m 0)
    (hinv : ∀ γ i, C.ρ γ (e i) = e i) (hli : LinearIndependent Ω f)
    (hs : Submodule.span Ω (Set.range f) = C.X.R m 0) (w755566 : ∀ γ i, C.ρ γ (f i) = f i) (b : w267866 L t) :
    v772921 C.N σ j.toAddEquiv (C.hat m) (w955102 C σ j m) e b ⊆
      v772921 C.N σ j.toAddEquiv (C.hat m) (w955102 C σ j m) f b := by
  have w217862 : Submodule.span Ω (Set.range e) ≤ Submodule.span Ω (Set.range f) :=
    hs ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  rintro p (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
  · exact Or.inl ⟨(w014646 C hB f hli w755566 _).mpr ⟨w217862 (w561793 C.N e h1), w646710 C e hinv h1⟩,
      h2, h3, h4⟩
  · refine Or.inr ⟨w217862 h1, ?_, h3⟩
    have h := w327323 σ j hj f (w217862 (w888774 σ j hj e h2))
    rwa [RingEquiv.apply_symm_apply] at h

theorem w986675 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ} {s : ℕ}
    (f : Fin s → F) (hs : Submodule.span Ω (Set.range f) = C.X.R m 0) (p : F × F') :
    p ∈ both Ω j.toAddEquiv f ↔ p.1 ∈ C.X.R m 0 ∧ j.symm p.2 ∈ C.X.R m 0 := by
  rw [both, Submodule.mem_prod, ← hs]
  refine and_congr_right fun _ => ⟨w888774 σ j hj f, fun h => ?_⟩
  have h' := w327323 σ j hj f h
  rwa [RingEquiv.apply_symm_apply] at h'

end Agree

end w439130.w902588.Pair.w913636
