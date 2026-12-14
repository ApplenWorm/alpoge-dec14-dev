module

public import P.M71133

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961.w748590
variable {L : Type*} [w694147 L]

theorem w050485 (x : w560912 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a)
    (lim : Tendsto u atTop (𝓝 a)) : ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm ?_ (le_iInf fun n => x.anti (lt n).le)
  rw [x.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨n, hn⟩ := (lim.eventually (lt_mem_nhds hb)).exists
  exact (iInf_le _ n).trans (x.anti hn.le)

theorem w699478 (x : w560912 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n)
    (lim : Tendsto u atTop (𝓝 a)) : ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) ?_
  refine iSup₂_le fun b hb => ?_
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hb)).exists
  exact (x.anti hn.le).trans (le_iSup (fun n => x.step (u n)) n)

theorem w726957 (x : w560912 L) (a : ℝ) :
    ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm ?_ (le_iInf fun q => x.anti q.2.le)
  rw [x.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨q, hbq, hqa⟩ := exists_rat_btwn (show b < a from hb)
  exact (iInf_le _ ⟨q, hqa⟩).trans (x.anti hbq.le)

theorem w208349 (x : w560912 L) : ⨅ n : ℕ, x.step n = ⊥ := by
  rw [eq_bot_iff, ← x.bot]
  exact le_iInf fun a => (iInf_le _ ⌈a⌉₊).trans (x.anti (Nat.le_ceil a))

theorem w173000 (x : w560912 L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  rw [eq_top_iff, ← x.top]
  exact iSup_le fun a =>
    (x.anti (neg_le.1 (Nat.le_ceil (-a)))).trans (le_iSup (fun n : ℕ => x.step (-n)) _)

theorem w946447 {K : Sublattice L} (closed : w919496.v510590 (K : Set L) ⊆ K) {x x' : w560912 L}
    (h : w560912.w880964 x x') (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K)
    (w990904 : ∀ S ∈ K, w560912.w911999 x x' S) (a : ℝ) : x.step a ∈ v499040 K := by
  have hA : {t : ℝ | x.v008408 {t} ≠ 0}.Countable :=
    (Measure.countable_meas_level_set_pos measurable_id).mono fun _ => pos_iff_ne_zero.2
  obtain ⟨u, mono, hu, lim⟩ := (hA.dense_compl ℝ).exists_seq_strictMono_tendsto a
  rw [← w050485 x (fun n => (hu n).1) lim]
  refine w565072 closed (fun n => ?_) fun m n hmn => x.anti (mono.monotone hmn)
  have hn : x.v008408 {u n} = 0 := not_not.1 (hu n).2
  exact ⟨x'.step (-u n), hx _, hx' _, h.v538817 hn,
    fun S hS => (h.w023243 S).1 (w990904 S hS) _ hn⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : w420018 Ω L)

theorem w137849 {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  rw [← hf.iInter_comp E, C.w067334 fun n => hE (f n)]
  exact hf.iInf_comp fun i => C.cell (E i)

theorem w300245 {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 := by
  have h0 : C.ν.real E = 0 := by rw [← C.w950659 E hE, h, w694147.val_bot]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0

theorem w013800 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have hc := C.w966704 hE
  have le : C.cell F ≤ C.cell Eᶜ := C.w872841 hF hE.compl <| ae_le_set.2 <| by
    rw [sdiff_compl]
    exact w300245 C (hF.inter hE) (by rw [C.w391559 _ _ hF hE, h.symm.inf_eq_bot])
  refine w919496.w088851 le ?_
  linarith [h.sup_eq_top ▸ h.inf_eq_bot ▸ w919496.w391512 (C.cell E) (C.cell F),
    hc.sup_eq_top ▸ hc.inf_eq_bot ▸ w919496.w391512 (C.cell E) (C.cell Eᶜ)]

theorem w025894 (x : w560912 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E hE w613851 using fun q : ℚ => hx q
  let F : ℚ → Set Ω := fun q => ⋂ r : {r : ℚ // r ≤ q}, E r
  have w115941 : ∀ q, MeasurableSet (F q) := fun _ => .iInter fun r => hE r
  have hFc : ∀ q : ℚ, C.cell (F q) = x.step q := fun q => by
    have : Nonempty {r : ℚ // r ≤ q} := ⟨⟨q, le_rfl⟩⟩
    simp only [F, w137849 C fun r : {r : ℚ // r ≤ q} => hE r, w613851]
    exact le_antisymm (iInf_le_of_le ⟨q, le_rfl⟩ le_rfl)
      (le_iInf fun r => x.anti (by exact_mod_cast r.2))
  let g : Ω → EReal := fun ω => ⨆ q : ℚ, if ω ∈ F q then ((q : ℝ) : EReal) else ⊥
  have w181343 : ∀ a : ℝ, {ω | (a : EReal) ≤ g ω} = ⋂ p : {p : ℚ // (p : ℝ) < a}, F p := fun a => by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h p => ?_, fun h => not_lt.1 fun hlt => ?_⟩
    · obtain ⟨q, hq⟩ := lt_iSup_iff.1 ((EReal.coe_lt_coe_iff.2 p.2).trans_le h)
      split_ifs at hq with hω
      exacts [mem_iInter.2 fun r => mem_iInter.1 hω ⟨r, r.2.trans (by exact_mod_cast hq.le)⟩,
        absurd hq not_lt_bot]
    · obtain ⟨p, hp1, hp2⟩ := EReal.lt_iff_exists_rat_btwn.1 hlt
      exact lt_irrefl _ (hp1.trans_le (le_iSup_of_le p (by simp [h ⟨p, by exact_mod_cast hp2⟩])))
  refine ⟨g, .iSup fun q => .ite (w115941 q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {p : ℚ // (p : ℝ) < a} := nonempty_subtype.2 (exists_rat_lt a)
  simp only [w181343 a, w137849 C fun p : {p : ℚ // (p : ℝ) < a} => w115941 p, hFc,
    w726957]

theorem w247468 (x : w560912 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, hg, w783857⟩ := w025894 C x hx
  have hm : ∀ c : ℝ, MeasurableSet {ω | (c : EReal) ≤ g ω} := fun c =>
    measurableSet_le measurable_const hg
  have hT : MeasurableSet {ω | g ω = ⊤} := hg (measurableSet_singleton _)
  have hB : MeasurableSet {ω | g ω = ⊥} := hg (measurableSet_singleton _)
  have htop : C.cell {ω | g ω = ⊤} = ⊥ := by
    rw [eq_bot_iff, ← w208349 x]
    exact le_iInf fun n => (w783857 n).le.trans' <|
      C.w872841 hT (hm n) (.of_forall fun ω (h : g ω = ⊤) => show _ ≤ g ω from h ▸ le_top)
  have hbot : C.cell {ω | g ω = ⊥} = ⊥ := by
    have hU := C.w644102 fun n : ℕ => hm (-n)
    simp only [w783857, w173000] at hU
    rw [← inf_top_eq (C.cell _), ← hU, ← C.w391559 _ _ hB (.iUnion fun n => hm _),
      ← C.w476128]
    congr 1
    simp +contextual [Set.ext_iff, EReal.natCast_ne_top]
  have ae : ∀ᵐ ω ∂C.ν, g ω ≠ ⊤ ∧ g ω ≠ ⊥ :=
    (measure_eq_zero_iff_ae_notMem.1 (w300245 C hT htop)).and
      (measure_eq_zero_iff_ae_notMem.1 (w300245 C hB hbot))
  refine ⟨fun ω => (g ω).toReal, hg.ereal_toReal, fun a => ?_⟩
  have e : {ω | a ≤ (g ω).toReal} =ᵐ[C.ν] {ω | (a : EReal) ≤ g ω} :=
    (ae.mono fun ω h => by simp [← EReal.coe_le_coe_iff, EReal.coe_toReal h.1 h.2]).set_eq
  have hm' : MeasurableSet {ω | a ≤ (g ω).toReal} :=
    measurableSet_le measurable_const hg.ereal_toReal
  exact w783857 a ▸ (C.w872841 hm' (hm a) e.le).antisymm (C.w872841 (hm a) hm' e.symm.le)

theorem w385773 {x x' : w560912 L} (h : w560912.w880964 x x')
    (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (w766448 : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, w613851⟩ := hx' a
  obtain ⟨v, -, w573381, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have hv' : ∀ n, MeasurableSet {ω | v n ≤ f ω} := fun n => measurableSet_le measurable_const w766448
  have hU : ⋃ n, {ω | v n ≤ f ω} = {ω | a ≤ -f ω}ᶜ := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, not_le]
    rw [neg_lt]
    exact ⟨fun ⟨n, hn⟩ => (w573381 n).trans_le hn,
      fun hω => (lim.eventually (gt_mem_nhds hω)).exists.imp fun _ => le_of_lt⟩
  have hc : IsCompl (C.cell (⋃ n, {ω | v n ≤ f ω})) (C.cell E) := by
    rw [C.w644102 hv', w613851]
    simpa [cell, w699478 x w573381 lim] using (h.symm.w497637 a).symm
  rw [← w613851, w013800 C (.iUnion hv') hE hc, hU, compl_compl]
end Cells

private def w987548 {J : Type} {x x' : J → w560912 L} (h : w560912.w469112 x x') : Sublattice L where
  carrier := {S | ∀ j, w560912.w911999 (x j) (x' j) S}
  supClosed' _ hS _ hT j := (h.w224517 j).w426676.2.2.1 (hS j) (hT j)
  infClosed' _ hS _ hT j := (h.w224517 j).w426676.2.2.2.1 (hS j) (hT j)

theorem w957648 {J : Type} {x x' : J → w560912 L} (h : w560912.w469112 x x') :
    ∃ C : w420018 (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧
      C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, w560912.w911999 (x j) (x' j) S) → C.w911999 S := by
  let K := w987548 h
  have closed : w919496.v510590 (K : Set L) ⊆ K := fun S hS j =>
    (h.w224517 j).w426676.2.2.2.2 fun ε hε => by
      obtain ⟨T, hT, hd⟩ := hS ε hε
      exact ⟨T, hT j, hd⟩
  obtain ⟨Ω, _, C, hcell, w028350⟩ := w074174 (K := K)
    (fun j => (h.w224517 j).w426676.1) (fun j => (h.w224517 j).w426676.2.1) closed
  have w424931 : ∀ j a, (x j).step a ∈ v499040 K := fun j =>
    w946447 closed (h.w224517 j) (fun b i => (h.w990904 i j).1 b) (fun b i => (h.w990904 i j).2 b)
      fun S hS => hS j
  have w146890 : ∀ j a, (x' j).step a ∈ v499040 K := fun j =>
    w946447 closed (h.w224517 j).symm (fun b i => (h.w990904 i j).2 b)
      (fun b i => (h.w990904 i j).1 b) fun S hS => (hS j).symm
  choose f hf hfc using fun j => w247468 C (x j) fun a => hcell _ (w424931 j a)
  have hπ : Measurable fun ω j => f j ω := measurable_pi_iff.2 hf
  refine ⟨C.v663963 _ hπ, fun j a => ⟨hfc j a, w385773 C (h.w224517 j)
    (fun b => hcell _ (w146890 j b)) (hf j) (hfc j) a⟩, fun S hS E hE => w028350 S hS _ (hπ hE)⟩

end w357961.w748590
