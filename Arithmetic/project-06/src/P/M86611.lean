module

public import P.M71133

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961.w748590
variable {L : Type*} [w694147 L]

theorem w050485 (x : w560912 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a) (lim : Tendsto u atTop (𝓝 a)) :
    ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun n => x.anti (lt n).le)
  obtain ⟨n, hn⟩ := (lim.eventually_const_lt hb).exists
  exact iInf_le_of_le n (x.anti hn.le)

theorem w699478 (x : w560912 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n) (lim : Tendsto u atTop (𝓝 a)) :
    ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) (iSup₂_le fun b hb => ?_)
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hb).exists
  exact le_iSup_of_le n (x.anti hn.le)

theorem w726957 (x : w560912 L) (a : ℝ) : ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun q => x.anti q.2.le)
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show b < a from hb)
  exact iInf_le_of_le ⟨q, h₂⟩ (x.anti h₁.le)

theorem w208349 (x : w560912 L) : ⨅ n : ℕ, x.step n = ⊥ := by
  refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact iInf_le_of_le n (x.anti hn)

theorem w173000 (x : w560912 L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact le_iSup_of_le n (x.anti (neg_le.1 hn))

theorem w946447 {K : Sublattice L} (closed : w919496.v510590 (K : Set L) ⊆ K) {x x' : w560912 L} (h : w560912.w880964 x x')
    (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K) (w990904 : ∀ S ∈ K, w560912.w911999 x x' S) (a : ℝ) :
    x.step a ∈ v499040 K := by
  have dense : Dense {t | 0 < x.v008408 {b | id b = t}}ᶜ :=
    (Measure.countable_meas_level_set_pos measurable_id).dense_compl ℝ
  obtain ⟨u, mono, mem, lim⟩ := dense.exists_seq_strictMono_tendsto a
  rw [← w050485 x (fun n => (mem n).1) lim]
  refine w565072 closed (fun n => ?_) fun _ _ l => x.anti (mono.monotone l)
  have null : x.v008408 {u n} = 0 := by simpa using (mem n).2
  exact ⟨_, hx _, hx' _, h.v538817 null, fun S hS => (h.w023243 S).1 (w990904 S hS) _ null⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : w420018 Ω L)

theorem w137849 {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  rw [← he.iInter_comp, C.w067334 fun n => hE _, ← he.iInf_comp]

theorem w300245 {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 :=
  (measureReal_eq_zero_iff).1 (by rw [← C.w950659 E hE, h, w694147.val_bot])

theorem w013800 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have h₁ : C.ν (E ∩ F) = 0 := w300245 C (hE.inter hF) (by rw [C.w391559 E F hE hF, h.inf_eq_bot])
  have h₂ : C.ν (E ∪ F)ᶜ = 0 := w300245 C (hE.union hF).compl (by
    have c := C.w966704 (hE.union hF)
    rw [C.w816944 E F hE hF, h.sup_eq_top] at c
    exact eq_bot_of_top_isCompl c)
  refine (C.w872841 hF hE.compl ?_).antisymm (C.w872841 hE.compl hF ?_)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₁] with ω hω hF hE using hω ⟨hE, hF⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₂] with ω hω hE using (not_not.1 hω).resolve_left hE

theorem w025894 (x : w560912 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E w766448 cell using hx
  refine ⟨fun ω => ⨅ q : ℚ, if ω ∈ E q then ⊤ else ((q : ℝ) : EReal),
    .iInf fun q => .ite (w766448 q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {q : ℚ // (q : ℝ) < a} := (exists_rat_lt a).elim fun q hq => ⟨⟨q, hq⟩⟩
  rw [← w726957]
  simp only [← cell]
  rw [← w137849 C fun q : {q : ℚ // (q : ℝ) < a} => w766448 q.1]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, le_iInf_iff, mem_iInter, Subtype.forall]
  refine forall_congr' fun q => ?_
  by_cases hq : ω ∈ E q <;> simp [hq]

theorem w247468 (x : w560912 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, w766448, cell⟩ := w025894 C x hx
  have w535298 : ∀ a : ℝ, MeasurableSet {ω | a ≤ g ω} := fun a => measurableSet_le measurable_const w766448
  have high : C.ν (⋂ n : ℕ, {ω | ((n : ℝ) : EReal) ≤ g ω}) = 0 :=
    w300245 C (.iInter fun n => w535298 n) (by
      simp only [C.w067334 fun n : ℕ => w535298 n, cell, w208349])
  have low : C.ν (⋃ n : ℕ, {ω | ((-n : ℝ) : EReal) ≤ g ω})ᶜ = 0 :=
    w300245 C (MeasurableSet.iUnion fun n : ℕ => w535298 (-n)).compl (by
      have c := C.w966704 (MeasurableSet.iUnion fun n : ℕ => w535298 (-n))
      simp only [C.w644102 fun n : ℕ => w535298 (-n), cell, w173000] at c
      exact eq_bot_of_top_isCompl c)
  have real : ∀ᵐ ω ∂C.ν, ((g ω).toReal : EReal) = g ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 high, measure_eq_zero_iff_ae_notMem.1 low] with ω h₁ h₂
    refine EReal.coe_toReal (fun e => h₁ (mem_iInter.2 fun n => le_top.trans e.ge)) fun e => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (not_not.1 h₂)
    exact EReal.coe_ne_bot _ (le_bot_iff.1 (hn.trans e.le))
  refine ⟨fun ω => (g ω).toReal, w766448.ereal_toReal, fun a => ?_⟩
  have w852575 : MeasurableSet {ω | a ≤ (g ω).toReal} := measurableSet_le measurable_const w766448.ereal_toReal
  rw [← cell]
  refine (C.w872841 w852575 (w535298 a) ?_).antisymm (C.w872841 (w535298 a) w852575 ?_)
  · filter_upwards [real] with ω hω h using (EReal.coe_le_coe_iff.2 h).trans hω.le
  · filter_upwards [real] with ω hω h using EReal.coe_le_coe_iff.1 (le_trans h hω.ge)

theorem w385773 {x x' : w560912 L} (h : w560912.w880964 x x') (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (w766448 : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, e⟩ := hx' a
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have w535298 : ∀ n, MeasurableSet {ω | u n ≤ f ω} := fun n => measurableSet_le measurable_const w766448
  have compl := (h.symm.w497637 a).symm
  rw [← w699478 x lt lim, ← e] at compl
  simp only [← cell] at compl
  rw [← C.w644102 w535298] at compl
  rw [← e, w013800 C (.iUnion w535298) hE compl]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le, le_neg]
  exact ⟨fun l n => l.trans_lt (lt n), fun l => ge_of_tendsto' lim fun n => (l n).le⟩
end Cells

theorem w957648 {J : Type} {x x' : J → w560912 L} (h : w560912.w469112 x x') :
    ∃ C : w420018 (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, w560912.w911999 (x j) (x' j) S) → C.w911999 S := by
  have w502884 := fun j => (h.w224517 j).w426676
  let K : Sublattice L :=
    { carrier := {S | ∀ j, w560912.w911999 (x j) (x' j) S}
      supClosed' := fun _ hS _ hT j => (w502884 j).2.2.1 (hS j) (hT j)
      infClosed' := fun _ hS _ hT j => (w502884 j).2.2.2.1 (hS j) (hT j) }
  have closed : w919496.v510590 (K : Set L) ⊆ K := fun S hS j =>
    (w502884 j).2.2.2.2 fun ε hε => (hS ε hε).imp fun _ hT => ⟨hT.1 j, hT.2⟩
  have mem : ∀ j a, (x j).step a ∈ K := fun j a i => (h.w990904 i j).1 a
  have mem' : ∀ j a, (x' j).step a ∈ K := fun j a i => (h.w990904 i j).2 a
  obtain ⟨Ω, _, C, cells, cut⟩ := w074174 (K := K) (fun j => (w502884 j).1) (fun j => (w502884 j).2.1) closed
  have step := fun j a => cells _ (w946447 closed (h.w224517 j) (mem j) (mem' j) (fun _ hS => hS j) a)
  have w979995 := fun j a =>
    cells _ (w946447 closed (h.w224517 j).symm (mem' j) (mem j) (fun _ hS => (hS j).symm) a)
  choose f w766448 cell using fun j => w247468 C (x j) (step j)
  exact ⟨C.v663963 (fun ω j => f j ω) (Measurable.of_eval w766448),
    fun j a => ⟨cell j a, w385773 C (h.w224517 j) (w979995 j) (w766448 j) (cell j) a⟩,
    fun S hS E hE => cut S hS _ (Measurable.of_eval w766448 hE)⟩

end w357961.w748590
