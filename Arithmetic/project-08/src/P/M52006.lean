module

public import P.M25147

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace w357961.w748590
variable {B : Type*} [BooleanAlgebra B]

def w947144 (B : Type*) [BooleanAlgebra B] := {I : Order.Ideal B // I.IsPrime}

def v487102 (b : B) : Set (w947144 B) := {I | b ∉ I.1}

theorem w308820 : v487102 (⊤ : B) = univ := eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem w792494 : v487102 (⊥ : B) = ∅ := eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem w780862 {a b : B} (h : a ≤ b) : v487102 a ⊆ v487102 b := fun I ha hb => ha (I.1.lower h hb)

theorem w869814 (a b : B) : v487102 (a ⊔ b) = v487102 a ∪ v487102 b := by
  ext I
  simp only [v487102, mem_ofPred_eq, mem_union, Order.Ideal.sup_mem_iff, not_and_or]

theorem w153028 (a b : B) : v487102 (a ⊓ b) = v487102 a ∩ v487102 b :=
  (subset_inter (w780862 inf_le_left) (w780862 inf_le_right)).antisymm
    fun I h hab => (I.2.mem_or_mem hab).elim h.1 h.2

theorem w524932 (a : B) : v487102 aᶜ = (v487102 a)ᶜ := by
  refine (IsCompl.compl_eq (.of_eq ?_ ?_)).symm
  · exact (w153028 _ _).symm.trans (by rw [inf_compl_eq_bot, w792494, bot_eq_empty])
  · exact (w869814 _ _).symm.trans (by rw [sup_compl_eq_top, w308820, top_eq_univ])

theorem w318796 (a b : B) : v487102 (a \ b) = v487102 a \ v487102 b := by
  rw [_root_.sdiff_eq, w153028, w524932, Set.sdiff_eq]

theorem w828142 {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) : ∃ I, ∀ n, I ∈ v487102 (b n) := by
  let I₀ : Order.Ideal B :=
    { carrier := {c | ∃ n, c ≤ (b n)ᶜ}
      lower' := fun _ _ h ⟨n, hn⟩ => ⟨n, h.trans hn⟩
      nonempty' := ⟨⊥, 0, bot_le⟩
      directed' := fun c ⟨m, hm⟩ d ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))), hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have proper : I₀.IsProper := Order.Ideal.isProper_of_notMem (p := ⊤) fun ⟨n, hn⟩ =>
    ne n (compl_eq_top.1 (top_le_iff.1 hn))
  obtain ⟨I, hI, max⟩ := proper.exists_le_maximal
  refine ⟨⟨I, max.isPrime⟩, fun n hn => max.toIsProper.top_notMem ?_⟩
  rw [← sup_compl_eq_top (x := b n)]
  exact Order.Ideal.sup_mem hn (hI ⟨n, le_rfl⟩)

theorem w886065 {b : B} (h : v487102 b = ∅) : b = ⊥ := by
  by_contra ne
  obtain ⟨I, hI⟩ := w828142 (b := fun _ => b) antitone_const fun _ => ne
  exact notMem_empty I (h ▸ hI 0)

theorem w422568 {a b : B} (h : v487102 a ⊆ v487102 b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (w886065 (by rw [w318796, Set.sdiff_eq_empty.2 h]))

theorem w765165 : Function.Injective (v487102 : B → Set (w947144 B)) :=
  fun _ _ h => (w422568 h.le).antisymm (w422568 h.ge)

theorem w176239 : IsSetRing (range (v487102 : B → Set (w947144 B))) where
  empty_mem := ⟨⊥, w792494⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, w869814 a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, w318796 a b⟩

instance : MeasurableSpace (w947144 B) := .generateFrom (range v487102)

theorem w534164 (b : B) : MeasurableSet (v487102 b) := .basic _ ⟨b, rfl⟩

theorem w671793 (v : B → ℝ≥0∞) (bot : v ⊥ = 0) (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (w947144 B), ∀ b, ν (v487102 b) = v b := by
  have inv : ∀ b : B, Function.invFun v487102 (v487102 b) = b := Function.leftInverse_invFun w765165
  let m : AddContent ℝ≥0∞ (range (v487102 : B → Set (w947144 B))) :=
    w176239.addContent_of_union (fun s => v (Function.invFun v487102 s))
      (by rw [← w792494, inv, bot]) (by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ h
        rw [← w869814, inv, inv, inv]
        exact add a b (disjoint_iff.2 (w886065 (by rw [w153028, h.inter_eq]))))
  have hm : ∀ b, m (v487102 b) = v b := fun b => congrArg v (inv b)
  have sub : m.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum w176239 fun f hf hU hd => ?_
    refine addContent_iUnion_eq_sum_of_tendsto_zero w176239 m ?_ ?_ hf hU hd
    · rintro _ ⟨a, rfl⟩
      exact hm a ▸ fin a
    · intro s hs anti empty
      choose b hb using hs
      obtain rfl : s = fun n => v487102 (b n) := funext fun n => (hb n).symm
      have w267311 : Antitone b := fun i j h => w422568 (anti h)
      obtain ⟨n, hn⟩ : ∃ n, b n = ⊥ := by
        by_contra! ne
        obtain ⟨I, hI⟩ := w828142 w267311 ne
        exact notMem_empty I (empty ▸ mem_iInter.2 hI)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
      dsimp only
      rw [hm, le_bot_iff.1 ((w267311 hk).trans_eq hn), bot]
  exact ⟨m.measure w176239.isSetSemiring le_rfl sub, fun b =>
    (m.measure_eq w176239.isSetSemiring rfl sub ⟨b, rfl⟩).trans (hm b)⟩

section Cells
variable {L : Type*} [w694147 L] (ι : BoundedLatticeHom B L)

theorem w112731 : ∃ ν : Measure (w947144 B), IsFiniteMeasure ν ∧ ∀ b, ν.real (v487102 b) = val (ι b) := by
  obtain ⟨ν, hν⟩ := w671793 (fun b => ENNReal.ofReal (val (ι b)))
    (by rw [BotHomClass.map_bot ι, w694147.val_bot, ENNReal.ofReal_zero]) (fun a b h => by
      have e := w919496.w391512 (ι a) (ι b)
      rw [← SupHomClass.map_sup ι, ← InfHomClass.map_inf ι, h.eq_bot, BotHomClass.map_bot ι, w694147.val_bot,
        add_zero] at e
      rw [← ENNReal.ofReal_add (w694147.w919790 _) (w694147.w919790 _), ← e]) fun _ => ENNReal.ofReal_ne_top
  refine ⟨ν, ⟨?_⟩, fun b => ?_⟩
  · rw [← w308820, hν]
    exact ENNReal.ofReal_lt_top
  · rw [Measure.real, hν, ENNReal.toReal_ofReal (w694147.w919790 _)]

variable {ι} (inj : Function.Injective ι) {ν : Measure (w947144 B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (v487102 b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem w187006 {a b : B} (h : v487102 a =ᵐ[ν] v487102 b) : a = b := by
  have le : ∀ {a b : B}, v487102 a ≤ᵐ[ν] v487102 b → a ≤ b := fun {a b} h => by
    refine sdiff_eq_bot_iff.1 (inj ((w694147.w974805 ?_).trans ι.map_bot'.symm))
    rw [← hν, w318796, Measure.real, ae_le_set.1 h, ENNReal.toReal_zero]
  exact (le h.le).antisymm (le h.symm.le)

theorem w951503 (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) {E : Set (w947144 B)}
    (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] v487102 b := by
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC t ht => obtain ⟨b, rfl⟩ := ht; exact ⟨b, .rfl⟩
  | empty => exact ⟨⊥, by rw [w792494]⟩
  | compl t _ ih => obtain ⟨b, hb⟩ := ih; exact ⟨bᶜ, by rw [w524932]; exact hb.compl⟩
  | iUnion s _ ih =>
    choose b hb using ih
    have mono : Monotone (partialSups b) := (partialSups b).mono
    obtain ⟨c, hc⟩ := closed _ mono
    have le : ∀ n, partialSups b n ≤ c := fun n =>
      inf_eq_left.1 (inj ((ι.map_inf' _ _).trans
        (inf_eq_left.2 ((le_iSup (fun n => ι (partialSups b n)) n).trans hc.ge))))
    have union : ⋃ n, v487102 (b n) = ⋃ n, v487102 (partialSups b n) := by
      refine (iUnion_mono fun n => w780862 (le_partialSups b n)).antisymm (iUnion_subset fun n => ?_)
      induction n with
      | zero => exact subset_iUnion (fun n => v487102 (b n)) 0
      | succ n ih =>
        rw [partialSups_add_one, w869814]
        exact union_subset ih (subset_iUnion (fun n => v487102 (b n)) _)
    have lim := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
      (tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => v487102 (partialSups b n)) fun _ _ h => w780862 (mono h))
    have lim' := w694147.w446637 (a := fun n => ι (partialSups b n)) fun _ _ h => OrderHomClass.mono ι (mono h)
    simp only [← hν, ← hc] at lim'
    refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans ?_⟩
    rw [union]
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset fun n => w780862 (le n)) ?_
      (MeasurableSet.iUnion fun n => w534164 _).nullMeasurableSet (measure_ne_top _ _)
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (tendsto_nhds_unique lim' lim)).le

omit hν in
theorem w976293 (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : w420018 (w947144 B) L, (∀ b, C.cell (v487102 b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, _, hν⟩ := w112731 ι
  have rep : ∀ E : Set (w947144 B), ∃ b, MeasurableSet E → E =ᵐ[ν] v487102 b := fun E => by
    by_cases hE : MeasurableSet E
    · exact (w951503 inj hν closed hE).imp fun _ h _ => h
    · exact ⟨⊥, fun h => absurd h hE⟩
  choose r hr using rep
  have uniq : ∀ {E : Set (w947144 B)} {b : B}, MeasurableSet E → E =ᵐ[ν] v487102 b → r E = b := fun hE h =>
    w187006 inj hν ((hr _ hE).symm.trans h)
  refine ⟨⟨ν, inferInstance, fun E => ι (r E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_, fun E hE => ?_⟩,
    fun b => congrArg ι (uniq (w534164 b) .rfl), fun E => ⟨r E, rfl⟩⟩
  · exact (congrArg ι (uniq .univ w308820.symm.eventuallyEq)).trans ι.map_top'
  · rw [uniq (hE.inter hF) (w153028 (r E) (r F) ▸ (hr E hE).inter (hr F hF))]
    exact ι.map_inf' _ _
  · rw [uniq (hE.union hF) (w869814 (r E) (r F) ▸ (hr E hE).union (hr F hF))]
    exact ι.map_sup' _ _
  · rw [← hν, measureReal_congr (hr E hE)]
end Cells

end w357961.w748590
