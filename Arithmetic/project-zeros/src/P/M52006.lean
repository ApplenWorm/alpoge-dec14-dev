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

private theorem w712389 {b : B} {I : w947144 B} : I ∈ v487102 b ↔ b ∉ I.1 := Iff.rfl

attribute [local simp] w712389

theorem w308820 : v487102 (⊤ : B) = univ :=
  eq_univ_of_forall fun I => I.2.toIsProper.top_notMem

theorem w792494 : v487102 (⊥ : B) = ∅ :=
  eq_empty_of_forall_notMem fun I h => h I.1.bot_mem

theorem w780862 {a b : B} (h : a ≤ b) : v487102 a ⊆ v487102 b :=
  fun I ha hb => ha (I.1.lower h hb)

theorem w869814 (a b : B) : v487102 (a ⊔ b) = v487102 a ∪ v487102 b := by
  ext; simp [imp_iff_not_or]

theorem w153028 (a b : B) : v487102 (a ⊓ b) = v487102 a ∩ v487102 b :=
  Set.ext fun I => (not_congr ⟨I.2.mem_or_mem, fun h => h.elim (I.1.lower inf_le_left)
    (I.1.lower inf_le_right)⟩).trans not_or

theorem w524932 (a : B) : v487102 aᶜ = (v487102 a)ᶜ :=
  Set.ext fun I => ⟨fun h ha => ha (I.2.mem_or_compl_mem.resolve_right h),
    fun h hc => h (I.2.toIsProper.notMem_of_compl_mem hc)⟩

theorem w318796 (a b : B) : v487102 (a \ b) = v487102 a \ v487102 b := by
  rw [_root_.sdiff_eq (x := a), w153028, w524932, Set.sdiff_eq]

theorem w828142 {b : ℕ → B} (anti : Antitone b) (ne : ∀ n, b n ≠ ⊥) :
    ∃ I, ∀ n, I ∈ v487102 (b n) := by
  have w513829 : Order.IsIdeal {x : B | ∃ n, x ≤ (b n)ᶜ} :=
    { IsLowerSet := fun x y hyx ⟨n, hn⟩ => ⟨n, hyx.trans hn⟩
      Nonempty := ⟨⊥, 0, bot_le⟩
      Directed := fun x ⟨m, hm⟩ y ⟨n, hn⟩ => ⟨(b (max m n))ᶜ, ⟨_, le_rfl⟩,
        hm.trans (compl_le_compl (anti (le_max_left m n))),
        hn.trans (compl_le_compl (anti (le_max_right m n)))⟩ }
  have hd : Disjoint (Order.PFilter.principal (⊤ : B) : Set B) (w513829.toIdeal : Set B) :=
    Set.disjoint_left.2 fun x hx ⟨n, hn⟩ =>
      ne n (compl_eq_top.1 (top_le_iff.1 ((show ⊤ ≤ x from hx).trans hn)))
  obtain ⟨J, w271607, hle, -⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  exact ⟨⟨J, w271607⟩, fun n => w271607.toIsProper.notMem_of_compl_mem
    (hle ((Order.Ideal.mem_toIdeal w513829).2 ⟨n, le_rfl⟩))⟩

theorem w886065 {b : B} (h : v487102 b = ∅) : b = ⊥ := by
  by_contra hb
  obtain ⟨I, hI⟩ := w828142 (b := fun _ => b) antitone_const fun _ => hb
  exact h.subset (hI 0)

theorem w422568 {a b : B} (h : v487102 a ⊆ v487102 b) : a ≤ b :=
  sdiff_eq_bot_iff.1 (w886065 (by rw [w318796, sdiff_eq_empty.2 h]))

theorem w765165 : Function.Injective (v487102 : B → Set (w947144 B)) :=
  fun _ _ h => le_antisymm (w422568 h.subset) (w422568 h.symm.subset)

theorem w176239 : IsSetRing (range (v487102 : B → Set (w947144 B))) where
  empty_mem := ⟨⊥, w792494⟩
  union_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ⊔ b, w869814 a b⟩
  sdiff_mem := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a \ b, w318796 a b⟩

instance : MeasurableSpace (w947144 B) := .generateFrom (range v487102)

theorem w534164 (b : B) : MeasurableSet (v487102 b) :=
  MeasurableSpace.measurableSet_generateFrom ⟨b, rfl⟩

theorem w671793 (v : B → ℝ≥0∞) (bot : v ⊥ = 0)
    (add : ∀ a b, Disjoint a b → v (a ⊔ b) = v a + v b)
    (fin : ∀ a, v a ≠ ∞) : ∃ ν : Measure (w947144 B), ∀ b, ν (v487102 b) = v b := by
  have hC := w176239 (B := B)
  let m := Function.extend v487102 v 0
  have hm : ∀ b, m (v487102 b) = v b := w765165.extend_apply v 0
  have w081924 : ∀ {s t : Set (w947144 B)}, s ∈ range v487102 → t ∈ range v487102 → Disjoint s t →
      m (s ∪ t) = m s + m t := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hd
    rw [← w869814, hm, hm, hm,
      add a b (disjoint_iff.2 (w886065 ((w153028 a b).trans hd.inter_eq)))]
  let μ := hC.addContent_of_union m (by rw [← w792494 (B := B), hm, bot]) w081924
  have hμ : ∀ b, μ (v487102 b) = v b := fun b => hm b
  have hσ : μ.IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum hC fun f hf hU hd =>
      addContent_iUnion_eq_sum_of_tendsto_zero hC μ ?_ ?_ hf hU hd
    · rintro _ ⟨b, rfl⟩
      exact (hμ b).trans_ne (fin b)
    · intro s hs anti hempty
      choose c hc using hs
      have hanti : Antitone c := fun i j hij => w422568 (hc j ▸ hc i ▸ anti hij)
      obtain ⟨n, hn⟩ : ∃ n, c n = ⊥ := by
        by_contra! w713276
        obtain ⟨I, hI⟩ := w828142 hanti w713276
        exact hempty.subset (mem_iInter.2 fun n => hc n ▸ hI n)
      refine tendsto_atTop_of_eventually_const (i₀ := n) fun k hk => ?_
      rw [← hc k, hμ, le_bot_iff.1 ((hanti hk).trans hn.le), bot]
  exact ⟨μ.measure hC.isSetSemiring le_rfl hσ,
    fun b => (μ.measure_eq hC.isSetSemiring rfl hσ ⟨b, rfl⟩).trans (hμ b)⟩

section Cells
variable {L : Type*} [w694147 L] (ι : BoundedLatticeHom B L)

theorem w112731 :
    ∃ ν : Measure (w947144 B), IsFiniteMeasure ν ∧ ∀ b, ν.real (v487102 b) = val (ι b) := by
  have w573381 : ∀ b, 0 ≤ val (ι b) := fun b => w694147.w919790 _
  have w081924 : ∀ a b, Disjoint a b → ENNReal.ofReal (val (ι (a ⊔ b))) =
      ENNReal.ofReal (val (ι a)) + ENNReal.ofReal (val (ι b)) := fun a b hab => by
    rw [SupHomClass.map_sup, ← ENNReal.ofReal_add (w573381 a) (w573381 b), ← w919496.w391512 (ι a) (ι b),
      ← InfHomClass.map_inf, disjoint_iff.1 hab, BotHomClass.map_bot, w694147.val_bot, add_zero]
  obtain ⟨ν, hν⟩ := w671793 (fun b => ENNReal.ofReal (val (ι b)))
    (by simp [w694147.val_bot]) w081924 (fun _ => ENNReal.ofReal_ne_top)
  exact ⟨ν, ⟨w308820 (B := B) ▸ (hν ⊤).trans_lt ENNReal.ofReal_lt_top⟩,
    fun b => by rw [measureReal_def, hν, ENNReal.toReal_ofReal (w573381 b)]⟩

variable {ι} (inj : Function.Injective ι) {ν : Measure (w947144 B)} [IsFiniteMeasure ν]
  (hν : ∀ b, ν.real (v487102 b) = val (ι b))
include inj hν

omit [IsFiniteMeasure ν] in
theorem w187006 {a b : B} (h : v487102 a =ᵐ[ν] v487102 b) : a = b := by
  have key : ∀ {a b : B}, ν (v487102 a \ v487102 b) = 0 → a ≤ b := fun {a b} h0 => by
    refine sdiff_eq_bot_iff.1 (inj ((w694147.w974805 (le_of_eq ?_)).trans
      (BotHomClass.map_bot ι).symm))
    rw [← hν, w318796, measureReal_def, h0, ENNReal.toReal_zero]
  obtain ⟨h1, h2⟩ := ae_eq_set.1 h
  exact le_antisymm (key h1) (key h2)

theorem w951503 (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n))
    {E : Set (w947144 B)} (hE : MeasurableSet E) : ∃ b, E =ᵐ[ν] v487102 b := by
  refine MeasurableSpace.generateFrom_induction (range v487102)
    (fun E _ => ∃ b, E =ᵐ[ν] v487102 b) (fun _ ⟨b, hb⟩ _ => ⟨b, .of_eq hb.symm⟩)
    ⟨⊥, .of_eq w792494.symm⟩ (fun _ _ ⟨b, hb⟩ => ⟨bᶜ, w524932 b ▸ hb.compl⟩)
    (fun s _ ih => ?_) E hE
  choose b hb using ih
  have hsub : ∀ n, v487102 (partialSups b n) ⊆ ⋃ i, v487102 (b i) := fun n I hI => by
    have h := mt (partialSups_iff_forall (· ∈ I.1) Order.Ideal.sup_mem_iff).2 hI
    push Not at h
    exact mem_iUnion.2 (h.imp fun _ h => h.2)
  obtain ⟨c, hc⟩ := closed (partialSups b) (partialSups b).monotone
  have hle : ∀ n, partialSups b n ≤ c := fun n => inf_eq_left.1 (inj (by
    rw [InfHomClass.map_inf, hc, inf_eq_left]
    exact le_iSup (fun k => ι (partialSups b k)) n))
  have hlim : Tendsto (fun n => ν.real (v487102 (partialSups b n))) atTop
      (𝓝 (ν.real (v487102 c))) := by
    simpa only [hν, hc] using w694147.w446637 (a := fun n => ι (partialSups b n))
      ((OrderHomClass.mono ι).comp (partialSups b).monotone)
  refine ⟨c, (EventuallyEqSet.countable_iUnion hb).trans (ae_eq_of_subset_of_measure_ge
    (iUnion_subset fun i => w780862 ((le_partialSups b i).trans (hle i))) ?_
    (MeasurableSet.iUnion fun i => w534164 _).nullMeasurableSet
    (measure_ne_top _ _))⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
    (le_of_tendsto' hlim fun n => measureReal_mono (hsub n))

omit hν in
theorem w976293 (closed : ∀ b : ℕ → B, Monotone b → ∃ c, ι c = ⨆ n, ι (b n)) :
    ∃ C : w420018 (w947144 B) L, (∀ b, C.cell (v487102 b) = ι b) ∧ ∀ E, ∃ b, C.cell E = ι b := by
  obtain ⟨ν, hfin, hν⟩ := w112731 ι
  let g : Set (w947144 B) → B := fun E => Classical.epsilon fun b => E =ᵐ[ν] v487102 b
  have hg : ∀ {E b}, E =ᵐ[ν] v487102 b → g E = b := fun {E b} h =>
    w187006 inj hν
      ((Classical.epsilon_spec (p := fun b => E =ᵐ[ν] v487102 b) ⟨b, h⟩).symm.trans h)
  have hrep : ∀ {E}, MeasurableSet E → E =ᵐ[ν] v487102 (g E) := fun hE =>
    Classical.epsilon_spec (w951503 inj hν closed hE)
  refine ⟨⟨ν, hfin, fun E => ι (g E), ?_, fun E F hE hF => ?_, fun E F hE hF => ?_,
    fun E hE => by rw [measureReal_congr (hrep hE), hν]⟩,
    fun b => congrArg ι (hg (E := v487102 b) .rfl), fun E => ⟨g E, rfl⟩⟩
  · rw [hg (b := ⊤) (.of_eq w308820.symm), TopHomClass.map_top]
  · rw [hg (((hrep hE).inter (hrep hF)).trans (.of_eq (w153028 _ _).symm)), InfHomClass.map_inf]
  · rw [hg (((hrep hE).union (hrep hF)).trans (.of_eq (w869814 _ _).symm)), SupHomClass.map_sup]
end Cells

end w357961.w748590
