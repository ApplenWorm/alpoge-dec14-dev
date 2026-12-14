module

public import P.M52006

@[expose] public section

open Filter Topology MeasureTheory
noncomputable section
namespace w357961.w748590
variable {L : Type*} [w694147 L] {K : Sublattice L}

structure v088131 (K : Sublattice L) (e e' : L) : Prop where
  mem : e ∈ K
  mem' : e' ∈ K
  isCompl : IsCompl e e'
  cut : ∀ S ∈ K, S = S ⊓ e ⊔ S ⊓ e'

private theorem w911969 {a b : L} (h : Disjoint a b) : val (a ⊔ b) = val a + val b := by
  have := w919496.w391512 a b
  rwa [h.eq_bot, w694147.val_bot, add_zero] at this

private theorem v482888 (closed : w919496.v510590 (K : Set L) ⊆ K) {a : ℕ → L} {b : L}
    (ha : ∀ n, a n ∈ K) (hd : ∀ n, w919496.v560712 b (a n) ≤ |val (a n) - val b|)
    (t : Tendsto (fun n => val (a n)) atTop (𝓝 (val b))) : b ∈ K :=
  closed fun ε hε =>
    let ⟨n, hn⟩ := Metric.tendsto_atTop.1 t ε hε
    ⟨a n, ha n, (hd n).trans_lt (hn n le_rfl)⟩

theorem w590801 {S e e' : L} (h : Disjoint e e') :
    S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  rw [← w911969 (h.mono inf_le_right inf_le_right)]
  exact ⟨fun h' => h' ▸ rfl, fun h' =>
    (w919496.w088851 (sup_le inf_le_left inf_le_left) h'.le).symm⟩

namespace v088131
variable {e e' f f' : L}

theorem symm (h : v088131 K e e') : v088131 K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : v088131 K ⊤ ⊥ :=
  ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem v089270 (h : v088131 K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' :=
  (h.cut S hS).le.trans (sup_le (d.eq_bot.trans_le bot_le) inf_le_right)

theorem w252814 (h : v088131 K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine w919496.w088851 (h.v089270 hf c.disjoint.symm) ?_
  have := congrArg val (c.sup_eq_top.trans h.isCompl.sup_eq_top.symm)
  rw [w911969 c.disjoint, w911969 h.isCompl.disjoint] at this
  linarith

theorem v034485 (h : v088131 K e e') (g : v088131 K f f') (le : e ≤ f) : f' ≤ e' :=
  h.v089270 g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem v594710 (h : v088131 K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) :
    (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  conv_lhs => rw [h.cut S hS, h.cut T hT, sup_sup_sup_comm]
  rw [sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem v467638 (h : v088131 K e e') (g : v088131 K f f') : v088131 K (e ⊓ f) (e' ⊔ f') := by
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem',
    ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩, fun S hS => ?_⟩
  · rw [inf_comm, ← inf_assoc, h.v594710 h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq,
      inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · refine g.isCompl.sup_eq_top.ge.trans (sup_le ((h.cut f g.mem).le.trans ?_) ?_)
    · exact sup_le_sup (inf_comm f e).le (inf_le_right.trans le_sup_left)
    · exact le_sup_right.trans le_sup_right
  · refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = S ⊓ f ⊓ e ⊔ S ⊓ f ⊓ e' ⊔ S ⊓ f' := by
          rw [← h.cut _ (K.inf_mem hS g.mem), ← g.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup ((inf_assoc S f e).trans_le (inf_le_inf_left S (inf_comm f e).le))
          ((inf_le_inf_right e' inf_le_left).trans (inf_le_inf_left S le_sup_left)))
          (le_sup_of_le_right (inf_le_inf_left S le_sup_right))

theorem v479243 (h : v088131 K e e') (g : v088131 K f f') : v088131 K (e ⊔ f) (e' ⊓ f') :=
  (h.symm.v467638 g.symm).symm

theorem v258959 (closed : w919496.v510590 (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, v088131 K (e n) (e' n))
    (mono : Monotone e) : v088131 K (⨆ n, e n) (⨅ n, e' n) := by
  have w267311 : Antitone e' := fun m n hmn => (h m).v034485 (h n) (mono hmn)
  have w821279 : Disjoint (⨆ n, e n) (⨅ n, e' n) := by
    rw [disjoint_iff, inf_comm, w694147.w140345 mono.directed_le, iSup_eq_bot]
    exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le e' n)).eq_bot
  refine ⟨v482888 closed (fun n => (h n).mem) (fun n => ?_) (w694147.w446637 mono),
    v482888 closed (fun n => (h n).mem') (fun n => ?_) (w694147.w630051 w267311),
    ⟨w821279, ?_⟩, fun S hS => (w590801 w821279).2 <| tendsto_nhds_unique (l := atTop)
      (tendsto_const_nhds.congr fun n =>
        (w590801 (h n).isCompl.disjoint).1 ((h n).cut S hS)) ?_⟩
  · rw [w919496.w640794, w919496.w217093 (le_iSup e n), abs_sub_comm]
    exact le_abs_self _
  · rw [w919496.w217093 (iInf_le e' n)]
    exact le_abs_self _
  · rw [codisjoint_iff, w694147.w274495 w267311.directed_ge, iInf_eq_top]
    exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup e n)).eq_top
  · rw [w694147.w140345 mono.directed_le, inf_iInf]
    exact (w694147.w446637 fun m n hmn => inf_le_inf_left S (mono hmn)).add
      (w694147.w630051 fun m n hmn => inf_le_inf_left S (w267311 hmn))
end v088131

def v499040 (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', v088131 K e e'}
  supClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.v479243 hb⟩
  infClosed' := fun _ ⟨_, ha⟩ _ ⟨_, hb⟩ => ⟨_, ha.v467638 hb⟩

theorem w565072 (closed : w919496.v510590 (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ v499040 K)
    (anti : Antitone e) : ⨅ n, e n ∈ v499040 K := by
  choose c hc using h
  exact ⟨_, (v088131.v258959 closed (fun n => (hc n).symm)
    fun m n hmn => (hc n).v034485 (hc m) (anti hmn)).symm⟩

theorem w074174.{u} {L : Type u} [w694147 L] {K : Sublattice L} (hb : ⊥ ∈ K)
    (ht : ⊤ ∈ K) (closed : w919496.v510590 (K : Set L) ⊆ K) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : w420018 Ω L),
      (∀ e ∈ v499040 K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.w911999 S := by
  let _ : BoundedOrder (v499040 K) :=
    Subtype.boundedOrder ⟨⊤, (v088131.top hb ht).symm⟩ ⟨⊥, v088131.top hb ht⟩
  let _ : DistribLattice (v499040 K) := DistribLattice.ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    exact ((inf_comm (a : L) _).trans (ha.v594710 b.2.choose_spec.mem c.2.choose_spec.mem)).trans_le
      (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)
  let _ : ComplementedLattice (v499040 K) := ⟨fun a => by
    obtain ⟨a', ha⟩ := a.2
    exact ⟨⟨a', a, ha.symm⟩, IsCompl.of_eq (Subtype.ext ha.isCompl.inf_eq_bot)
      (Subtype.ext ha.isCompl.sup_eq_top)⟩⟩
  let _ : BooleanAlgebra (v499040 K) := DistribLattice.booleanAlgebraOfComplemented _
  let ι : BoundedLatticeHom (v499040 K) L :=
    { toFun := Subtype.val, map_sup' := fun _ _ => rfl, map_inf' := fun _ _ => rfl,
      map_top' := rfl, map_bot' := rfl }
  obtain ⟨C, w821773, w221389⟩ := w976293 (ι := ι) Subtype.val_injective fun b hmono => by
    choose c hc using fun n => (b n).2
    exact ⟨⟨_, _, v088131.v258959 closed hc fun m n hmn => hmono hmn⟩, rfl⟩
  refine ⟨w947144 (v499040 K), inferInstance, C,
    fun e he => ⟨v487102 (⟨e, he⟩ : v499040 K), w534164 _, w821773 _⟩, fun S hS E hE => ?_⟩
  obtain ⟨b, hb1⟩ := w221389 E
  obtain ⟨w583709, hb2⟩ := w221389 Eᶜ
  obtain ⟨b', w362383⟩ := b.2
  have hc := C.w966704 hE
  rw [hb1] at hc ⊢
  rw [w362383.w252814 (hb2 ▸ w583709.2.choose_spec.mem) hc]
  exact w362383.cut S hS

end w357961.w748590
