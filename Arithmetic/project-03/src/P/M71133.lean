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

theorem w590801 {S e e' : L} (h : Disjoint e e') : S = S ⊓ e ⊔ S ⊓ e' ↔ val S = val (S ⊓ e) + val (S ⊓ e') := by
  have add := w919496.w391512 (S ⊓ e) (S ⊓ e')
  rw [(h.mono inf_le_right inf_le_right).eq_bot, w694147.val_bot, add_zero] at add
  rw [← add]
  exact ⟨congrArg val, fun e => (w919496.w088851 (sup_le inf_le_left inf_le_left) e.le).symm⟩

namespace v088131
variable {e e' f f' : L}

theorem symm (h : v088131 K e e') : v088131 K e' e :=
  ⟨h.mem', h.mem, h.isCompl.symm, fun S hS => (h.cut S hS).trans (sup_comm _ _)⟩

theorem top (hb : ⊥ ∈ K) (ht : ⊤ ∈ K) : v088131 K ⊤ ⊥ := ⟨ht, hb, isCompl_top_bot, fun S _ => by simp⟩

theorem v089270 (h : v088131 K e e') {S : L} (hS : S ∈ K) (d : Disjoint S e) : S ≤ e' := by
  rw [h.cut S hS, d.eq_bot, bot_sup_eq]
  exact inf_le_right

theorem w252814 (h : v088131 K e e') (hf : f ∈ K) (c : IsCompl e f) : f = e' := by
  refine w919496.w088851 (h.v089270 hf c.disjoint.symm) ?_
  have h₁ := w919496.w391512 e f
  have h₂ := w919496.w391512 e e'
  rw [c.sup_eq_top, c.inf_eq_bot] at h₁
  rw [h.isCompl.sup_eq_top, h.isCompl.inf_eq_bot] at h₂
  linarith

theorem v034485 (h : v088131 K e e') (g : v088131 K f f') (le : e ≤ f) : f' ≤ e' :=
  h.v089270 g.mem' (g.isCompl.disjoint.symm.mono_right le)

theorem v594710 (h : v088131 K e e') {S T : L} (hS : S ∈ K) (hT : T ∈ K) : (S ⊔ T) ⊓ e = S ⊓ e ⊔ T ⊓ e := by
  have split : S ⊔ T = (S ⊓ e ⊔ T ⊓ e) ⊔ (S ⊓ e' ⊔ T ⊓ e') := by
    rw [sup_sup_sup_comm, ← h.cut S hS, ← h.cut T hT]
  rw [split, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (h.isCompl.disjoint.symm.mono_left (sup_le inf_le_right inf_le_right)).eq_bot, sup_bot_eq]

theorem v467638 (h : v088131 K e e') (g : v088131 K f f') : v088131 K (e ⊓ f) (e' ⊔ f') := by
  have part : (e' ⊔ f') ⊓ e = f' ⊓ e := by
    rw [h.v594710 h.mem' g.mem', h.isCompl.symm.inf_eq_bot, bot_sup_eq]
  have cut : ∀ S ∈ K, S = S ⊓ (e ⊓ f) ⊔ S ⊓ (e' ⊔ f') := fun S hS => by
    refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    calc S = (S ⊓ e ⊓ f ⊔ S ⊓ e ⊓ f') ⊔ S ⊓ e' := by rw [← g.cut _ (K.inf_mem hS h.mem), ← h.cut S hS]
      _ ≤ _ := sup_le (sup_le_sup (inf_assoc ..).le (inf_le_inf inf_le_left le_sup_right))
        (le_sup_of_le_right (inf_le_inf_left S le_sup_left))
  refine ⟨K.inf_mem h.mem g.mem, K.sup_mem h.mem' g.mem', .of_eq ?_ ?_, cut⟩
  · rw [inf_comm, ← inf_assoc, part, inf_right_comm, g.isCompl.symm.inf_eq_bot, bot_inf_eq]
  · have top : ⊤ ∈ K := h.isCompl.sup_eq_top ▸ K.sup_mem h.mem h.mem'
    simpa only [top_inf_eq] using (cut ⊤ top).symm

theorem v479243 (h : v088131 K e e') (g : v088131 K f f') : v088131 K (e ⊔ f) (e' ⊓ f') := (h.symm.v467638 g.symm).symm

theorem v258959 (closed : w919496.v510590 (K : Set L) ⊆ K) {e e' : ℕ → L} (h : ∀ n, v088131 K (e n) (e' n))
    (mono : Monotone e) : v088131 K (⨆ n, e n) (⨅ n, e' n) := by
  have anti : Antitone e' := fun m n l => (h m).v034485 (h n) (mono l)
  have compl : IsCompl (⨆ n, e n) (⨅ n, e' n) := by
    refine .of_eq ?_ ?_
    · rw [inf_comm, w694147.w140345 mono.directed_le, iSup_eq_bot]
      exact fun n => ((h n).isCompl.disjoint.symm.mono_left (iInf_le _ n)).eq_bot
    · rw [w694147.w274495 anti.directed_ge, iInf_eq_top]
      exact fun n => ((h n).isCompl.codisjoint.mono_left (le_iSup _ n)).eq_top
  refine ⟨closed fun ε hε => ?_, closed fun ε hε => ?_, compl, fun S hS => (w590801 compl.disjoint).2 ?_⟩
  · obtain ⟨n, hn⟩ := ((w694147.w446637 mono).eventually_const_lt (sub_lt_self _ hε)).exists
    exact ⟨e n, (h n).mem, by rw [w919496.w640794, w919496.w217093 (le_iSup e n)]; linarith⟩
  · obtain ⟨n, hn⟩ := ((w694147.w630051 anti).eventually_lt_const (lt_add_of_pos_right _ hε)).exists
    exact ⟨e' n, (h n).mem', by rw [w919496.w217093 (iInf_le e' n)]; linarith⟩
  · have up := w694147.w446637 (a := fun n => S ⊓ e n) fun _ _ l => inf_le_inf_left S (mono l)
    have down := w694147.w630051 (a := fun n => S ⊓ e' n) fun _ _ l => inf_le_inf_left S (anti l)
    rw [w694147.w140345 mono.directed_le, inf_iInf]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (w590801 (h n).isCompl.disjoint).1
      ((h n).cut S hS)) (up.add down)
end v088131

def v499040 (K : Sublattice L) : Sublattice L where
  carrier := {e | ∃ e', v088131 K e e'}
  supClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.v479243 g⟩
  infClosed' := fun _ ⟨_, h⟩ _ ⟨_, g⟩ => ⟨_, h.v467638 g⟩

theorem w565072 (closed : w919496.v510590 (K : Set L) ⊆ K) {e : ℕ → L} (h : ∀ n, e n ∈ v499040 K)
    (anti : Antitone e) : ⨅ n, e n ∈ v499040 K := by
  choose e' he using h
  exact ⟨_, (v088131.v258959 closed (fun n => (he n).symm) fun m n l => (he n).v034485 (he m) (anti l)).symm⟩

theorem w074174.{u} {L : Type u} [w694147 L] {K : Sublattice L} (hb : ⊥ ∈ K) (ht : ⊤ ∈ K)
    (closed : w919496.v510590 (K : Set L) ⊆ K) : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (C : w420018 Ω L),
      (∀ e ∈ v499040 K, ∃ E, MeasurableSet E ∧ C.cell E = e) ∧ ∀ S ∈ K, C.w911999 S := by
  let _ : BoundedOrder (v499040 K) := Subtype.boundedOrder ⟨_, (v088131.top hb ht).symm⟩ ⟨_, v088131.top hb ht⟩
  let _ : DistribLattice (v499040 K) := .ofInfSupLe fun a b c => by
    obtain ⟨_, ha⟩ := a.2
    obtain ⟨_, hb⟩ := b.2
    obtain ⟨_, hc⟩ := c.2
    change a.1 ⊓ (b.1 ⊔ c.1) ≤ a.1 ⊓ b.1 ⊔ a.1 ⊓ c.1
    rw [inf_comm, ha.v594710 hb.mem hc.mem, inf_comm a.1, inf_comm a.1]
  have : ComplementedLattice (v499040 K) := ⟨fun ⟨e, e', h⟩ => ⟨⟨e', e, h.symm⟩,
    .of_eq (Subtype.ext h.isCompl.inf_eq_bot) (Subtype.ext h.isCompl.sup_eq_top)⟩⟩
  let _ := DistribLattice.booleanAlgebraOfComplemented (v499040 K)
  let ι : BoundedLatticeHom (v499040 K) L := ⟨⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl⟩
  obtain ⟨C, basic_eq, range⟩ := w976293 (ι := ι) Subtype.val_injective fun b mono => by
    choose e' he using fun n => (b n).2
    exact ⟨⟨_, _, v088131.v258959 closed he mono⟩, rfl⟩
  refine ⟨_, _, C, fun e he => ⟨_, w534164 (⟨e, he⟩ : v499040 K), basic_eq _⟩, fun S hS E hE => ?_⟩
  obtain ⟨⟨e, e', he⟩, h₁⟩ := range E
  obtain ⟨⟨f, f', hf⟩, h₂⟩ := range Eᶜ
  have compl := C.w966704 hE
  rw [h₁, h₂] at compl ⊢
  exact he.w252814 hf.mem compl ▸ he.cut S hS

end w357961.w748590
