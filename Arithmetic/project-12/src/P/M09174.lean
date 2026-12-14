module

public import P.M58991
public import P.M21712

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

theorem w919496.w113165 {L : Type*} [Lattice L] [w919496 L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, w573381⟩ := w919496.v482028 dir ne
    ⟨val x, Set.forall_mem_image.2 fun a ha => w919496.w472769 (h.1 ha)⟩
  obtain rfl : b = x := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := w573381.exists_between (sub_lt_self _ hε)
  exact ⟨n, hn, sub_lt_comm.1 lt⟩

namespace v556251
variable {T : v556251}

structure v240138 (T : v556251) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.v992012 n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  w857491 : ∀ n ∈ P, ∀ ϑ, T.w857491 ϑ n ∈ P
  ne : P.Nonempty

theorem w847797 : T.o ∈ T.L Unit := w972527 T.o ▸ T.w217317 Unit
theorem w323218 : T.o ∈ T.C Unit := T.w455080 Unit w847797

theorem v992012.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.v992012 n φ) (le : φ ≤ φ') : T.v992012 n φ' :=
  ⟨(w884251 le w323218).trans h.1, h.2.trans (w884251 (neg_le_neg le) w323218)⟩

theorem w533828 {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι)
    (h : S' ≤ S) : (T.rel S S').toReal = T.tow738040.w907786 S - T.tow738040.w907786 S' := by
  rw [← w629995 hS hS', v498322, T.w644840 h, ENNReal.toReal_zero, sub_zero]

theorem w488223 (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.w857491 (-s) x.pt.1 := by
  rw [T.w056433, neg_neg]
  rfl

theorem w696799.w786141 {Γ : Type} [Group Γ] (a : T.w696799 Γ) (g : Γ) {I ι : Type} [Fintype ι] {f : I → T.Sub ι}
    {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι) (h : IsLUB (Set.range f) n)
    (h' : IsLUB (Set.range fun i => a.app g (f i)) n') : n' = a.app g n := by
  have back : a.app g (a.app g⁻¹ n') = n' := by rw [← a.mul _ _ _ hn', mul_inv_cancel, a.one _ hn']
  refine le_antisymm (h'.2 (Set.forall_mem_range.2 fun i => (a.v171196 g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  rw [← back]
  refine (a.v171196 g hn (a.mem _ _ hn')).2 (h.2 (Set.forall_mem_range.2 fun i => ?_))
  exact (a.v171196 g (hf i) (a.mem _ _ hn')).1 (back.symm ▸ h'.1 ⟨i, rfl⟩)

namespace v240138
variable {P : Set (T.Sub Unit)} (h : T.v240138 P)
include h

theorem v144617 {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.w857491 (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, h₀, w797214⟩ := ne
  obtain ⟨φ₀, hφ₀⟩ := h.bdd n₀ h₀
  obtain ⟨ψ, w338115, hψ, w807459⟩ : ∃ ψ, 0 < ψ ∧ φ ≤ ψ ∧ φ₀ ≤ ψ :=
    ⟨max (max φ φ₀) 1, lt_max_of_lt_right one_pos, by simp, by simp⟩
  have bdd : ∀ n, n₀ ≤ n → n ≤ x.pt.1 → T.v992012 n ψ := fun n h₁ h₂ =>
    ⟨(w884251 w807459 w323218).trans (hφ₀.1.trans h₁), (h₂.trans hφ).trans (w884251 (neg_le_neg hψ) w323218)⟩
  let D : Set (T.L Unit) := {n | n.1 ∈ P ∧ n₀ ≤ n.1 ∧ n.1 ≤ x.pt.1}
  have dir : DirectedOn (· ≤ ·) D := fun a ha b hb =>
    ⟨a ⊔ b, ⟨h.sup _ ha.1 _ hb.1, ha.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1), sup_le ha.2.2 hb.2.2⟩,
      le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := by
    refine ⟨fun a ha => ha.2.2, fun b hb => lub b fun n hn le => ?_⟩
    have mem : (⟨n ⊔ n₀, h.mem _ (h.sup _ hn _ h₀)⟩ : T.L Unit) ∈ D := ⟨h.sup _ hn _ h₀, le_sup_right, sup_le le w797214⟩
    exact (le_sup_left : n ≤ n ⊔ n₀).trans (hb mem)
  have w016589 : D.Nonempty := ⟨⟨n₀, h.mem _ h₀⟩, h₀, le_rfl, w797214⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, ⟨hn, low, up⟩, lt⟩ :=
    w919496.w113165 dir w016589 isLUB (by positivity : 0 < ε ^ 2 / (4 * ψ))
  obtain ⟨x', hx'⟩ := v950857 n.2 (bdd _ low up)
  rw [← hx'] at hn low up
  refine ⟨x', hn, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  refine (w159966 x x' (bdd _ w797214 le_rfl) (bdd _ low up)).trans_lt ?_
  rw [T.w644840 up, w533828 x.pt.2 x'.pt.2 up, ENNReal.toReal_zero, add_zero,
    ← lt_div_iff₀' (by positivity), hx']
  exact lt

theorem w420084 {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    w281695 x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := v887503.w698889 x x' hτ
  have mem : ∀ s : ℝ, (w529494.shift (τ * s) x.pt ⊓ w529494.shift (-(1 - τ) * s) x'.pt).1 ∈ P := fun s =>
    h.inf _ (w488223 (τ * s) x ▸ h.w857491 _ hx _) _ (w488223 (-(1 - τ) * s) x' ▸ h.w857491 _ hx' _)
  refine h.v144617 (φ := max φ φ') ?_ ⟨_, mem 0, lub.1 ⟨0, rfl⟩⟩ fun b hb => lub.2 ?_
  · refine @lub.2 ⟨_, w366062 _ w847797⟩ ?_
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · have := x.w728060 (mul_nonpos_of_nonneg_of_nonpos hτ.1 hs)
      simp only [w529494.w535229] at this
      exact (inf_le_left.trans this).trans (hφ.mono (le_max_left _ _)).2
    · have := x'.w728060 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) hs)
      simp only [w529494.w535229] at this
      exact (inf_le_right.trans this).trans (hφ'.mono (le_max_right _ _)).2
  · rintro _ ⟨s, rfl⟩
    exact hb _ (mem s) (lub.1 ⟨s, rfl⟩)

theorem w560508 : w248633 (closure {x : T.X | x.pt.1 ∈ P}) := by
  refine ⟨isClosed_closure, ?_, ?_⟩
  · intro x hx x' hx' τ hτ
    obtain ⟨a, ha, w936408⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨a', ha', w251959⟩ := mem_closure_iff_seq_limit.1 hx'
    exact isClosed_closure.mem_of_tendsto (w056797 w936408 w251959 tendsto_const_nhds (fun _ => hτ) hτ)
      (.of_forall fun i => h.w420084 (ha i) (ha' i) hτ)
  · obtain ⟨n, hn⟩ := h.ne
    obtain ⟨φ, hφ⟩ := h.bdd n hn
    obtain ⟨x, hx⟩ := v950857 (h.mem n hn) hφ
    exact ⟨x, subset_closure (hx ▸ hn :)⟩

theorem w626733 {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P}) (h0 : T.tow738040.w907786 x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.tow738040.w907786 x'.pt.1 = 0} := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 hx
  have rank : w529494.rank (T.L Unit) = 1 := Nat.cast_one
  have w907786 : Tendsto (fun i => (a i).w907786) atTop (𝓝 0) := h0 ▸ (v887503.w383946.tendsto x).comp lim
  refine mem_closure_of_tendsto (f := fun i => (a i).shift (-(a i).w907786)) (b := atTop) ?_ (.of_forall fun i => ⟨?_, ?_⟩)
  · refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using w907786.abs))
    refine (sq_le_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
    rw [dist_comm, v887503.w267539, rank]
    simp
  · exact (w488223 _ _ ▸ h.w857491 _ (ha i) _ :)
  · change ((a i).shift (-(a i).w907786)).w907786 = 0
    rw [v887503.w645241, rank, mul_one, add_neg_cancel]
end v240138

end v556251
end w357961
