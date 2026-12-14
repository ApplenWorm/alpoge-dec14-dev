module

public import P.M58991
public import P.M21712

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

theorem w919496.w113165 {L : Type*} [Lattice L] [w919496 L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, w573381⟩ :=
    v482028 dir ne ⟨val x, forall_mem_image.2 fun _ hn => w472769 (h.1 hn)⟩
  obtain rfl := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := w573381.exists_between (sub_lt_self (val b) hε)
  exact ⟨n, hn, by linarith⟩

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

theorem v992012.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.v992012 n φ) (le : φ ≤ φ') :
    T.v992012 n φ' :=
  ⟨(w884251 le w323218).trans h.1, h.2.trans (w884251 (neg_le_neg le) w323218)⟩

theorem w533828 {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι)
    (hS' : S' ∈ T.L ι) (h : S' ≤ S) :
    (T.rel S S').toReal = T.tow738040.w907786 S - T.tow738040.w907786 S' := by
  rw [w738040.w585891 (N := T.tow738040) (⟨S, hS⟩ : T.L ι) ⟨S', hS'⟩, T.w644840 h,
    ENNReal.toReal_zero, sub_zero]

theorem w488223 (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.w857491 (-s) x.pt.1 := by
  rw [T.w056433, neg_neg]; rfl

theorem w696799.w786141 {Γ : Type} [Group Γ] (a : T.w696799 Γ) (g : Γ) {I ι : Type} [Fintype ι]
    {f : I → T.Sub ι} {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι)
    (h : IsLUB (Set.range f) n) (h' : IsLUB (Set.range fun i => a.app g (f i)) n') :
    n' = a.app g n := by
  have hm := a.mem g⁻¹ n' hn'
  refine le_antisymm (h'.2 (forall_mem_range.2 fun i => (a.v171196 g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  have up : n ≤ a.app g⁻¹ n' := h.2 <| forall_mem_range.2 fun i => by
    rw [← a.v171196 g (hf i) hm, a.v886177 g hn']; exact h'.1 ⟨i, rfl⟩
  exact ((a.v171196 g hn hm).2 up).trans_eq (a.v886177 g hn')

namespace v240138
variable {P : Set (T.Sub Unit)} (h : T.v240138 P)
include h

private theorem w828406 {n : T.Sub Unit} (hn : n ∈ P) : ∃ x : T.X, x.pt.1 = n :=
  let ⟨_, hb⟩ := h.bdd n hn
  v950857 (h.mem n hn) hb

theorem v144617 {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.w857491 (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, hn₀, w797214⟩ := ne
  obtain ⟨ψ, hψ⟩ := h.bdd n₀ hn₀
  set D : Set (T.L Unit) := {m | m.1 ∈ P ∧ m ≤ x.pt}
  have dir : DirectedOn (· ≤ ·) D := fun m hm m' hm' =>
    ⟨m ⊔ m', ⟨h.sup _ hm.1 _ hm'.1, sup_le hm.2 hm'.2⟩, le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := ⟨fun _ hm => hm.2, fun b hb =>
    lub b fun n hn le => hb (a := ⟨n, h.mem n hn⟩) ⟨hn, le⟩⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hR : 0 < |φ| + |ψ| + 1 := by positivity
  set R := |φ| + |ψ| + 1
  have bdd : ∀ z : T.X, n₀ ≤ z.pt.1 → z.pt.1 ≤ x.pt.1 → T.v992012 z.pt.1 R := fun z lo hi =>
    ⟨(hψ.mono (by linarith [le_abs_self ψ, abs_nonneg φ])).1.trans lo,
      (hi.trans hφ).trans (w884251 (by linarith [le_abs_self φ, abs_nonneg ψ]) w323218)⟩
  obtain ⟨m, hm, lt⟩ := w919496.w113165 dir ⟨⟨n₀, h.mem n₀ hn₀⟩, hn₀, w797214⟩ isLUB
    (div_pos (pow_pos hε 2) (mul_pos four_pos hR))
  obtain ⟨y, hy⟩ := h.w828406 (h.sup _ hm.1 _ hn₀)
  have le : y.pt.1 ≤ x.pt.1 := hy ▸ sup_le hm.2 w797214
  have sq := w159966 x y (bdd x w797214 le_rfl) (bdd y (hy ▸ le_sup_right) le)
  rw [w533828 x.pt.2 y.pt.2 le, T.w644840 le, ENNReal.toReal_zero, add_zero] at sq
  have my := w919496.w472769 (show m ≤ y.pt from show m.1 ≤ y.pt.1 from hy ▸ le_sup_left)
  change _ ≤ 4 * R * (val x.pt - val y.pt) at sq
  have e : 4 * R * (ε ^ 2 / (4 * R)) = ε ^ 2 := by field_simp
  refine ⟨y, show y.pt.1 ∈ P from hy ▸ h.sup _ hm.1 _ hn₀,
    (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  nlinarith

theorem w420084 {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : w281695 x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := v887503.w698889 x x' hτ
  have term : ∀ s, (w529494.shift (τ * s) x.pt ⊓ w529494.shift (-(1 - τ) * s) x'.pt).1 ∈ P :=
    fun s => h.inf _ (w488223 (τ * s) x ▸ h.w857491 _ hx _) _
      (w488223 (-(1 - τ) * s) x' ▸ h.w857491 _ hx' _)
  have down : ∀ (z : T.X) {s : ℝ}, s ≤ 0 → w529494.shift s z.pt ≤ z.pt := fun z s hs =>
    (z.w728060 hs).trans_eq (w529494.w535229 _)
  have up : (w281695 x x' τ).pt ≤ x.pt ⊔ x'.pt := lub.2 <| forall_mem_range.2 fun s => by
    rcases le_total 0 s with hs | hs
    · exact inf_le_right.trans ((down x' (by nlinarith [hτ.2])).trans le_sup_right)
    · exact inf_le_left.trans ((down x (by nlinarith [hτ.1])).trans le_sup_left)
  have hM : (w281695 x x' τ).pt.1 ≤ T.w857491 (-max φ φ') T.o :=
    (show _ ≤ x.pt.1 ⊔ x'.pt.1 from up).trans <|
      sup_le (hφ.mono (le_max_left _ _)).2 (hφ'.mono (le_max_right _ _)).2
  exact h.v144617 hM ⟨_, term 0, lub.1 ⟨0, rfl⟩⟩
    fun b hb => lub.2 (forall_mem_range.2 fun s => hb _ (term s) (lub.1 ⟨s, rfl⟩))

theorem w560508 : w248633 (closure {x : T.X | x.pt.1 ∈ P}) where
  closed := isClosed_closure
  convex y hy y' hy' τ hτ := Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨z, hz, w833574⟩ := Metric.mem_closure_iff.1 hy (ε / 3) (by positivity)
    obtain ⟨z', hz', w496533⟩ := Metric.mem_closure_iff.1 hy' (ε / 3) (by positivity)
    obtain ⟨w, hw, w080424⟩ :=
      Metric.mem_closure_iff.1 (h.w420084 hz hz' hτ) (ε / 3) (by positivity)
    refine ⟨w, hw, (dist_triangle _ (w281695 z z' τ) _).trans_lt ?_⟩
    have := w232291 y y' z z' hτ
    have a₁ := mul_le_mul_of_nonneg_left w833574.le (sub_nonneg.2 hτ.2)
    have a₂ := mul_le_mul_of_nonneg_left w496533.le hτ.1
    linarith
  ne := let ⟨y, hy⟩ := h.w828406 h.ne.some_mem
    ⟨y, subset_closure (show y.pt.1 ∈ P from hy ▸ h.ne.some_mem)⟩

theorem w626733 {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P})
    (h0 : T.tow738040.w907786 x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.tow738040.w907786 x'.pt.1 = 0} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨y, hy, lt⟩ := Metric.mem_closure_iff.1 hx ε hε
  have rank : w529494.rank (T.L Unit) = 1 := Nat.cast_one
  have w907786 := v887503.w645241 (-y.w907786) y
  have sq := v887503.w267539 (-y.w907786) y x
  rw [rank, mul_one, add_neg_cancel] at w907786
  rw [rank, show x.w907786 = 0 from h0, dist_comm, dist_comm y x] at sq
  refine ⟨y.shift (-y.w907786), ⟨(w488223 _ y ▸ h.w857491 _ hy _ :), w907786⟩, ?_⟩
  nlinarith [dist_nonneg (x := x) (y := y.shift (-y.w907786)), dist_nonneg (x := x) (y := y)]

end v240138

end v556251
end w357961
