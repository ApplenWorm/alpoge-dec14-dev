module

public import P.M30984
public import P.M89363
import P.M00706

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ}

theorem w105072 [Fact p.Prime] (a : ℕ) (u : w617383 p m) : v481252 (w519805 a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : w234091 p m) a, (w519805 a u).1 v = v := fun v w573381 => by
    rw [w892202, w705900.1 w573381, zero_smul, add_zero]
  refine le_antisymm ?_ fun v w573381 => ⟨v, w573381, fix v w573381⟩
  rintro _ ⟨v, w573381, rfl⟩
  exact (fix v w573381).symm ▸ w573381

theorem w732298 (a : ℕ) (u : w617383 p m) : (w519805 a u).1 (v663444 a) = v663444 a + u.erase a := by
  rw [w892202, Finsupp.single_eq_same, one_smul]

theorem w996551 (a : ℕ) (u : w617383 p m) : w519805 a (u.erase a) = w519805 a u := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [w892202, w892202, Finsupp.erase_idem]

structure w516264 (π : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m) : Prop where
  idem : ∀ v, π (π v) = π v
  w278090 : ∀ᶠ l in atTop, π (v663444 l) = v663444 l
  centre : π (v663444 0) = v663444 0
  coord : ∀ v, π v 0 = v 0

namespace w516264
variable {π : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m} (h : w516264 π)
include h

theorem v384681 (v : w617383 p m) : v - π v ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, h.idem, sub_self]

theorem v538817 : IsCompl (LinearMap.ker π) (LinearMap.range π) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rintro _ w573381 ⟨w, rfl⟩
    rw [← h.idem w]; exact w573381
  · exact Submodule.mem_sup.2 ⟨_, h.v384681 v, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩

theorem w601521 : w415338 (LinearMap.range π) := h.w278090.mono fun _ hl => ⟨_, hl⟩

theorem v391256 : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.w278090
  refine Submodule.fg_def.2 ⟨(fun l => v663444 l - π (v663444 l)) '' Set.Iio d, (Set.finite_Iio d).image _, ?_⟩
  refine le_antisymm (Submodule.span_le.2 ?_) fun v w573381 => ?_
  · rintro _ ⟨l, -, rfl⟩
    exact h.v384681 _
  have key : ∀ v, v - π v ∈ Submodule.span (ZMod (p ^ (m + 1))) ((fun l => v663444 l - π (v663444 l)) '' Set.Iio d) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w w573381 hw => rw [map_add, add_sub_add_comm]; exact add_mem w573381 hw
    | single l c =>
      rw [← Finsupp.smul_single_one, π.map_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rcases lt_or_ge l d with hl | hl
      · exact Submodule.subset_span ⟨l, hl, rfl⟩
      · rw [hd l hl, sub_self]; exact zero_mem _
  simpa [LinearMap.mem_ker.1 w573381] using key v

theorem w764814 {v : w617383 p m} (w573381 : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord v, LinearMap.mem_ker.1 w573381, Finsupp.zero_apply]

theorem w916807 (v : w617383 p m) : π (v663444 0 + v.erase 0) = v663444 0 + (π v).erase 0 := by
  have e : ∀ w : w617383 p m, w.erase 0 = w - w 0 • v663444 0 := fun w => by
    rw [Finsupp.smul_single_one, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  rw [e, e, map_add, map_sub, π.map_smul, h.centre, h.coord]

theorem w079363 (x : w617383 p m) : v657442 x ⊔ LinearMap.ker π = v657442 (π x) ⊔ LinearMap.ker π := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, h.v384681 x, add_sub_cancel _ _⟩
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, neg_mem (h.v384681 x), by abel⟩

theorem w021669 {x : w617383 p m} (hx : x 0 = 1) : Disjoint (v657442 x) (LinearMap.ker π) := by
  refine Submodule.disjoint_def.2 fun v w573381 hv' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 w573381
  have hc : c = 0 := by simpa [hx] using h.w764814 hv'
  rw [hc, zero_smul]
end w516264

theorem w652103 {β : Type} (𝔴 : List (w617383 p m × β)) :
    ∃ π : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m, w516264 π ∧ ∃ z : List ((w617383 p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧ ∀ q ∈ z, q.2 ≠ 0 ∧ π (v663444 q.2) = q.1.1.erase 0 := by
  classical
  obtain ⟨d, d0, hd⟩ : ∃ d, 0 < d ∧ ∀ l ∈ 𝔴, ∀ n, d ≤ n → l.1 n = 0 := by
    refine ⟨((𝔴.map Prod.fst).toFinset.biUnion Finsupp.support).sup id + 1, Nat.succ_pos _, fun l hl n hn => ?_⟩
    by_contra w713276
    have : n ∈ (𝔴.map Prod.fst).toFinset.biUnion Finsupp.support :=
      Finset.mem_biUnion.2 ⟨l.1, List.mem_toFinset.2 (List.mem_map_of_mem hl), Finsupp.mem_support_iff.2 w713276⟩
    exact absurd (Finset.le_sup (f := id) this) (not_le.2 hn)
  let f : ℕ → w617383 p m := fun n => if h : d ≤ n ∧ n - d < 𝔴.length then (𝔴[n - d]'h.2).1.erase 0 else v663444 n
  let π : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m := Finsupp.linearCombination _ f
  have w298430 : ∀ n, π (v663444 n) = f n := fun n => by simp [π]
  have low : ∀ v : w617383 p m, (∀ n, d ≤ n → v n = 0) → π v = v := fun v w573381 => by
    conv_rhs => rw [← v.sum_single]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    have : ¬ d ≤ n := fun e => Finsupp.mem_support_iff.1 hn (w573381 n e)
    simp [f, this]
  refine ⟨π, ⟨fun v => ?_, ?_, ?_, fun v => ?_⟩, 𝔴.zipIdx d, List.zipIdx_map_fst _ _, ?_, fun q hq => ?_⟩
  · refine LinearMap.congr_fun (f := π ∘ₗ π) (g := π) (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (π (v663444 n)) = π (v663444 n)
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · refine low _ fun k hk => ?_
      rw [w298430]
      simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_ne (d0.trans_le hk).ne']
      exact hd _ (List.getElem_mem _) k hk
    · have : π (v663444 n) = v663444 n := by rw [w298430]; exact dite_eq_right hn
      rw [this, this]
  · refine (eventually_ge_atTop (d + 𝔴.length)).mono fun n hn => ?_
    rw [w298430]; exact dite_eq_right (by omega)
  · rw [w298430]; exact dite_eq_right (by omega)
  · refine LinearMap.congr_fun (f := Finsupp.lapply 0 ∘ₗ π) (g := Finsupp.lapply 0)
      (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (v663444 n) 0 = v663444 n 0
    rw [w298430]
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · simp only [f, dite_eq_right hn]
  · rw [List.zipIdx_map_snd]; exact List.nodup_range'
  · obtain ⟨h₁, h₂, h₃⟩ := List.mem_zipIdx (x := q.1) (i := q.2) hq
    refine ⟨by omega, ?_⟩
    rw [w298430, h₃]; exact dite_eq_left ⟨h₁, by omega⟩

theorem w638919 {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  induction h with
  | nil => exact fun z e => ⟨z, .refl _, e⟩
  | cons x _ ih =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨z', hz, rfl⟩ := ih z e₁
    exact ⟨a :: z', hz.cons a, rfl⟩
  | swap x y l =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨b, z, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₁
    exact ⟨b :: a :: z, .swap _ _ _, rfl⟩
  | trans _ _ ih ih' =>
    intro z e
    obtain ⟨z', hz, e'⟩ := ih z e
    obtain ⟨w855427, hz', e''⟩ := ih' z' e'
    exact ⟨w855427, hz.trans hz', e''⟩

namespace w816164
variable {K : Type} [Field K] {M : w322504.{0} K} {n : w816164 M} {u u₀ v v₀ : (v879065 M)ˣ}
def w698788 (n : w816164 M) (u u₀ : (v879065 M)ˣ) : Prop := n.v755777 u.1 u₀.1 ∧ n.v755777 u⁻¹.1 u₀⁻¹.1
theorem w698788.v122109 : n.w698788 1 1 := ⟨v755777.v122109, v755777.v122109⟩
theorem w698788.v308409 (h : n.w698788 u u₀) : n.w698788 u⁻¹ u₀⁻¹ := ⟨h.2, h.1⟩
theorem w698788.mul (h : n.w698788 u u₀) (h' : n.w698788 v v₀) : n.w698788 (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, by rw [mul_inv_rev, mul_inv_rev]; exact h'.2.mul h.2⟩
end w816164

namespace w248723
variable [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

theorem w991724 (v : w617383 p m) : X.w677758 (w519805 0 v) (X.w110838 0) = X.v836415 v := by
  rw [← X.w571133, X.w456032 (w105072 0 v) (w732298 0 v), Finsupp.erase_zero, map_zero, add_zero]

theorem w879110 (v : w617383 p m) : X.a (w519805 0 v) • X.ζ (v657442 (v663444 0)) = (X.v836415 v).up := by
  rw [X.w217645 _ (.inl (Submodule.fg_span_singleton _)), w002690, Set.image_singleton, w732298]; rfl

theorem w118856 (a : ℕ) (u : w617383 p m) (D : ℕ) (t : w702044 p) : X.w868153 a (u.erase a) D t = X.w868153 a u D t := by
  rw [w868153, w868153, w996551]

theorem w136076 (D : ℕ) (𝔴 : List (w617383 p m × w702044 p)) : X.w857491 D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.w857491 D 𝔴 := by
  simp only [w857491, w942977, List.map_map, Function.comp_def, w118856]

variable {π : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m} (h : w516264 π)
def w665050 : w816164 Ω := X.w883369 h.v391256 h.w601521 h.v538817

theorem w883973 (v : w617383 p m) : (X.w665050 h).w832109 (X.v836415 v).up (X.v836415 (π v)).up := by
  have one : ∀ w : w617383 p m, (v663444 0 + w.erase 0 : w617383 p m) 0 = 1 := fun w => by simp
  have fg : ∀ x : w617383 p m, w480725 (v657442 x) := fun x => .inl (Submodule.fg_span_singleton _)
  change (X.w665050 h).w832109 (X.ζ (v657442 _)) (X.ζ (v657442 _))
  refine .w607196 (X.w635643 _ _ _ (fg _) ?_) ((X.w972567 (one _)).trans (X.w972567 (one _)).symm) ?_
  · refine le_antisymm (le_sup_of_le_right (le_inf le_rfl ?_)) (sup_le inf_le_left inf_le_left)
    exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, h.w916807 v⟩
  · change _ ⊞₂ X.ζ (LinearMap.ker π) = _ ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.w470989 (fg _) (.inl h.v391256) (h.w021669 (one _)),
      ← X.w470989 (fg _) (.inl h.v391256) (h.w021669 (one _)), h.w079363, h.w916807]

theorem w950390 (v : w617383 p m) : (X.w665050 h).w832109 (X.v836415 v).w807418 (X.v836415 (π v)).w807418 := by
  have le : LinearMap.ker π ≤ hyp 1 0 := fun w hw => w705900.2 (h.w764814 hw)
  refine .w574338 (x := X.ζ (hyp 1 0)) (X.w635643 _ _ _ (.inr (w995239 1 0)) ?_)
  rw [inf_eq_right.2 le, inf_comm, ← sup_inf_assoc_of_le _ le, h.v538817.sup_eq_top, top_inf_eq]

theorem w018396 (v : w617383 p m) (f : ℝ → w702044 p) : (X.w665050 h).v755777 ((X.v836415 v).v688623 f) ((X.v836415 (π v)).v688623 f) := by
  have w990904 : (X.v836415 v).w746031 (X.ζ (LinearMap.ker π)) :=
    X.w147110 v (.inl h.v391256) fun _ hw => w705900.2 (h.w764814 hw)
  exact w816164.v755777.v688623 (m := X.w665050 h) w990904 (X.w883973 h v) (X.w950390 h v) f

theorem w490114 (v : w617383 p m) (D : ℕ) (t : (w702044 p)ˣ) :
    (X.w665050 h).w698788 ((X.v836415 v).tor p D t) ((X.v836415 (π v)).tor p D t) :=
  ⟨X.w018396 h v _, by rw [← map_inv, ← map_inv]; exact X.w018396 h v _⟩
end w248723

end w357961.w560388
