module

public import P.M30984
public import P.M89363
import P.M00706
import P.M18057

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ}

theorem w105072 [Fact p.Prime] (a : ℕ) (u : w617383 p m) : v481252 (w519805 a u) (hyp 1 a) = hyp 1 a :=
  w454582 fun v => by simp [w705900, w892202]

theorem w996551 (a : ℕ) (u : w617383 p m) : w519805 a (u.erase a) = w519805 a u :=
  Subtype.ext (LinearEquiv.ext fun v => by simp [w892202])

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

theorem v538817 : IsCompl (LinearMap.ker π) (LinearMap.range π) :=
  (LinearMap.IsIdempotentElem.isCompl (LinearMap.ext h.idem)).symm

theorem w601521 : w415338 (LinearMap.range π) := h.w278090.mono fun _ hl => ⟨_, hl⟩

theorem v391256 : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.w278090
  rw [LinearMap.IsIdempotentElem.ker_eq_range_one_sub (LinearMap.ext h.idem),
    LinearMap.range_eq_map,
    ← Finsupp.basisSingleOne.span_eq, Submodule.map_span, ← Set.range_comp]
  refine Submodule.fg_span ((((Set.finite_Iio d).image fun l => (1 - π) (v663444 l)).insert 0).subset ?_)
  rintro _ ⟨l, rfl⟩
  rcases lt_or_ge l d with hl | hl
  · exact Or.inr ⟨l, hl, rfl⟩
  · exact Or.inl (show v663444 l - π (v663444 l) = 0 from sub_eq_zero.2 (hd l hl).symm)

theorem w764814 {v : w617383 p m} (w573381 : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord, LinearMap.mem_ker.1 w573381, Finsupp.zero_apply]

private theorem w143585 : LinearMap.ker π ≤ hyp 1 0 := fun _ w573381 => w705900.2 (h.w764814 w573381)

theorem w916807 (v : w617383 p m) : π (v663444 0 + v.erase 0) = v663444 0 + (π v).erase 0 := by
  have e (w : w617383 p m) : w.erase 0 = w - w 0 • v663444 0 := by
    rw [Finsupp.smul_single_one]
    exact eq_sub_of_add_eq' (Finsupp.single_add_erase 0 w)
  rw [e, e, map_add, map_sub, map_smul, h.centre, h.coord]

theorem w079363 (x : w617383 p m) : v657442 x ⊔ LinearMap.ker π = v657442 (π x) ⊔ LinearMap.ker π := by
  have k := h.v384681 x
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (π x)) k
  · simpa using Submodule.sub_mem_sup (Submodule.mem_span_singleton_self x) k

theorem w021669 {x : w617383 p m} (hx : x 0 = 1) : Disjoint (v657442 x) (LinearMap.ker π) := by
  rw [Submodule.disjoint_def]
  rintro _ hy hk
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have := h.w764814 hk
  simp_all
end w516264

theorem w652103 {β : Type} (𝔴 : List (w617383 p m × β)) :
    ∃ π : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m, w516264 π ∧ ∃ z : List ((w617383 p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧
        ∀ q ∈ z, q.2 ≠ 0 ∧ π (v663444 q.2) = q.1.1.erase 0 := by
  obtain ⟨d, d0, lt⟩ : ∃ d, 0 < d ∧ ∀ q ∈ 𝔴, ∀ j ∈ q.1.support, j < d :=
    ⟨(𝔴.map fun q => q.1.support.sup id).sum + 1, Nat.succ_pos _, fun q hq j hj => Nat.lt_succ_of_le
      ((Finset.le_sup (f := id) hj).trans (List.le_sum_of_mem (List.mem_map_of_mem hq)))⟩
  let f : ℕ → w617383 p m := fun k =>
    if h : d ≤ k ∧ k - d < 𝔴.length then (𝔴[k - d]'h.2).1.erase 0 else v663444 k
  let π := Finsupp.linearCombination (ZMod (p ^ (m + 1))) f
  have w298430 (k : ℕ) : π (v663444 k) = f k := by simp [π]
  have fix (v : w617383 p m) (w573381 : ∀ j ∈ v.support, j < d) : π v = v := by
    conv_rhs => rw [← v.sum_single]
    exact Finsupp.sum_congr fun j hj => by simp [f, (w573381 j hj).not_ge]
  have cases (k : ℕ) (c : d ≤ k ∧ k - d < 𝔴.length) : f k = (𝔴[k - d]'c.2).1.erase 0 :=
    dite_eq_left c
  have idem (k : ℕ) : π (π (v663444 k)) = π (v663444 k) := by
    rw [w298430]
    by_cases c : d ≤ k ∧ k - d < 𝔴.length
    · rw [cases k c]
      refine fix _ fun j hj => lt _ (List.getElem_mem c.2) j ?_
      rw [Finsupp.support_erase] at hj
      exact Finset.mem_of_mem_erase hj
    · rw [show f k = v663444 k from dite_eq_right c, w298430, show f k = v663444 k from dite_eq_right c]
  have coord (k : ℕ) : π (v663444 k) 0 = v663444 k 0 := by
    rw [w298430]
    by_cases c : d ≤ k ∧ k - d < 𝔴.length
    · rw [cases k c, Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · rw [show f k = v663444 k from dite_eq_right c]
  have w576380 : π ∘ₗ π = π := Finsupp.lhom_ext' fun k => LinearMap.ext_ring (idem k)
  have coord' : Finsupp.lapply 0 ∘ₗ π = Finsupp.lapply 0 :=
    Finsupp.lhom_ext' fun k => LinearMap.ext_ring (coord k)
  refine ⟨π, ⟨LinearMap.congr_fun w576380,
    eventually_atTop.2 ⟨d + 𝔴.length, fun l hl => (w298430 l).trans (dite_eq_right (by omega))⟩,
    (w298430 0).trans (dite_eq_right (by omega)), LinearMap.congr_fun coord'⟩,
    𝔴.zipIdx d, List.zipIdx_map_fst .., ?_, fun q hq => ?_⟩
  · rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  · obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hq
    exact ⟨by omega, (w298430 _).trans ((cases _ ⟨h1, by omega⟩).trans (by rw [h3]))⟩

theorem w638919 {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  rintro z rfl
  obtain ⟨z', e, hz⟩ := (congrFun₂ (List.eq_map_comp_perm f) l' z).mpr h.symm
  exact ⟨z', hz.symm, e.symm⟩

namespace w816164
variable {K : Type} [Field K] {M : w322504.{0} K} {n : w816164 M} {u u₀ v v₀ : (v879065 M)ˣ}
def w698788 (n : w816164 M) (u u₀ : (v879065 M)ˣ) : Prop := n.v755777 u.1 u₀.1 ∧ n.v755777 u⁻¹.1 u₀⁻¹.1
theorem w698788.v122109 : n.w698788 1 1 := ⟨.v122109, .v122109⟩
theorem w698788.v308409 (h : n.w698788 u u₀) : n.w698788 u⁻¹ u₀⁻¹ := ⟨h.2, by simpa only [inv_inv] using h.1⟩
theorem w698788.mul (h : n.w698788 u u₀) (h' : n.w698788 v v₀) : n.w698788 (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, h'.2.mul h.2⟩
end w816164

namespace w248723
variable [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

theorem w991724 (v : w617383 p m) : X.w677758 (w519805 0 v) (X.w110838 0) = X.v836415 v := by
  rw [← w571133, X.w456032 (w105072 0 v) (w586894 0 v), Finsupp.erase_zero, map_zero,
    add_zero]

theorem w879110 (v : w617383 p m) : X.a (w519805 0 v) • X.ζ (v657442 (v663444 0)) = (X.v836415 v).up := by
  rw [X.w217645 _ (.inl (Submodule.fg_span_singleton _)), w650187, w586894]
  rfl

theorem w136076 (D : ℕ) (𝔴 : List (w617383 p m × w702044 p)) :
    X.w857491 D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.w857491 D 𝔴 := by
  simp [w857491, w942977, w868153, w996551, Function.comp_def]

variable {π : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m} (h : w516264 π)
def w665050 : w816164 Ω := X.w883369 h.v391256 h.w601521 h.v538817

theorem w883973 (v : w617383 p m) : (X.w665050 h).w832109 (X.v836415 v).up (X.v836415 (π v)).up := by
  have one (w : w617383 p m) : (v663444 0 + w.erase 0 : w617383 p m) 0 = 1 := by simp
  have ad (w : w617383 p m) : w480725 (v657442 w) := .inl (Submodule.fg_span_singleton w)
  have e := h.w916807 v
  refine .w607196 (X.w635643 _ _ _ (ad _) ?_)
    ((X.w972567 (one v)).trans (X.w972567 (one _)).symm) ?_
  · have hN : v657442 (v663444 0 + (π v).erase 0) ≤ LinearMap.range π :=
      (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, e⟩
    rw [inf_eq_left.2 hN, sup_eq_right.2 inf_le_left]
  · change X.ζ (v657442 _) ⊞₂ X.ζ (LinearMap.ker π) = X.ζ (v657442 _) ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.w470989 (ad _) (.inl h.v391256) (h.w021669 (one v)),
      ← X.w470989 (ad _) (.inl h.v391256) (h.w021669 (one _)), h.w079363, e]

theorem w950390 (v : w617383 p m) : (X.w665050 h).w832109 (X.v836415 v).w807418 (X.v836415 (π v)).w807418 := by
  refine .w574338 (X.w635643 _ _ _ (.inr ((eventually_gt_atTop 0).mono fun _ hl =>
    w705900.2 (Finsupp.single_eq_of_ne (by omega)))) ?_)
  rw [inf_eq_right.2 h.w143585, inf_comm, ← sup_inf_assoc_of_le _ h.w143585,
    h.v538817.sup_eq_top, top_inf_eq]

theorem w018396 (v : w617383 p m) (f : ℝ → w702044 p) : (X.w665050 h).v755777 ((X.v836415 v).v688623 f) ((X.v836415 (π v)).v688623 f) :=
by
  have k : (X.v836415 v).w746031 (X.w665050 h).up := X.w147110 v (.inl h.v391256) h.w143585
  exact w816164.v755777.v688623 k (X.w883973 h v) (X.w950390 h v) f

theorem w490114 (v : w617383 p m) (D : ℕ) (t : (w702044 p)ˣ) :
    (X.w665050 h).w698788 ((X.v836415 v).tor p D t) ((X.v836415 (π v)).tor p D t) := by
  rw [w816164.w698788, ← map_inv, ← map_inv, w816164.w808315, w816164.w808315, w816164.w808315, w816164.w808315]
  exact ⟨X.w018396 h v _, X.w018396 h v _⟩
end w248723

end w357961.w560388
