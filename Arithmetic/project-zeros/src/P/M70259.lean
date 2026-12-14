module

public import P.M27540
public import P.M68072
public import P.M80329
public import P.M18057
public import P.M22305
public import P.M72738
public import P.M92575
public import P.M39982
public import P.M30984
public import P.M61821
public import P.M94311
public import P.M01664

@[expose] public section

open Filter
noncomputable section
namespace w920300.w296662.w565755
open w357961 w357961.w560388 w357961.w080701 w920300.w296662

namespace w279704


section Swap
variable {p m : ℕ}

def w993168 (a b : ℕ) : w234091 p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun l hl => by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩

theorem w362230 (a b : ℕ) (v : w617383 p m) (l : ℕ) : (w993168 a b : w234091 p m).1 v l = v (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ v l = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]

theorem w030352 (a b l : ℕ) : (w993168 a b : w234091 p m).1 (v663444 l) = v663444 (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ _ = _
  rw [Finsupp.equivMapDomain_single]

variable {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem w494455 (l : ℕ) : Equiv.swap a b l = 0 ↔ l = 0 := by
  constructor
  · intro h
    by_contra hl
    rcases eq_or_ne l a with rfl | h₁
    · rw [Equiv.swap_apply_left] at h; exact hb h
    rcases eq_or_ne l b with rfl | h₂
    · rw [Equiv.swap_apply_right] at h; exact ha h
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at h; exact hl h
  · rintro rfl
    exact Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm

theorem w522303 (v : w617383 p m) : (w993168 a b : w234091 p m).1 v 0 = v 0 := by
  rw [w362230, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem w462888 : (w993168 a b : w234091 p m).1 (v663444 0) = v663444 0 := by
  rw [w030352, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem w354938 (u : w617383 p m) :
    w993168 a b * w519805 0 u = w519805 0 ((w993168 a b : w234091 p m).1 u) * w993168 a b := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
  have e : (w993168 a b : w234091 p m).1 (u.erase 0) = ((w993168 a b : w234091 p m).1 u).erase 0 := by
    ext l
    rw [w362230, Finsupp.erase_apply, Finsupp.erase_apply, w362230]
    by_cases hl : l = 0
    · rw [ite_eq_left hl, ite_eq_left ((w494455 ha hb l).2 hl)]
    · rw [ite_eq_right hl, ite_eq_right (mt (w494455 ha hb l).1 hl)]
  rw [w892202, w892202, map_add, map_smul, e, w522303 ha hb]

theorem w087456 : w161170 (w993168 a b : w234091 p m) (Finsupp.single 0 1) (Finsupp.single 0 1) := fun c => by
  have e : (w993168 a b : w234091 p m).1.toLinearMap =
      Finsupp.lmapDomain (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) (Equiv.swap a b) := by
    refine Finsupp.lhom_ext fun l r => ?_
    change Finsupp.equivMapDomain _ _ = _
    rw [Finsupp.equivMapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [v481252, w796965, e, Finsupp.lmapDomain_supported]
  congr 1
  ext l
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    by_cases h : k = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (mt (w494455 ha hb k).1 h)]
  · intro hl
    refine ⟨Equiv.swap a b l, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [← hl]
    by_cases h : l = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne (mt (w494455 ha hb l).1 h), Finsupp.single_eq_of_ne h]
end Swap

section w618230
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type} {a b : ℕ}
  (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem w181576 (u : w617383 p m) (D : ℕ) (t : w702044 p) :
    X.a (w993168 a b) * X.w868153 0 u D t = X.w868153 0 ((w993168 a b : w234091 p m).1 u) D t * X.a (w993168 a b) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [w248723.w951076, w248723.w951076, mul_one, one_mul]
  · have c := w662677.w147046 X (w087456 (p := p) (m := m) ha hb) D t
    have hS : X.a (w993168 a b) * X.a (w519805 0 u) = X.a (w519805 0 ((w993168 a b : w234091 p m).1 u)) * X.a (w993168 a b) := by
      rw [← map_mul, ← map_mul, w354938 ha hb]
    rw [w248723.w868153, w248723.w868153, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val, map_inv]
    set A := X.a (w993168 a b)
    set T := w287216 ((X.w110838 0).tor p D t)
    have w908345 : A * T = T * A := c.eq
    have w374389 : A * T⁻¹ = T⁻¹ * A := c.inv_right.eq
    calc A * (T⁻¹ * X.a (w519805 0 u) * T) = (A * T⁻¹) * X.a (w519805 0 u) * T := by simp only [mul_assoc]
      _ = T⁻¹ * (A * X.a (w519805 0 u)) * T := by rw [w374389]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (w519805 0 ((w993168 a b : w234091 p m).1 u)) * (A * T) := by rw  [hS]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (w519805 0 ((w993168 a b : w234091 p m).1 u)) * T * A := by rw [w908345]; simp only [mul_assoc]

theorem w835694 (D : ℕ) (w : List (w617383 p m × w702044 p)) :
    X.a (w993168 a b) * X.w942977 D w =
      X.w942977 D (w.map fun l => ((w993168 a b : w234091 p m).1 l.1, l.2)) * X.a (w993168 a b) := by
  induction w with
  | nil => simp [w248723.w942977]
  | cons l w ih =>
    simp only [w248723.w942977, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, w181576 X ha hb, mul_assoc, ih, mul_assoc]

theorem w707897 : X.a (w993168 a b) • X.ζ (v657442 (v663444 0)) = X.ζ (v657442 (v663444 0)) := by
  rw [X.w217645 _ (w826190 _), w650187, w462888 ha hb]

theorem w775009 (w : w351584 p m ι) (D : ℕ) (i : ι) :
    X.a (w993168 a b) • X.v662648 w D i = X.v662648 (w.map fun l => ((w993168 a b : w234091 p m).1 l.1, l.2)) D i := by
  rw [w248723.v662648, w248723.v662648, w248723.w857491, w248723.w857491, ← mul_smul, w835694 X ha hb, mul_smul, w707897 X ha hb]
  simp [w351584.at, List.map_map, Function.comp_def]

omit ha hb in
theorem w597050 (w : w351584 p m ι) :
    v208596 (w.map fun l => ((w993168 a b : w234091 p m).1 l.1, l.2)) =
      Finsupp.mapRange.addMonoidHom (w993168 a b : w234091 p m).1.toLinearMap.toAddMonoidHom (v208596 w) := by
  induction w with
  | nil => simp [v208596]
  | cons l w ih =>
    rw [List.map_cons, w510296, w510296, ih, map_add, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rfl

theorem w428308 (x : v141761 p m ι) :
    w249114 p (fun D i => X.a (w993168 a b) • X.w322294 x D i)
      (X.w322294 (Finsupp.mapRange.addMonoidHom (w993168 a b : w234091 p m).1.toLinearMap.toAddMonoidHom x)) :=
  (w249114.v712382 fun D i => by rw [w248723.w322294, w775009 X ha hb]).trans
    ((X.w399605 _).trans (w249114.v712382 fun D i => by rw [w597050, w622113]))
end w618230

theorem w656435 {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type} {a : ℕ}
    (ha : a ≠ 0) {δ : w335606 (ι → w702044 p)} (hδ : δ ∈ w001567 (ι → w702044 p) ^ (m + 1)) :
    w249114 p (X.w322294 (w942729 δ (v663444 a))) (X.w322294 (0 : v141761 p m ι)) := by
  have hm : Finsupp.mapRange.addMonoidHom (w993168 1 a : w234091 p m).1.toLinearMap.toAddMonoidHom (w942729 δ (v663444 1)) =
      w942729 δ (v663444 a) := by
    ext1 t
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, w106358, w106358]
    change (w993168 1 a : w234091 p m).1 (δ.coeff t • v663444 1) = _
    rw [map_zsmul, w030352, Equiv.swap_apply_left]
  have h₁ := (X.w371310 (χ := δ) (χ' := 0) (by rwa [sub_zero])).smul fun _ _ => X.a (w993168 1 a)
  rw [w552403] at h₁
  have h₂ := w428308 X one_ne_zero ha (w942729 δ (v663444 1))
  rw [hm] at h₂
  refine h₂.symm.trans (h₁.trans (w249114.v712382 fun D i => ?_))
  rw [w248723.w370876, w707897 X one_ne_zero ha]

section w731238
variable {p m : ℕ} [Fact p.Prime]

def w209897 (p : ℕ) [Fact p.Prime] : w702044 p →+* (ℕ → w702044 p) :=
  RingHom.pi fun i => ((iterateFrobeniusEquiv (w702044 p) p i).symm : w702044 p ≃+* w702044 p).toRingHom

def w573120 (u : List (w617383 p m × w702044 p)) : w351584 p m ℕ := u.map fun l => (l.1, w209897 p l.2)

theorem w495574 {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) (D : ℕ) (u : List (w617383 p m × w702044 p)) :
    X.w857491 D (w270168 D u) = X.v662648 (w573120 u) D D := by
  simp only [w248723.v662648, w351584.at, w573120, w270168, List.map_map, Function.comp_def]
  rfl

def w375122 (a : ℕ) (u : List (w617383 p m × w702044 p)) : w335606 (ℕ → w702044 p) :=
  (u.map fun l => (((l.1 a).val : ℕ) : ℤ) • w059037 (w209897 p l.2)).sum

theorem w883832 (S : Finset ℕ) (w : w617383 p m) (hS : ∀ a, w a ≠ 0 → a ∈ S) :
    ∑ a ∈ S, (((w a).val : ℕ) : ℤ) • (v663444 a : w617383 p m) = w := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun a _ hak => by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
      smul_zero]) (fun h => absurd hk h), Finsupp.smul_apply, Finsupp.single_eq_same]
    simp
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun e => hk (by rw [e]; exact ha)), smul_zero]]
    by_contra h
    exact hk (hS k (Ne.symm h))

theorem w443113 (S : Finset ℕ) (u : List (w617383 p m × w702044 p)) (hS : ∀ l ∈ u, ∀ a, l.1 a ≠ 0 → a ∈ S) :
    v208596 (w573120 u) = ∑ a ∈ S, w942729 (w375122 a u) (v663444 a) := by
  induction u with
  | nil => simp [w573120, v208596, w375122, w552403]
  | cons l u ih =>
    have e : w573120 (l :: u) = (l.1, w209897 p l.2) :: w573120 u := rfl
    rw [e, w510296, ih fun l' hl' => hS l' (List.mem_cons_of_mem _ hl')]
    simp only [w375122, List.map_cons, List.sum_cons, w193066, Finset.sum_add_distrib, w614168]
    rw [← Finsupp.single_finsetSum, w883832 S l.1 (hS l List.mem_cons_self)]

theorem w074331 (a : ℕ) (u : List (w617383 p m × w702044 p)) :
    v384309 p (ℕ → w702044 p) (w375122 a u) = WittVector.map (w209897 p) (w658767 u a) := by
  induction u with
  | nil => simp [w375122, w658767]
  | cons l u ih =>
    have e : w658767 (l :: u) = WittVector.teichmuller p l.2 • w018176 l.1 + w658767 u := by
      simp [w658767]
    simp only [w375122, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, e, Finsupp.add_apply, map_add, map_zsmul, w193812, Finsupp.smul_apply, w018176, Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, WittVector.map_teichmuller, map_natCast, zsmul_eq_mul, Int.cast_natCast, mul_comm]
end w731238

private theorem w734481 (p : ℕ) [Fact p.Prime] : PerfectRing (ℕ → w702044 p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := w702044 p) (p := p)).comp_left⟩

theorem w747275 {p m : ℕ} [Fact p.Prime] {u u' : List (w617383 p m × w702044 p)}
    (h : (w658767 u).v341837 (m + 1) (w658767 u')) (a : ℕ) :
    w375122 a u - w375122 a u' ∈ w001567 (ℕ → w702044 p) ^ (m + 1) := by
  have := w734481 p
  refine w885865 p ?_
  obtain ⟨c, hc⟩ := h a
  refine ⟨WittVector.map (w209897 p) c, ?_⟩
  rw [map_sub, w074331, w074331, ← map_sub, hc, map_mul, map_pow, map_natCast]

section w703683
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

theorem w976961 (z : v141761 p m ι) {a : ℕ} (ha : a ≠ 0) {δ : w335606 (ι → w702044 p)}
    (hδ : δ ∈ w001567 (ι → w702044 p) ^ (m + 1)) : w249114 p (X.w322294 (z + w942729 δ (v663444 a))) (X.w322294 z) :=
  (X.w311840 z _).symm.trans (((w656435 X ha hδ).smul fun D i => X.w507285 z D i).trans
    ((X.w311840 z 0).trans (w249114.v712382 fun D i => by rw [add_zero])))

theorem w536929 (z : v141761 p m ι) (S : Finset ℕ) (δ : ℕ → w335606 (ι → w702044 p))
    (h : ∀ a ∈ S, a ≠ 0 ∧ δ a ∈ w001567 (ι → w702044 p) ^ (m + 1)) :
    w249114 p (X.w322294 (z + ∑ a ∈ S, w942729 (δ a) (v663444 a))) (X.w322294 z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w249114.v419109 _
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, add_comm (w942729 _ _), ← add_assoc]
    obtain ⟨h₀, h₁⟩ := h b (Finset.mem_insert_self _ _)
    exact (w976961 X _ h₀ h₁).trans (ih fun a ha => h a (Finset.mem_insert_of_mem ha))
end w703683

end w279704

open w279704 in
theorem w411098 : w279704 := by
  classical
  intro p _ m Ω κ X _ u u' hu hu' hc
  set S := ((u ++ u').toFinset.biUnion fun l => l.1.support).erase 0
  have hS : ∀ v : List (w617383 p m × w702044 p), (∀ l ∈ v, l.1 0 = 0) → (∀ l ∈ v, l ∈ u ++ u') →
      ∀ l ∈ v, ∀ a, l.1 a ≠ 0 → a ∈ S := fun v h0 w573381 l hl a ha =>
    Finset.mem_erase.2 ⟨fun e => ha (e ▸ h0 l hl),
      Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 (w573381 l hl), Finsupp.mem_support_iff.2 ha⟩⟩
  have e : v208596 (w573120 u) = v208596 (w573120 u') + ∑ a ∈ S, w942729 (w375122 a u - w375122 a u') (v663444 a) := by
    rw [w443113 S u (hS u hu fun l hl => List.mem_append_left _ hl),
      w443113 S u' (hS u' hu' fun l hl => List.mem_append_right _ hl), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, w193066, w571704]
    abel
  have w305471 := w536929 X (v208596 (w573120 u')) S _ fun a ha =>
    ⟨Finset.ne_of_mem_erase ha, w747275 hc a⟩
  rw [← e] at w305471
  obtain ⟨c, hc⟩ := ((X.w399605 _).trans w305471).trans (X.w399605 _).symm
  exact ⟨c, hc.mono fun D hD => by rw [w495574, w495574]; exact hD D⟩

end w920300.w296662.w565755
