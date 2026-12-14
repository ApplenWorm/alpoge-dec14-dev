module

public import P.M30984
public import P.M89363
import P.M22993

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

namespace w248723
open Classical in
def v034202 (D : ℕ) : w617383 p m → List (w617383 p m × w702044 p) → (v879065 Ω)ˣ
  | _, [] => 1
  | v, l :: 𝔴 => if h : l.2 = 0 then v034202 D v 𝔴 else
      ((X.v836415 v).tor p D (Units.mk0 _ h))⁻¹ * (X.v836415 (v + l.1)).tor p D (Units.mk0 _ h) * v034202 D (v + l.1) 𝔴
open Classical in
def _root_.w357961.w560388.v764731 (𝔴 : List (w617383 p m × w702044 p)) : w617383 p m := (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem w316558 (D : ℕ) (v : w617383 p m) {l : w617383 p m × w702044 p} (h : l.2 = 0) (𝔴 : List (w617383 p m × w702044 p)) :
    X.v034202 D v (l :: 𝔴) = X.v034202 D v 𝔴 := dite_eq_left h
private theorem w315039 (D : ℕ) (v : w617383 p m) {l : w617383 p m × w702044 p} (h : l.2 ≠ 0) (𝔴 : List (w617383 p m × w702044 p)) :
    X.v034202 D v (l :: 𝔴) = ((X.v836415 v).tor p D (Units.mk0 _ h))⁻¹ * (X.v836415 (v + l.1)).tor p D (Units.mk0 _ h) *
      X.v034202 D (v + l.1) 𝔴 := dite_eq_right h
private theorem w051702 {l : w617383 p m × w702044 p} (h : l.2 = 0) (𝔴 : List (w617383 p m × w702044 p)) :
    v764731 (l :: 𝔴) = v764731 𝔴 := by simp [v764731, h]
private theorem w241970 {l : w617383 p m × w702044 p} (h : l.2 ≠ 0) (𝔴 : List (w617383 p m × w702044 p)) :
    v764731 (l :: 𝔴) = l.1 + v764731 𝔴 := by simp [v764731, h]
private theorem w398873 (D : ℕ) (l : w617383 p m × w702044 p) (𝔴 : List (w617383 p m × w702044 p)) :
    X.w857491 D (l :: 𝔴) = X.w868153 0 l.1 D l.2 • X.w857491 D 𝔴 := by
  rw [w857491, w857491, ← mul_smul, w942977, w942977, List.map_cons, List.prod_cons]

private theorem w552877 (D : ℕ) (v w : w617383 p m) {t : w702044 p} (h : t ≠ 0) : X.a (w519805 0 v) * X.w868153 0 w D t =
    w287216 (((X.v836415 v).tor p D (Units.mk0 _ h))⁻¹ * (X.v836415 (v + w)).tor p D (Units.mk0 _ h)) * X.a (w519805 0 (v + w)) := by
  rw [w868153, dite_eq_right h, ← map_inv ((X.w110838 0).tor p D), ← mul_assoc, ← mul_assoc, X.w434651,
    mul_assoc _ (X.a (w519805 0 v)), ← map_mul X.a, ← w030014, mul_assoc, X.w434651, w991724, w991724, map_inv,
    map_mul w287216, mul_assoc]

theorem w909045 (D : ℕ) (v : w617383 p m) (𝔴 : List (w617383 p m × w702044 p)) :
    X.a (w519805 0 v) • X.w857491 D 𝔴 = w287216 (X.v034202 D v 𝔴) • (X.v836415 (v + v764731 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil =>
    change X.a (w519805 0 v) • (1 : w033884 _) • X.ζ (v657442 (v663444 0)) = w287216 1 • (X.v836415 (v + 0)).up
    rw [one_smul, map_one, one_smul, add_zero, w879110]
  | cons l 𝔴 ih =>
    rw [w398873]
    by_cases h : l.2 = 0
    · rw [w316558 X D v h, w051702 h, h, w951076, one_smul, ih]
    · rw [w315039 X D v h, w241970 h, ← mul_smul, w552877 X D v l.1 h, mul_smul, ih, ← mul_smul,
        ← map_mul, add_assoc]

private theorem w465138 (D : ℕ) (𝔴 : List (w617383 p m × w702044 p)) :
    X.w857491 D 𝔴 = w287216 (X.v034202 D 0 𝔴) • (X.v836415 (v764731 𝔴)).up := by
  have h := X.w909045 D 0 𝔴
  rwa [w222168, map_one, one_smul, zero_add] at h

private theorem w185185 {W : w943200 p m} {𝔴 : List (w617383 p m × w702044 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : v764731 𝔴 ∈ W := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

private theorem w632329 {𝒩 : Set (w943200 p m)} {W : w943200 p m} (hW : ∀ u ∈ W, v657442 (v663444 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (w617383 p m × w702044 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : w617383 p m} (w573381 : v ∈ W) :
    X.w791260 𝒩 (X.v034202 D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.w791260 𝒩 ((X.v836415 u).tor p D t).1 := fun u hu t =>
    w791260.v688623 (N := X.v836415 u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => exact w791260.v122109
  | cons l 𝔴 ih =>
    have ih := @ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    have hl := add_mem w573381 (h l List.mem_cons_self)
    by_cases h0 : l.2 = 0
    · rw [w316558 X D v h0]; exact ih w573381
    · rw [w315039 X D v h0]; exact ((tor v w573381 _).v308409.mul (tor _ hl _)).mul (ih hl)

theorem w032890 {𝒩 : Set (w943200 p m)} {W : w943200 p m} (hW : ∀ u ∈ W, v657442 (v663444 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (w617383 p m × w702044 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.w857491 D 𝔴) := by
  rw [w465138]
  exact Over.v791575 (w632329 X hW hH D h (zero_mem _)) (Over.zeta (hW _ (w185185 h)))

section w231743
variable {π : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m}

private theorem w955430 (𝔴 : List (w617383 p m × w702044 p)) : v764731 (𝔴.map fun l => (π l.1, l.2)) = π (v764731 𝔴) := by
  rw [v764731, v764731, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

private theorem w828029 (hπ : w516264 π) (D : ℕ) (v : w617383 p m) (𝔴 : List (w617383 p m × w702044 p)) :
    (X.w665050 hπ).w698788 (X.v034202 D v 𝔴) (X.v034202 D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => exact .v122109
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases h : l.2 = 0
    · rw [w316558 X D v h, w316558 X D _ (l := (π l.1, l.2)) h]; exact ih v
    · rw [w315039 X D v h, w315039 X D _ (l := (π l.1, l.2)) h, ← map_add π]
      exact ((X.w490114 hπ v D _).v308409.mul (X.w490114 hπ _ D _)).mul (ih _)

private theorem w172750 (hπ : w516264 π) (D : ℕ) (𝔴 : List (w617383 p m × w702044 p)) :
    (X.w665050 hπ).w832109 (X.w857491 D 𝔴) (X.w857491 D (𝔴.map fun l => (π l.1, l.2))) := by
  have h := w828029 X hπ D 0 𝔴
  rw [map_zero] at h
  rw [w465138, w465138, w955430]
  exact .v791575 h.1 h.2 (X.w883973 hπ _)

private def v114596 (z : List ((w617383 p m × (ι → w702044 p)) × ℕ)) : List (ℕ × (ι → w702044 p)) := z.map fun q => (q.2, q.1.2)

private theorem w955770 (hπ : w516264 π) {z : List ((w617383 p m × (ι → w702044 p)) × ℕ)}
    (hz : ∀ q ∈ z, π (v663444 q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.w665050 hπ).w832109 (X.v662648 (w571409 p m (v114596 z)) D i) (X.v662648 (z.map Prod.fst) D i) := by
  have e : ((w571409 p m (v114596 z)).at i).map (fun l => (π l.1, l.2)) =
      (w351584.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [w351584.at, w571409, v114596, List.map_map]
    exact List.map_congr_left fun q hq => Prod.ext (hz q hq) rfl
  have h := w172750 X hπ D ((w571409 p m (v114596 z)).at i)
  rwa [e, w136076] at h
end w231743

omit [Fact p.Prime] in
private theorem w686869 {β : Type} (z : List ((w617383 p m × β) × ℕ)) :
    (z.map fun q => (q.2, q.1.2)).map Prod.fst = z.map Prod.snd := by
  rw [List.map_map]; rfl

private theorem w880052 {z : List ((w617383 p m × (ι → w702044 p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) : ∀ l ∈ v114596 z, l.1 ≠ 0 := by
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem w250737 {𝔴 w974467 : w351584 p m ι} (h : 𝔴.Perm w974467) : w249114 p (X.v662648 𝔴) (X.v662648 w974467) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := w652103 𝔴
  obtain ⟨z', e, rfl⟩ := w638919 Prod.fst h z rfl
  obtain ⟨c, hc⟩ := X.w078177 (𝔞 := v114596 z) (w367181 := v114596 z') (w686869 z ▸ nd) (w880052 fun q hq => (hz q hq).1)
    (e.map _)
  exact ⟨c, hc.mono fun D hD i => w816164.w474705 (w955770 X hπ (fun q hq => (hz q hq).2) D i)
    (w955770 X hπ (fun q hq => (hz q (e.mem_iff.2 hq)).2) D i) (hD i)⟩

theorem w557718 (𝔴 : w351584 p m ι) : w509634 (X.w110838 0) p (X.v662648 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := w652103 𝔴
  obtain ⟨c, hc⟩ := X.w853969 (𝔞 := v114596 z) (w686869 z ▸ nd) (w880052 fun q hq => (hz q hq).1)
  refine ⟨c, hc.mono fun D hD i f hf hp => ?_⟩
  have hφ := X.w018396 hπ 0 f
  rw [map_zero, X.w571133] at hφ
  have hx := w955770 X hπ (fun q hq => (hz q hq).2) D i
  exact w816164.w552533 hφ hx hx (hD i f hf hp)
end w248723

end w357961.w560388
