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
      ((X.v836415 v).tor p D (Units.mk0 _ h))⁻¹ * (X.v836415 (v + l.1)).tor p D (Units.mk0 _ h) *
        v034202 D (v + l.1) 𝔴
open Classical in
def _root_.w357961.w560388.v764731 (𝔴 : List (w617383 p m × w702044 p)) : w617383 p m :=
  (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem w316558 (D : ℕ) (v : w617383 p m) {l : w617383 p m × w702044 p} (h : l.2 = 0)
    (𝔴 : List (w617383 p m × w702044 p)) :
    X.v034202 D v (l :: 𝔴) = X.v034202 D v 𝔴 := by
  rw [v034202]; exact dite_eq_left h
private theorem w315039 (D : ℕ) (v : w617383 p m) {l : w617383 p m × w702044 p} (h : l.2 ≠ 0)
    (𝔴 : List (w617383 p m × w702044 p)) :
    X.v034202 D v (l :: 𝔴) =
      ((X.v836415 v).tor p D (Units.mk0 _ h))⁻¹ * (X.v836415 (v + l.1)).tor p D (Units.mk0 _ h) *
      X.v034202 D (v + l.1) 𝔴 := by
  rw [v034202]; exact dite_eq_right h
private theorem w051702 {l : w617383 p m × w702044 p} (h : l.2 = 0) (𝔴 : List (w617383 p m × w702044 p)) :
    v764731 (l :: 𝔴) = v764731 𝔴 := by
  simp [v764731, h]
private theorem w241970 {l : w617383 p m × w702044 p} (h : l.2 ≠ 0) (𝔴 : List (w617383 p m × w702044 p)) :
    v764731 (l :: 𝔴) = l.1 + v764731 𝔴 := by
  simp [v764731, h]

private theorem w552877 (D : ℕ) (v w : w617383 p m) {t : w702044 p} (h : t ≠ 0) :
    X.a (w519805 0 v) * X.w868153 0 w D t =
      w287216 (((X.v836415 v).tor p D (Units.mk0 _ h))⁻¹ * (X.v836415 (v + w)).tor p D (Units.mk0 _ h)) *
        X.a (w519805 0 (v + w)) := by
  have e := eq_mul_inv_of_mul_eq (X.w434651 (w519805 0 v) (X.w110838 0) D (Units.mk0 _ h)).symm
  have e' := eq_mul_inv_of_mul_eq (X.w434651 (w519805 0 (v + w)) (X.w110838 0) D (Units.mk0 _ h)).symm
  rw [w991724] at e e'
  rw [w868153, dite_eq_right h, map_mul, map_inv, map_inv, e, e', w030014, map_mul]
  group

theorem w909045 (D : ℕ) (v : w617383 p m) (𝔴 : List (w617383 p m × w702044 p)) :
    X.a (w519805 0 v) • X.w857491 D 𝔴 = w287216 (X.v034202 D v 𝔴) • (X.v836415 (v + v764731 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil => simp [w857491, w942977, v764731, v034202, w879110]
  | cons l 𝔴 ih =>
    have e : X.w857491 D (l :: 𝔴) = X.w868153 0 l.1 D l.2 • X.w857491 D 𝔴 := by
      simp only [w857491, w942977, List.map_cons, List.prod_cons, mul_smul]
    rw [e]
    by_cases h : l.2 = 0
    · rw [X.w316558 D v h, w051702 h, h, w951076, one_smul, ih]
    · rw [X.w315039 D v h, w241970 h, ← mul_smul, X.w552877 D v l.1 h, mul_smul, ih,
        ← mul_smul, ← map_mul, add_assoc]

private theorem w465138 (D : ℕ) (𝔴 : List (w617383 p m × w702044 p)) :
    X.w857491 D 𝔴 = w287216 (X.v034202 D 0 𝔴) • (X.v836415 (v764731 𝔴)).up := by
  simpa [w222168] using X.w909045 D 0 𝔴

private theorem w632329 {𝒩 : Set (w943200 p m)} {W : w943200 p m} (hW : ∀ u ∈ W, v657442 (v663444 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (w617383 p m × w702044 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : w617383 p m}
    (w573381 : v ∈ W) :
    X.w791260 𝒩 (X.v034202 D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.w791260 𝒩 ((X.v836415 u).tor p D t).1 := fun u hu t => by
    rw [w816164.w808315]; exact w791260.v688623 (N := X.v836415 u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => rw [v034202]; exact w791260.v122109
  | cons l 𝔴 ih =>
    have h' : ∀ l' ∈ 𝔴, l'.1 ∈ W := fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 = 0
    · rw [X.w316558 D v hl]; exact ih h' w573381
    · have hw : v + l.1 ∈ W := W.add_mem w573381 (h l List.mem_cons_self)
      rw [X.w315039 D v hl]
      exact ((tor v w573381 _).v308409.mul (tor _ hw _)).mul (ih h' hw)

theorem w032890 {𝒩 : Set (w943200 p m)} {W : w943200 p m} (hW : ∀ u ∈ W, v657442 (v663444 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (w617383 p m × w702044 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.w857491 D 𝔴) := by
  rw [w465138]
  refine Over.v791575 (X.w632329 hW hH D h W.zero_mem)
    (Over.zeta (hW _ (list_sum_mem fun x hx => ?_)))
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [W.zero_mem, h l hl]

section w231743
variable {π : w617383 p m →ₗ[ZMod (p ^ (m + 1))] w617383 p m}

private theorem w955430 (𝔴 : List (w617383 p m × w702044 p)) :
    v764731 (𝔴.map fun l => (π l.1, l.2)) = π (v764731 𝔴) := by
  simp only [v764731, map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun l _ => by
    simp only [Function.comp_apply]; split_ifs <;> simp

private theorem w828029 (hπ : w516264 π) (D : ℕ) (v : w617383 p m) (𝔴 : List (w617383 p m × w702044 p)) :
    (X.w665050 hπ).w698788 (X.v034202 D v 𝔴) (X.v034202 D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => rw [List.map_nil, v034202, v034202]; exact .v122109
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases hl : l.2 = 0
    · rw [X.w316558 D v hl, X.w316558 D (π v) (l := (π l.1, l.2)) hl]; exact ih v
    · rw [X.w315039 D v hl, X.w315039 D (π v) (l := (π l.1, l.2)) hl, ← map_add π v l.1]
      exact ((X.w490114 hπ v D _).v308409.mul (X.w490114 hπ (v + l.1) D _)).mul (ih (v + l.1))

private theorem w172750 (hπ : w516264 π) (D : ℕ) (𝔴 : List (w617383 p m × w702044 p)) :
    (X.w665050 hπ).w832109 (X.w857491 D 𝔴) (X.w857491 D (𝔴.map fun l => (π l.1, l.2))) := by
  have c := X.w828029 hπ D 0 𝔴
  rw [map_zero] at c
  rw [w465138, w465138, w955430]
  exact .v791575 c.1 c.2 (X.w883973 hπ _)

private def v114596 (z : List ((w617383 p m × (ι → w702044 p)) × ℕ)) : List (ℕ × (ι → w702044 p)) :=
  z.map fun q => (q.2, q.1.2)

private theorem w955770 (hπ : w516264 π) {z : List ((w617383 p m × (ι → w702044 p)) × ℕ)}
    (hz : ∀ q ∈ z, π (v663444 q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.w665050 hπ).w832109 (X.v662648 (w571409 p m (v114596 z)) D i) (X.v662648 (z.map Prod.fst) D i) := by
  have e : ((w571409 p m (v114596 z)).at i).map (fun l => (π l.1, l.2)) =
      (w351584.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [w571409, v114596, w351584.at, List.map_map]
    exact List.map_congr_left fun q hq => by simp [hz q hq]
  have c := X.w172750 hπ D ((w571409 p m (v114596 z)).at i)
  rw [e, X.w136076] at c
  exact c
end w231743

private theorem w880052 {z : List ((w617383 p m × (ι → w702044 p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) :
    ∀ l ∈ v114596 z, l.1 ≠ 0 := fun l hl => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem w250737 {𝔴 w974467 : w351584 p m ι} (h : 𝔴.Perm w974467) : w249114 p (X.v662648 𝔴) (X.v662648 w974467) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := w652103 𝔴
  obtain ⟨z', w808970, rfl⟩ := w638919 Prod.fst h z rfl
  have w258507 : ((v114596 z).map Prod.fst).Nodup := by simpa [v114596, Function.comp_def] using nd
  obtain ⟨c, hc⟩ := X.w078177 w258507 (w880052 fun q hq => (hz q hq).1) (w808970.map _)
  have hz' : ∀ q ∈ z', π (v663444 q.2) = q.1.1.erase 0 := fun q hq => (hz q (w808970.mem_iff.2 hq)).2
  exact ⟨c, hc.mono fun D hD i => w816164.w474705 (X.w955770 hπ (fun q hq => (hz q hq).2) D i)
    (X.w955770 hπ hz' D i) (hD i)⟩

theorem w557718 (𝔴 : w351584 p m ι) : w509634 (X.w110838 0) p (X.v662648 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := w652103 𝔴
  have w258507 : ((v114596 z).map Prod.fst).Nodup := by simpa [v114596, Function.comp_def] using nd
  obtain ⟨c, hc⟩ := X.w853969 w258507 (w880052 fun q hq => (hz q hq).1)
  have cp := X.w955770 hπ fun q hq => (hz q hq).2
  refine ⟨c, hc.mono fun D hD i f hf hper => ?_⟩
  have cf := X.w018396 hπ 0 f
  rw [map_zero, X.w571133] at cf
  exact w816164.w552533 cf (cp D i) (cp D i) (hD i f hf hper)
end w248723

end w357961.w560388
