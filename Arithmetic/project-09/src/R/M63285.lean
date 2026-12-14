import Mathlib
import R.M29553
import R.M20108
import R.M55916
import R.M91027
import R.M28420

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

section w485395

variable {X : Scheme.{u}}

theorem w553720 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) :
    B ∈ upperBounds {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ w900427 N x} := by
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem w522646 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) :
    BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ w900427 N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem w187433 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) (x : ↥X) :
    w900427 N x ≤ ((w347878 N : ℕ) : ℕ∞) := by
  have hxB : w900427 N x ≤ (B : ℕ∞) := hB x
  have w229375 : (B : ℕ∞) ≠ ⊤ := by simp
  have w713276 : w900427 N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    exact w229375 (top_le_iff.mp hxB)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp w713276
  have hmem : ∃ y : ↥X, (m : ℕ∞) ≤ w900427 N y := ⟨x, hm.le⟩
  have hle : m ≤ w347878 N := le_csSup (w522646 N hB) hmem
  rw [← hm]
  exact_mod_cast hle

theorem w936111 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) :
    w347878 N ≤ B := by
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ w900427 N x} ≤ B
  exact csSup_le' (w553720 N hB)

theorem w843717 [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) :
    ∃ x : ↥X, w900427 N x = ((w347878 N : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ w900427 N x} := w522646 N hB
  have hnonempty : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ w900427 N x}.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty ↥X›
    exact ⟨0, x₀, by simp⟩
  have hmem := Nat.sSup_mem hnonempty hbdd
  obtain ⟨x, hx⟩ := hmem
  have w799057 : w347878 N = sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ w900427 N x} := rfl
  refine ⟨x, ?_⟩
  rw [w799057]
  refine le_antisymm ?_ hx
  have w434634 : w900427 N x ≤ (B : ℕ∞) := hB x
  have hne_top : w900427 N x ≠ ⊤ := by
    intro h
    rw [h] at w434634
    simp at w434634
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have w736863 : n ∈ {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ w900427 N x} := ⟨x, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ w900427 N x} := le_csSup hbdd w736863
  calc w900427 N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ w900427 N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem w766901 [Nonempty ↥X] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) :
    (w185976 N (w347878 N)).Nonempty := by
  obtain ⟨x, hx⟩ := w843717 N hB
  exact ⟨x, (w995370 N (w347878 N) x).mpr hx.ge⟩

theorem w166701 [IsEmpty ↥X] (N : X.IdealSheafData) :
    w347878 N = 0 := by
  have h : {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ w900427 N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ w900427 N x} = 0
  rw [h, h0]

theorem w478937 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) {c : ℕ} (hc : w347878 N < c) (x : ↥X) :
    w900427 N x < (c : ℕ∞) := by
  have h1 : w900427 N x ≤ ((w347878 N : ℕ) : ℕ∞) := w187433 N hB x
  have h2 : ((w347878 N : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem w430743 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) {c : ℕ} (hc : w347878 N < c) :
    w185976 N c = ∅ := by
  ext x
  constructor
  · intro hx
    have h1 : (c : ℕ∞) ≤ w900427 N x := (w995370 N c x).mp hx
    exact absurd h1 (not_le.mpr (w478937 N hB hc x))
  · intro hx
    exact hx.elim

theorem w267337 (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) {c : ℕ} (hc : 1 ≤ c)
    (h : w185976 N c = ∅) :
    w347878 N < c := by
  have key : w347878 N ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ w900427 N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hx⟩ := hn
    have hlt : ¬ ((c : ℕ∞) ≤ w900427 N x) := by
      intro hcon
      have hmem : x ∈ w185976 N c := (w995370 N c x).mpr hcon
      rw [h] at hmem
      simp at hmem
    have hnc : n < c := by
      by_contra hcon
      push Not at hcon
      have hcast : (c : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hcon
      exact hlt (le_trans hcast hx)
    omega
  omega

end w485395

section w732992

variable {X : Scheme.{u}}

theorem w251954 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    B ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ w900427 N x} := by
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have h : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast h

theorem w664233 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ w900427 N x} := by
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨x, _, hx⟩ := hn
  have hnB : (n : ℕ∞) ≤ (B : ℕ∞) := le_trans hx (hB x)
  exact_mod_cast hnB

theorem w373815 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) (S : Set ↥X) {x : ↥X} (hx : x ∈ S) :
    w900427 N x ≤ ((w479661 N S : ℕ) : ℕ∞) := by
  have hxB : w900427 N x ≤ (B : ℕ∞) := hB x
  have w713276 : w900427 N x ≠ ⊤ := by
    intro h
    rw [h] at hxB
    simp at hxB
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp w713276
  have hmem : m ∈ {n : ℕ | ∃ y ∈ S, (n : ℕ∞) ≤ w900427 N y} := ⟨x, hx, hm.le⟩
  have hle : m ≤ w479661 N S := le_csSup (w664233 N hB S) hmem
  rw [← hm]
  exact_mod_cast hle

theorem w793244 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    w479661 N S ≤ B := by
  show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ w900427 N x} ≤ B
  exact csSup_le' (w251954 N hB S)

theorem w195210 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) {S : Set ↥X} (hS : S.Nonempty) :
    ∃ x ∈ S, w900427 N x = ((w479661 N S : ℕ) : ℕ∞) := by
  have hbdd : BddAbove {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ w900427 N x} := w664233 N hB S
  have hnonempty : {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ w900427 N x}.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS
    exact ⟨0, x₀, hx₀, by simp⟩
  obtain ⟨x, hxS, hx⟩ := Nat.sSup_mem hnonempty hbdd
  have w799057 : w479661 N S = sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ w900427 N x} := rfl
  refine ⟨x, hxS, ?_⟩
  rw [w799057]
  refine le_antisymm ?_ hx
  have w434634 : w900427 N x ≤ (B : ℕ∞) := hB x
  have hne_top : w900427 N x ≠ ⊤ := by
    intro h
    rw [h] at w434634
    simp at w434634
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
  have w736863 : n ∈ {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ w900427 N x} := ⟨x, hxS, le_of_eq hn⟩
  have hle : n ≤ sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ w900427 N x} := le_csSup hbdd w736863
  calc w900427 N x = (n : ℕ∞) := hn.symm
    _ ≤ ((sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ w900427 N x} : ℕ) : ℕ∞) := by exact_mod_cast hle

theorem w499951 (N : X.IdealSheafData) :
    w479661 N (∅ : Set ↥X) = 0 := by
  have h : {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ w900427 N x} = (∅ : Set ℕ) := by
    ext n
    simp
  have h0 : sSup (∅ : Set ℕ) = 0 := csSup_empty
  show sSup {n : ℕ | ∃ x ∈ (∅ : Set ↥X), (n : ℕ∞) ≤ w900427 N x} = 0
  rw [h, h0]

theorem w474620 (N : X.IdealSheafData) {B : ℕ}
    (_hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ} (hc : 1 ≤ c)
    (h : ∀ x ∈ S, w900427 N x < (c : ℕ∞)) :
    w479661 N S < c := by
  have key : w479661 N S ≤ c - 1 := by
    show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ w900427 N x} ≤ c - 1
    refine csSup_le' ?_
    intro n hn
    obtain ⟨x, hxS, hx⟩ := hn
    have hlt : (n : ℕ∞) < (c : ℕ∞) := lt_of_le_of_lt hx (h x hxS)
    have hnc : n < c := by exact_mod_cast hlt
    omega
  omega

theorem w251340 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) (S : Set ↥X) {c : ℕ}
    (hc : w479661 N S < c) {x : ↥X} (hx : x ∈ S) :
    w900427 N x < (c : ℕ∞) := by
  have h1 : w900427 N x ≤ ((w479661 N S : ℕ) : ℕ∞) :=
    w373815 N hB S hx
  have h2 : ((w479661 N S : ℕ) : ℕ∞) < (c : ℕ∞) := by exact_mod_cast hc
  exact lt_of_le_of_lt h1 h2

theorem w188766 (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) (S : Set ↥X) :
    w479661 N S = 0 ↔ ∀ x ∈ S, w900427 N x = 0 := by
  constructor
  · intro h x hx
    have h1 : w900427 N x ≤ ((w479661 N S : ℕ) : ℕ∞) :=
      w373815 N hB S hx
    rw [h] at h1
    have h2 : w900427 N x ≤ (0 : ℕ∞) := by exact_mod_cast h1
    exact nonpos_iff_eq_zero.mp h2
  · intro h
    have w108786 : (0 : ℕ) ∈ upperBounds {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ w900427 N x} := by
      intro n hn
      obtain ⟨x, hxS, hx⟩ := hn
      rw [h x hxS] at hx
      have w143865 : (n : ℕ∞) = 0 := nonpos_iff_eq_zero.mp hx
      have hn1 : n = 0 := by exact_mod_cast w143865
      omega
    have key : w479661 N S ≤ 0 := by
      show sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ w900427 N x} ≤ 0
      exact csSup_le' w108786
    omega

end w732992

section Combination

variable {X : Scheme.{u}}

theorem w511122 (A J : X.IdealSheafData) (c : ℕ) :
    w185976 (A ⊔ J) c = w185976 A c ∩ w185976 J c := by
  ext x
  simp only [Set.mem_inter_iff, w995370, w852962, le_min_iff]

theorem w616583 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ) (x : ↥X) :
    w900427 (N ^ m ⊔ I ^ s) x
      = min ((m : ℕ∞) * w900427 N x) ((s : ℕ∞) * w900427 I x) := by
  rw [w852962, w839362 k p, w839362 k p]

theorem w983249 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    w185976 (N ^ m ⊔ I ^ s) (m * s) = w185976 N s ∩ w185976 I m := by
  rw [w511122, w520812 k p N hm s, mul_comm m s,
    w520812 k p I hs m]

theorem w850659 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) (m s : ℕ)
    (h : ∀ x ∈ w185976 I m, w900427 N x ≤ (s : ℕ∞)) (x : ↥X) :
    w900427 (N ^ m ⊔ I ^ s) x ≤ ((m * s : ℕ) : ℕ∞) := by
  rw [w616583 k p N I m s x]
  by_cases hx : x ∈ w185976 I m
  · refine le_trans (min_le_left _ _) ?_
    have h1 : w900427 N x ≤ (s : ℕ∞) := h x hx
    calc (m : ℕ∞) * w900427 N x ≤ (m : ℕ∞) * (s : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]
  · refine le_trans (min_le_right _ _) ?_
    have hle : w900427 I x ≤ (m : ℕ∞) :=
      le_of_lt (not_le.mp (fun hc => hx ((w995370 I m x).mpr hc)))
    calc (s : ℕ∞) * w900427 I x ≤ (s : ℕ∞) * (m : ℕ∞) := by gcongr
      _ = ((m * s : ℕ) : ℕ∞) := by rw [Nat.cast_mul]; exact mul_comm _ _

theorem w518353 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (N I : X.IdealSheafData) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    w185976 (N ^ m ⊔ I ^ s) (m * s) = ∅ ↔ ∀ x ∈ w185976 I m, w900427 N x < (s : ℕ∞) := by
  rw [w983249 k p N I hm hs]
  constructor
  · intro h x hx
    by_contra hcon
    push Not at hcon
    have hmem : x ∈ w185976 N s ∩ w185976 I m :=
      ⟨(w995370 N s x).mpr hcon, hx⟩
    rw [h] at hmem
    exact hmem.elim
  · intro h
    ext x
    constructor
    · intro hx
      exact absurd ((w995370 N s x).mp hx.1) (not_le.mpr (h x hx.2))
    · intro hx
      exact hx.elim

end Combination

section w897945

variable {X Y : Scheme.{u}}

theorem w874700 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) (y : ↥Y) :
    w900427 (N.comap h) y ≤ (B : ℕ∞) := by
  rw [w682443 k p h N y]
  exact hB _

theorem w147317 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) :
    w347878 (N.comap h) ≤ w347878 N := by
  show sSup {n : ℕ | ∃ y : ↥Y, (n : ℕ∞) ≤ w900427 (N.comap h) y} ≤ w347878 N
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy⟩ := hn
  rw [w682443 k p h N y] at hy
  exact le_csSup (w522646 N hB) ⟨h.base y, hy⟩

theorem w876956 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N I : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) (m : ℕ) :
    w479661 (N.comap h) (w185976 (I.comap h) m)
      ≤ w479661 N (w185976 I m) := by
  show sSup {n : ℕ | ∃ y ∈ w185976 (I.comap h) m, (n : ℕ∞) ≤ w900427 (N.comap h) y}
      ≤ w479661 N (w185976 I m)
  refine csSup_le' ?_
  intro n hn
  obtain ⟨y, hy, hny⟩ := hn
  have hcs : w185976 (I.comap h) m = ⇑h.base ⁻¹' w185976 I m := w193103 k p h I m
  have hx : h.base y ∈ w185976 I m := by
    rw [hcs] at hy
    exact hy
  have w472461 : w900427 (N.comap h) y = w900427 N (h.base y) := w682443 k p h N y
  rw [w472461] at hny
  have hmem : n ∈ {n : ℕ | ∃ x ∈ w185976 I m, (n : ℕ∞) ≤ w900427 N x} :=
    ⟨h.base y, hx, hny⟩
  exact le_csSup (w664233 N hB (w185976 I m)) hmem

theorem w452055 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) (c : ℕ) :
    ⇑h.base '' w185976 (N.comap h) c ⊆ w185976 N c := by
  rw [w193103 k p h N c]
  exact Set.image_preimage_subset _ _

theorem w705011 (k : Type u) [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (N : X.IdealSheafData) {B : ℕ}
    (hB : ∀ x : ↥X, w900427 N x ≤ (B : ℕ∞)) {c : ℕ}
    (hc : w347878 (N.comap h) < c) (y : ↥Y) :
    h.base y ∉ w185976 N c := by
  intro hmem
  have hB' : ∀ z : ↥Y, w900427 (N.comap h) z ≤ (B : ℕ∞) := fun z =>
    w874700 k p h N hB z
  have h1 : (c : ℕ∞) ≤ w900427 N (h.base y) := (w995370 N c (h.base y)).mp hmem
  have h2 : (c : ℕ∞) ≤ w900427 (N.comap h) y := by
    rw [w682443 k p h N y]
    exact h1
  have h3 : c ≤ w347878 (N.comap h) := by
    show c ≤ sSup {n : ℕ | ∃ z : ↥Y, (n : ℕ∞) ≤ w900427 (N.comap h) z}
    exact le_csSup (w522646 (N.comap h) hB') ⟨y, h2⟩
  exact absurd hc (not_lt.mpr h3)

end w897945

end w947660

end
