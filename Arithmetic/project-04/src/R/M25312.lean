import Mathlib
import R.M70167

namespace w947660

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

def w428697 (P : Ideal S) : Submodule S (Derivation k S S) where
  carrier := {D : Derivation k S S | ∀ x ∈ P, D x ∈ P}
  add_mem' := by
    intro D D' hD hD' x hx
    have h := P.add_mem (hD x hx) (hD' x hx)
    simpa using h
  zero_mem' := by
    intro x _
    simp
  smul_mem' := by
    intro a D hD x hx
    have h := Ideal.mul_mem_left P a (hD x hx)
    simpa [smul_eq_mul] using h

theorem w328530 (P : Ideal S) (D : Derivation k S S) :
    D ∈ w428697 k P ↔ ∀ x ∈ P, D x ∈ P := Iff.rfl

theorem w004852 (P : Ideal S) {p : S} (hp : p ∈ P)
    (D : Derivation k S S) : p • D ∈ w428697 k P := by
  rw [w328530]
  intro x _
  have h := Ideal.mul_mem_right (D x) P hp
  simpa [smul_eq_mul] using h

theorem w433476 (x : S) (D : Derivation k S S) :
    D ∈ w428697 k (Ideal.span ({x} : Set S)) ↔
      D x ∈ Ideal.span ({x} : Set S) := by
  rw [w328530]
  constructor
  · intro hD
    exact hD x (Ideal.subset_span (Set.mem_singleton x))
  · intro hD y hy
    refine w958088 D le_rfl ?_ hy
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact hD

theorem w116131 :
    w428697 k (⊤ : Ideal S) = (⊤ : Submodule S (Derivation k S S)) := by
  refine eq_top_iff.mpr ?_
  intro D _
  rw [w328530]
  intro x _
  exact Submodule.mem_top

def w153257 (P J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ D ∈ w428697 k P, ∃ y ∈ J, D y = x}

private theorem w225209 (P J : Ideal S) :
    w153257 k P J =
      J ⊔ Ideal.span {x : S | ∃ D ∈ w428697 k P, ∃ y ∈ J, D y = x} := rfl

theorem w791376 (P J : Ideal S) : J ≤ w153257 k P J := by
  rw [w225209]
  exact le_sup_left

theorem w167468 (P J : Ideal S) (D : Derivation k S S)
    (hD : D ∈ w428697 k P) {x : S} (hx : x ∈ J) :
    D x ∈ w153257 k P J := by
  rw [w225209]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, hD, x, hx, rfl⟩)

theorem w644904 (P J K : Ideal S) :
    w153257 k P J ≤ K ↔
      J ≤ K ∧ ∀ D ∈ w428697 k P, ∀ x ∈ J, D x ∈ K := by
  rw [w225209, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun D hD x hx => h2 ⟨D, hD, x, hx, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro x ⟨D, hD, y, hy, rfl⟩
    exact h2 D hD y hy

theorem w469413 (P : Ideal S) : Monotone (w153257 k P : Ideal S → Ideal S) := by
  intro I J h
  rw [w644904]
  refine ⟨h.trans (w791376 k P J), fun D hD x hx => ?_⟩
  exact w167468 k P J D hD (h hx)

theorem w680396 (P : Ideal S) {I J : Ideal S} (h : I ≤ J) :
    w153257 k P I ≤ w153257 k P J :=
  w469413 k P h

theorem w932702 (P J : Ideal S) :
    w153257 k P J ≤ w516337 k J := by
  rw [w644904]
  refine ⟨w359464 k J, fun D _ x hx => ?_⟩
  exact w441353 k J D hx

theorem w561449 (J : Ideal S) :
    w153257 k (⊤ : Ideal S) J = w516337 k J := by
  refine le_antisymm (w932702 k ⊤ J) ?_
  rw [w965287]
  refine ⟨w791376 k ⊤ J, fun D x hx => ?_⟩
  refine w167468 k ⊤ J D ?_ hx
  rw [w328530]
  intro y _
  exact Submodule.mem_top

theorem w375890 (P : Ideal S) : w153257 k P (⊤ : Ideal S) = ⊤ :=
  eq_top_iff.mpr (w791376 k P ⊤)

theorem w118677 (P : Ideal S) : w153257 k P (⊥ : Ideal S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [w644904]
  refine ⟨le_rfl, fun D _ x hx => ?_⟩
  rw [Ideal.mem_bot] at hx
  subst hx
  simp

theorem w241124 (P I J : Ideal S) :
    w153257 k P (I ⊔ J) = w153257 k P I ⊔ w153257 k P J := by
  refine le_antisymm ?_ ?_
  · rw [w644904]
    refine ⟨sup_le (le_sup_of_le_left (w791376 k P I))
      (le_sup_of_le_right (w791376 k P J)), ?_⟩
    intro D hD x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    have h1 : D a ∈ w153257 k P I := w167468 k P I D hD ha
    have h2 : D b ∈ w153257 k P J := w167468 k P J D hD hb
    have h3 := Submodule.add_mem_sup h1 h2
    simpa using h3
  · exact sup_le (w469413 k P le_sup_left) (w469413 k P le_sup_right)

theorem w265131 {ι : Sort*} (P : Ideal S) (J : ι → Ideal S) :
    w153257 k P (⨆ i, J i) ≤ ⨆ i, w153257 k P (J i) := by
  rw [w644904]
  refine ⟨iSup_mono fun i => w791376 k P (J i), ?_⟩
  intro D hD x hx
  refine Submodule.iSup_induction
    (motive := fun z : S => D z ∈ ⨆ i, w153257 k P (J i)) J hx ?_ ?_ ?_
  · intro i y hy
    exact le_iSup (fun i => w153257 k P (J i)) i
      (w167468 k P (J i) D hD hy)
  · simpa only [map_zero] using Submodule.zero_mem (⨆ i, w153257 k P (J i))
  · intro a b ha hb
    simpa only [map_add] using Submodule.add_mem (⨆ i, w153257 k P (J i)) ha hb

theorem w759705 (P J : Ideal S) :
    P * w516337 k J ≤ w153257 k P J := by
  refine Ideal.mul_le.mpr ?_
  intro p hp d hd
  have w799057 : w516337 k J
      = J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x} := rfl
  rw [w799057] at hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hd
  clear hd w799057
  rw [mul_add]
  refine Ideal.add_mem _ (w791376 k P J (Ideal.mul_mem_left J p ha)) ?_
  clear ha
  induction hb using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨D, y, hy, rfl⟩ := hx
      have h2 := w167468 k P J (p • D)
        (w004852 k P hp D) hy
      simpa [smul_eq_mul] using h2
  | zero => simp
  | add x y _ _ ihx ihy =>
      rw [mul_add]
      exact Ideal.add_mem _ ihx ihy
  | smul c x _ ihx =>
      rw [smul_eq_mul, ← mul_assoc, mul_comm p c, mul_assoc]
      exact Ideal.mul_mem_left _ c ihx

def w191813 (P : Ideal S) : ℕ → Ideal S → Ideal S
  | 0, J => J
  | r + 1, J => w153257 k P (w191813 P r J)

theorem w992961 (P J : Ideal S) : w191813 k P 0 J = J := rfl

theorem w167359 (P : Ideal S) (r : ℕ) (J : Ideal S) :
    w191813 k P (r + 1) J = w153257 k P (w191813 k P r J) := rfl

theorem w621016 (P J : Ideal S) :
    w191813 k P 1 J = w153257 k P J := rfl

theorem w875384 (P : Ideal S) (r s : ℕ) (J : Ideal S) :
    w191813 k P (r + s) J =
      w191813 k P r (w191813 k P s J) := by
  induction r with
  | zero => rw [Nat.zero_add, w992961]
  | succ r ih => rw [Nat.succ_add, w167359, w167359, ih]

theorem w013349 (P : Ideal S) (r : ℕ) (J : Ideal S) :
    J ≤ w191813 k P r J := by
  induction r with
  | zero => exact (w992961 k P J).ge
  | succ r ih =>
      rw [w167359]
      exact ih.trans (w791376 k P _)

theorem w691748 (P : Ideal S) (r : ℕ) :
    Monotone (w191813 k P r : Ideal S → Ideal S) := by
  induction r with
  | zero =>
      intro I J h
      rw [w992961, w992961]
      exact h
  | succ r ih =>
      intro I J h
      rw [w167359, w167359]
      exact w469413 k P (ih h)

theorem w402229 (P : Ideal S) {r r' : ℕ} (h : r ≤ r') (J : Ideal S) :
    w191813 k P r J ≤ w191813 k P r' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm r d, w875384]
  exact w013349 k P d _

theorem w513593 (P : Ideal S) (r : ℕ) (J : Ideal S) :
    w191813 k P r J ≤ w191813 k P (r + 1) J := by
  rw [w167359]
  exact w791376 k P _

theorem w852391 (r : ℕ) (J : Ideal S) :
    w191813 k (⊤ : Ideal S) r J = w307510 k r J := by
  induction r with
  | zero => rw [w992961, w677239]
  | succ r ih =>
      rw [w167359, w280806, ih, w561449]

theorem w682227 (P : Ideal S) (r : ℕ) (J : Ideal S) :
    w191813 k P r J ≤ w307510 k r J := by
  induction r with
  | zero => rw [w992961, w677239]
  | succ r ih =>
      rw [w167359, w280806]
      exact (w932702 k P _).trans (w458067 k ih)

theorem w453122 {ι : Sort*} (P : Ideal S) (r : ℕ) (J : ι → Ideal S) :
    w191813 k P r (⨆ i, J i) ≤ ⨆ i, w191813 k P r (J i) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      rw [w167359]
      refine le_trans (w469413 k P ih) ?_
      refine le_trans (w265131 k P fun i => w191813 k P r (J i)) ?_
      exact iSup_mono fun i => le_of_eq (w167359 k P r (J i)).symm

end w947660
