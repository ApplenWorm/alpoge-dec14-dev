module
public import P.M43401
public import P.M69999

@[expose] public section

noncomputable section

open w357961

namespace w439130.w250134

abbrev w281707 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type := A →+* WittVector p (w080701.w702044 p)

abbrev w499213 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : Type := w281707 p A → w080701.w702044 p

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

def w281707.v711957 (x : w281707 p A) : A →+* w080701.w702044 p := WittVector.constantCoeff.comp x

variable (p) in
def v545052 : A →+* w499213 p A := RingHom.pi fun x => x.v711957

variable (p) in
def w476218 (a : A) : w499213 p A := fun x => (x a).coeff 1

@[simp] theorem w395258 (a : A) (x : w281707 p A) : v545052 p a x = (x a).coeff 0 := rfl

variable (p) in
def w714333 (Z : Set A) (n : ℕ) : Submodule (w080701.w702044 p) (w499213 p A) :=
  Submodule.span _ {r | ∃ s t : Multiset A, (∀ z ∈ s, z ∈ Z) ∧ (∀ z ∈ t, z ∈ Z) ∧ s.card + p * t.card ≤ n ∧
    r = (s.map (v545052 p)).prod * (t.map (w476218 p)).prod}

variable {Z Z' : Set A} {m n : ℕ}

theorem w251555 (w512847 : Z ⊆ Z') (h : m ≤ n) : w714333 p Z m ≤ w714333 p Z' n := by
  refine Submodule.span_mono ?_
  rintro _ ⟨s, t, hs, ht, hc, rfl⟩
  exact ⟨s, t, fun z hz => w512847 (hs z hz), fun z hz => w512847 (ht z hz), hc.trans h, rfl⟩

theorem w732725 : (1 : w499213 p A) ∈ w714333 p Z 0 := by
  refine Submodule.subset_span ⟨0, 0, by simp, by simp, by simp, by simp⟩

theorem w346921 {r s : w499213 p A} (hr : r ∈ w714333 p Z m) (hs : s ∈ w714333 p Z n) :
    r * s ∈ w714333 p Z (m + n) := by
  have h := Submodule.mul_mem_mul hr hs
  unfold w714333 at h ⊢
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨s₁, t₁, hs₁, ht₁, hc₁, rfl⟩, _, ⟨s₂, t₂, hs₂, ht₂, hc₂, rfl⟩, rfl⟩
  refine ⟨s₁ + s₂, t₁ + t₂, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    exacts [hs₁ z hz, hs₂ z hz]
  · intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    exacts [ht₁ z hz, ht₂ z hz]
  · rw [Multiset.card_add, Multiset.card_add, mul_add]
    omega
  · simp only [Multiset.map_add, Multiset.prod_add]
    ring

theorem w115614 {r : w499213 p A} (hr : r ∈ w714333 p Z m) (n : ℕ) : r ^ n ∈ w714333 p Z (n * m) := by
  induction n with
  | zero => simpa using w732725
  | succ n ih => simpa [pow_succ, add_mul] using w346921 ih hr

theorem w373918 {ι : Type} (s : Finset ι) {r : ι → w499213 p A} {m : ι → ℕ}
    (hr : ∀ i ∈ s, r i ∈ w714333 p Z (m i)) : ∏ i ∈ s, r i ∈ w714333 p Z (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w732725
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w346921 (hr i (Finset.mem_insert_self i s))
      (ih fun j hj => hr j (Finset.mem_insert_of_mem hj))

theorem w952718 {z : A} (hz : z ∈ Z) : v545052 p z ∈ w714333 p Z 1 := by
  refine Submodule.subset_span ⟨{z}, 0, by simpa using hz, by simp, by simp, by simp⟩

theorem w076632 {z : A} (hz : z ∈ Z) : w476218 p z ∈ w714333 p Z p := by
  refine Submodule.subset_span ⟨0, {z}, by simp, by simpa using hz, by simp, by simp⟩

variable (p Z) in
def w887489 : w925180 (w499213 p A) where
  F a b := if a < 0 then ⊥ else (w714333 p Z (a.toNat + p * b)).toAddSubgroup
  mono := by
    intro a a' b b' ha hb
    by_cases h : a < 0
    · simp [h]
    · have h' : ¬ a' < 0 := by omega
      simp only [h, h', ↓reduceIte]
      refine Submodule.toAddSubgroup_mono (w251555 subset_rfl ?_)
      have := Nat.mul_le_mul_left p hb
      omega
  eq_zero_of_neg := by
    intro a b t ha ht
    simpa [ha] using ht
  one_mem := by simpa using (w732725 : (1 : w499213 p A) ∈ w714333 p Z 0)
  mul_mem := by
    intro a a' b b' s t hs ht
    by_cases ha : a < 0
    · simp [ha] at hs
      simp [hs]
    by_cases ha' : a' < 0
    · simp [ha'] at ht
      simp [ht]
    have h : ¬ a + a' < 0 := by omega
    simp only [ha, ha', h, ↓reduceIte, Submodule.mem_toAddSubgroup] at hs ht ⊢
    refine w251555 subset_rfl ?_ (w346921 hs ht)
    rw [mul_add]
    omega

theorem w072050 {a b : ℕ} {r : w499213 p A} : r ∈ (w887489 p Z).F a b ↔ r ∈ w714333 p Z (a + p * b) := by
  simp only [w887489, show ¬ (a : ℤ) < 0 by omega, ↓reduceIte, Int.toNat_natCast, Submodule.mem_toAddSubgroup]

def w302953 {φ : Type} (Z : φ → Set A) (β : φ → A) : Prop :=
  ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : w281707 p A, ∃ Φ : w499213 p A, Φ x₀ ≠ 0 ∧
    ∀ f, ∃ r ∈ w714333 p (Z f) (k * p), Φ = v545052 p (β f) ^ p * r

end w439130.w250134
