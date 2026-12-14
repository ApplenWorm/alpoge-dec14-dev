module

public import P.M30828

@[expose] public section

noncomputable section
namespace w387988.w897473
namespace w584400

open Polynomial w621536 w526214 w954733

section w077896

variable {L : Type} [Field L]

def w077896 (c : L[X]) (d N : ℕ) : Prop := c = 0 ∨ c.natDegree + d ≤ N

theorem w094677 (d N : ℕ) : w077896 (0 : L[X]) d N := Or.inl rfl

theorem w077896.mono {c : L[X]} {d d' N N' : ℕ} (h : w077896 c d N) (hd : d' ≤ d) (hN : N ≤ N') : w077896 c d' N' :=
  h.imp id fun h => by omega

theorem w077896.add {a b : L[X]} {d N : ℕ} (ha : w077896 a d N) (hb : w077896 b d N) : w077896 (a + b) d N := by
  rcases ha with rfl | ha
  · simpa using hb
  rcases hb with rfl | hb
  · rw [add_zero]; exact Or.inr ha
  right
  have := (natDegree_add_le a b).trans (max_le (Nat.le_sub_of_add_le ha) (Nat.le_sub_of_add_le hb))
  omega

theorem w077896.v480196 {a : L[X]} {d N : ℕ} (ha : w077896 a d N) : w077896 (-a) d N := by
  rcases ha with rfl | ha
  · simp [w094677]
  · exact Or.inr (by rwa [natDegree_neg])

theorem w077896.v121055 {a b : L[X]} {d N : ℕ} (ha : w077896 a d N) (hb : w077896 b d N) : w077896 (a - b) d N := by
  rw [sub_eq_add_neg]; exact ha.add hb.v480196

theorem w077896.v078602 {α : Type} (s : Finset α) (f : α → L[X]) {d N : ℕ} (h : ∀ i ∈ s, w077896 (f i) d N) :
    w077896 (∑ i ∈ s, f i) d N :=
  Finset.sum_induction _ (fun c => w077896 c d N) (fun _ _ => w077896.add) (w094677 d N) h

theorem w077896.v731108 {c : L[X]} {d N : ℕ} (Q : L[X]) (h : w077896 c d N) : w077896 (Q * c) d (Q.natDegree + N) := by
  rcases h with rfl | h
  · simp [w094677]
  · exact Or.inr (by have := natDegree_mul_le (p := Q) (q := c); omega)

theorem w077896.mul {a b : L[X]} {d₁ d₂ N₁ N₂ d : ℕ} (ha : w077896 a d₁ N₁) (hb : w077896 b d₂ N₂) (r : L[X])
    (hr : r = 0 ∨ r.natDegree + d ≤ d₁ + d₂) : w077896 (a * b * r) d (N₁ + N₂) := by
  rcases ha with rfl | ha
  · simp [w094677]
  rcases hb with rfl | hb
  · simp [w094677]
  rcases hr with rfl | hr
  · simp [w094677]
  right
  have h1 := natDegree_mul_le (p := a * b) (q := r)
  have h2 := natDegree_mul_le (p := a) (q := b)
  omega

theorem w077896.v079592 {c Q : L[X]} {d N : ℕ} (hQ : Q ≠ 0) (h : w077896 (Q * c) d (Q.natDegree + N)) :
    w077896 c d N := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact w094677 d N
  rcases h with h | h
  · exact absurd h (mul_ne_zero hQ hc)
  · rw [natDegree_mul hQ hc] at h
    exact Or.inr (by omega)

end w077896

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (Y : v938478 P)

theorem w854006 {a b : Fin (𝓑.m + 1) → P.L[X]} {N N' : ℕ} (ha : ∀ l, w077896 (a l) (𝓑.d l) N)
    (hb : ∀ l, w077896 (b l) (𝓑.d l) N') (c : Fin (𝓑.m + 1)) : w077896 (w438611 𝓑 a b c) (𝓑.d c) (N + N') := by
  refine w077896.v078602 _ _ fun l _ => w077896.v078602 _ _ fun l' _ => w077896.mul (ha l) (hb l') _ ?_
  by_cases h : 𝓑.table l l' c = 0
  · left; simp [h]
  · right
    rw [natDegree_map_eq_of_injective (algebraMap k P.L).injective]
    exact 𝓑.w495396 l l' c h

def w260266 : Subalgebra P.L Y.E where
  carrier := {f | ∃ Q : P.L[X], Q ≠ 0 ∧ ∃ c : Fin (𝓑.m + 1) → P.L[X],
    (∀ l, w077896 (c l) (𝓑.d l) Q.natDegree) ∧ aeval (Y.y 𝓑.t) Q * f = v248192 𝓑 Y.y c}
  mul_mem' := by
    rintro f g ⟨Q, hQ, c, hc, hf⟩ ⟨Q', hQ', c', hc', hg⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', w438611 𝓑 c c', fun l => ?_, ?_⟩
    · rw [natDegree_mul hQ hQ']; exact w854006 hc hc' l
    · rw [← w314262, ← hf, ← hg, map_mul]; ring
  add_mem' := by
    rintro f g ⟨Q, hQ, c, hc, hf⟩ ⟨Q', hQ', c', hc', hg⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', fun l => Q' * c l + Q * c' l, fun l => ?_, ?_⟩
    · rw [natDegree_mul hQ hQ']
      exact (((hc l).v731108 Q').add (((hc' l).v731108 Q).mono le_rfl (by omega))).mono le_rfl (by omega)
    · rw [show (fun l => Q' * c l + Q * c' l) = (fun l => Q' * c l) + (fun l => Q * c' l) from rfl, w952185,
        w182032, w182032, ← hf, ← hg, map_mul]
      ring
  algebraMap_mem' c := ⟨1, one_ne_zero, fun l => if l = 0 then C c else 0, fun l => by
      by_cases h : l = 0
      · subst h; right; simp [𝓑.d_zero]
      · left; simp [h],
    by rw [w352870, map_one, one_mul]⟩

theorem w561637 {f : Y.E} : f ∈ w260266 Y ↔ ∃ Q : P.L[X], Q ≠ 0 ∧ ∃ c : Fin (𝓑.m + 1) → P.L[X],
    (∀ l, w077896 (c l) (𝓑.d l) Q.natDegree) ∧ aeval (Y.y 𝓑.t) Q * f = v248192 𝓑 Y.y c := Iff.rfl

theorem w444662 (j : 𝓑.v185394 ⊕ ι) {f : Y.E} (hf : f ∈ w260266 Y) : Y.pd j f ∈ w260266 Y := by
  obtain ⟨Q, hQ, c, hc, hf⟩ := hf
  refine ⟨Q * Q, mul_ne_zero hQ hQ, fun l => Q * w043140 (P.pd j) (c l) - w043140 (P.pd j) Q * c l,
    fun l => ?_, ?_⟩
  · rw [natDegree_mul hQ hQ]
    refine w077896.v121055 (w077896.v731108 Q ?_) (((hc l).v731108 _).mono le_rfl ?_)
    · rcases hc l with h | h
      · left; rw [h]; ext n; simp [w658013]
      · right; have := w844308 (P.pd j) (c l); omega
    · have := w844308 (P.pd j) Q; omega
  · have e := congrArg (Y.pd j) hf
    rw [Derivation.leibniz, w388025, w810570, smul_eq_mul, smul_eq_mul] at e
    rw [show (fun l => Q * w043140 (P.pd j) (c l) - w043140 (P.pd j) Q * c l) =
      (fun l => Q * w043140 (P.pd j) (c l)) - (fun l => w043140 (P.pd j) Q * c l) from rfl, w004155,
      w182032, w182032, ← e, ← hf, map_mul]
    ring

end w584400
end w387988.w897473
