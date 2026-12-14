module
public import P.M84161
public import P.M01722

@[expose] public section

open scoped BigOperators
namespace w883580
open w357961 w357961.w080701

variable (n k m : ℕ) (a c : ℤ)

def w510865 (g : Fin (n + 1) → ZMod m) : ℕ → ZMod m
  | 0 => (c : ZMod m) * g (Fin.last n)
  | d + 1 => g ⟨n - (d + 1), by omega⟩ + (a : ZMod m) * w510865 g d

def w881442 (g : Fin (n + 1) → ZMod m) : Fin (n + 1) → ZMod m := fun j =>
  if (j : ℕ) ≤ k ∨ (j : ℕ) = n then g j else w510865 n m a c g (n - j)

def w161941 (e : Fin (n + 1) → ZMod m) : Fin (n + 1) → ZMod m := fun j =>
  if h : (j : ℕ) ≤ k ∨ (j : ℕ) = n then e j else
    e j - (a : ZMod m) * (if (j : ℕ) + 1 = n then (c : ZMod m) * e (Fin.last n) else
      e ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩)

variable {n k m a c}

theorem w082526 (g : Fin (n + 1) → ZMod m) {j : ℕ} (hj : j < n) :
    w510865 n m a c g (n - j) = g ⟨j, by omega⟩ + (a : ZMod m) * w510865 n m a c g (n - j - 1) := by
  obtain ⟨d, hd⟩ : ∃ d, n - j = d + 1 := ⟨n - j - 1, by omega⟩
  rw [hd, w510865, show d + 1 - 1 = d by omega]
  congr 2
  exact Fin.ext (by simp only; omega)

theorem w667933 (g h : Fin (n + 1) → ZMod m) (d : ℕ) :
    w510865 n m a c (g + h) d = w510865 n m a c g d + w510865 n m a c h d := by
  induction d with
  | zero => simp [w510865, mul_add]
  | succ d ih => simp only [w510865, Pi.add_apply, ih]; ring

theorem w024385 (d : ℕ) : w510865 n m a c 0 d = 0 := by
  induction d with
  | zero => simp [w510865]
  | succ d ih => simp [w510865, ih]

theorem w125107 (g : Fin (n + 1) → ZMod m) : w161941 n k m a c (w881442 n k m a c g) = g := by
  funext j
  have hjl := j.isLt
  by_cases h : (j : ℕ) ≤ k ∨ (j : ℕ) = n
  · simp [w161941, w881442, h]
  · have hjn : (j : ℕ) < n := by omega
    have hlast : w881442 n k m a c g (Fin.last n) = g (Fin.last n) := by simp [w881442]
    simp only [w161941, h, dite_false, hlast]
    simp only [w881442, h, if_false]
    rw [w082526 g hjn]
    by_cases h1 : (j : ℕ) + 1 = n
    · rw [if_pos h1, show n - (j : ℕ) - 1 = 0 by omega, w510865]
      simp
    · rw [if_neg h1]
      have h2 : ¬ ((j : ℕ) + 1 ≤ k ∨ (j : ℕ) + 1 = n) := by omega
      simp only [h2, if_false, show n - ((j : ℕ) + 1) = n - (j : ℕ) - 1 by omega]
      simp

def w754699 : (Fin (n + 1) → ZMod m) →+ (Fin (n + 1) → ZMod m) where
  toFun := w881442 n k m a c
  map_zero' := by funext j; simp [w881442, w024385]
  map_add' g h := by funext j; simp only [w881442, Pi.add_apply]; split_ifs <;> simp [w667933]

theorem w278566 [NeZero m] : Function.Surjective (w881442 n k m a c) :=
  Finite.injective_iff_surjective.mp (Function.LeftInverse.injective (w125107 (k := k) (a := a) (c := c)))

theorem w674758 [NeZero m] {G : w131897 → (Fin (n + 1) → ZMod m)} (hG : w369767 G) :
    w369767 (fun ω => w881442 n k m a c (G ω)) :=
  w369767.comp hG (w904530 (w754699 (n := n) (k := k) (m := m) (a := a) (c := c)) w278566)

theorem w831750 (g : Fin (n + 1) → ZMod m) (ℓ H : ℕ → ℤ)
    (htop : g (Fin.last n) = (H n : ZMod m))
    (hg : ∀ i (hi : i < n), k < i → g ⟨i, by omega⟩ = (ℓ i : ZMod m))
    (hH : ∀ j, k < j → j < n → H j = ℓ j + a * (if j + 1 = n then c * H n else H (j + 1)))
    {j : ℕ} (hkj : k < j) (hjn : j < n) : w510865 n m a c g (n - j) = (H j : ZMod m) := by
  have key : ∀ t j, j + t + 1 = n → k < j → w510865 n m a c g (n - j) = (H j : ZMod m) := by
    intro t
    induction t with
    | zero =>
      intro j hj hkj
      rw [w082526 g (by omega), hg j (by omega) hkj, show n - j - 1 = 0 by omega, w510865, htop,
        hH j hkj (by omega), if_pos (by omega)]
      push_cast
      ring
    | succ t ih =>
      intro j hj hkj
      rw [w082526 g (by omega), hg j (by omega) hkj, show n - j - 1 = n - (j + 1) by omega,
        ih (j + 1) (by omega) (by omega), hH j hkj (by omega), if_neg (by omega)]
      push_cast
      ring
  exact key (n - j - 1) j (by omega) hkj

theorem w370327 {ι : Type} (s : Finset ι) (A : ι → w131897 → Prop) :
    v780494 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, v780494 (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [v724198.w206529 fun ω h => by simp at h]
    simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb]
    refine le_trans (v724198.w268309 (B := A b) (C := fun ω => ∃ i ∈ s, A i ω) fun ω hB hC h => ?_)
      (add_le_add le_rfl ih)
    obtain ⟨i, hi, hA⟩ := h
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hB hA
    · exact hC ⟨i, hi, hA⟩
end w883580
