module

public import P.M74281
public import P.M21443
public import P.M22305

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w560388 w920300.w296662 w920300.w296662.w565755
open w357961.w080701 (w702044 w617383 v663444)

namespace w568932

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem w924933 (u v : List (w617383 p m × w702044 p)) : w658767 (u ++ v) = w658767 u + w658767 v := by
  simp [w658767, List.map_append, List.sum_append]

theorem w604997 {ι : Type} (L : List ι) (f : ι → List (w617383 p m × w702044 p)) :
    w658767 (L.flatMap f) = (L.map fun i => w658767 (f i)).sum := by
  induction L with
  | nil => simp [w658767]
  | cons a L ih => simp [List.flatMap_cons, w924933, ih]

theorem w100388 (l c : ℕ) (hc : c < m + 1) :
    w018176 (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : w617383 p m) = Finsupp.single l ((p : v608917 p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold w018176
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def w282259 (l : ℕ) (t : ℕ → w702044 p) (n : ℕ) : List (w617383 p m × w702044 p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem w721719 (l : ℕ) (t : ℕ → w702044 p) (n : ℕ) (hn : n ≤ m + 1) :
    w658767 (w282259 (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n, (p : v608917 p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [w282259, w658767]
  | succ n ih =>
    have hlast := w100388 (p := p) (m := m) l n (by omega)
    rw [w282259, List.range_succ, List.map_append, w924933, ← w282259, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [w658767, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end w568932

open w568932 in
theorem w794365 : w568932 := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => w282259 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, w282259, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have w308160 : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [w308160]
  · intro l
    rw [w604997, Finset.sum_map_toList w.support fun i => w658767 (w282259 (m := m) i (t i) (m + 1))]
    simp only [w721719 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end w920300.w296662.w565755.v084879
