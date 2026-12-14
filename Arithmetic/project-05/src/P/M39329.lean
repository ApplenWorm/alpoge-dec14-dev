module

public import P.M19127
public import P.M38654

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701.w072085
open w904492 w322504
variable {K : Type} [Field K] {M : w322504.{0} K}

def v602622 (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)
theorem w690527 {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ v602622 A := Iff.rfl
theorem w319274 {A B : M.Sub Unit} (h : A ≤ B) : v602622 A ≤ v602622 B := fun _ hw => h hw

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def w786356 (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def w269440 (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem w324643 {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem w245788 {e : ℕ} (f : Fin e → M.W) : v089970 M.W (ev K e) f () = ∑ i, f i := by simp [w830422, ev]

theorem w328474 {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem w948428 {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    v089970 M.W (w269440 K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by simp [w830422, w269440]

private theorem w941712 {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  have : ∀ k, ∑ i ∈ Finset.range k, i.choose j = k.choose (j + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]
  rw [← this, Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem w039725 {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (v089970 M.W (w269440 K e) f) = co (j + 1) f := by
  simp only [co, w948428, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← w941712 (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem w064839 {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : v089970 M.W (w269440 K e) f = 0) : f = 0 := by
  have tail : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ k then f k else 0) = 0 := fun n => by
    cases n with
    | zero => simpa using h₀
    | succ n =>
      rcases lt_or_ge n e with hn | hn
      · exact (w948428 f ⟨n, hn⟩).symm.trans (congrFun h _)
      · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by have := k.2; omega)
  funext i
  have : ∑ k : Fin (e + 1), (if (i : ℕ) ≤ k then f k else 0) =
      f i + ∑ k : Fin (e + 1), (if (i : ℕ) + 1 ≤ k then f k else 0) := by
    rw [← Fintype.sum_ite_eq i f, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy i k with hk | rfl | hk
    · simp [hk.ne, hk.le, Nat.succ_le_of_lt hk]
    · simp
    · have : (k : ℕ) < i := hk
      rw [ite_eq_right (by omega), ite_eq_right hk.ne', ite_eq_right (by omega), add_zero]
  rwa [tail, tail, add_zero, eq_comm] at this

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def w380327 (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  w264436 (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (w264436 fun j : Fin e => P (l - j)).v663963 (w786356 K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (w380327 A A' P e l).map (ev K e)

variable {A A' P}
theorem w862226 {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (w380327 A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ v602622 (A i) ∧ f i ∈ v602622 (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ v602622 (P (l - j)) := by
  refine and_congr (w380618 _ _) ((w380618 _ _).trans ⟨fun h j => ?_, fun h j => h j⟩)
  rcases lt_or_ge j e with hj | hj
  · exact h ⟨j, hj⟩
  · rw [w324643 hj]; exact zero_mem _

theorem w754570 {e : ℕ} {l : ℤ} {y : M.W} : y ∈ v602622 (Val A A' P e l) ↔ ∃ f ∈ (w380327 A A' P e l).1, ∑ i, f i = y :=
  ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (w245788 f).symm.trans (congrFun h ())⟩,
    fun ⟨f, hf, h⟩ => ⟨f, hf, funext fun _ => (w245788 f).trans h⟩⟩

theorem w589963 (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := fun y hy => by
  obtain ⟨f, hf, h⟩ := w754570.1 (w690527.1 hy)
  have := (w862226.1 hf).2 0
  rwa [w328474, h, Nat.cast_zero, sub_zero] at this

theorem w503750 {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : w380327 A A' P e l = ⊥ :=
  le_bot_iff.1 fun f hf => funext fun i => by
    have : (fun _ => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (w862226.1 hf).1 i
    rw [h i i.2] at this
    exact congrFun this ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem w983654 {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (w380327 A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    v089970 M.W (w269440 K e) f ∈ (w380327 A A' P e (l - 1)).1 := by
  obtain ⟨h₁, h₂⟩ := w862226.1 hf
  refine w862226.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · have : v089970 M.W (w269440 K e) f i = -∑ k : Fin (e + 1), if (i : ℕ) < k then 0 else f k := by
      rw [eq_neg_iff_add_eq_zero, w948428, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> simp).trans h₀
    rw [this]
    refine neg_mem (sum_mem fun k _ => ?_)
    split_ifs with hk
    exacts [zero_mem _, w319274 (hA (not_lt.1 hk)) (h₁ k).1]
  · rw [w948428]
    refine sum_mem fun k _ => ?_
    split_ifs with hk
    exacts [w319274 (hA' (by omega)) (h₁ k).2, zero_mem _]
  · rw [w039725, show l - 1 - j = l - (j + 1 : ℕ) by push_cast; ring]
    exact h₂ (j + 1)

theorem w388733 (e : ℕ) (l : ℤ) :
    w553964 (w380327 A A' P (e + 1) l) ≤ w553964 (Val A A' P (e + 1) l) + w553964 (w380327 A A' P e (l - 1)) := by
  set Z : M.Sub (Fin (e + 1)) := w380327 A A' P (e + 1) l ⊓ v747052.Sub.v663963 (ev K (e + 1)) ⊥ with w512847
  have zero : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (w245788 f).symm.trans (congrFun hf.2 ())
  have ker : Z ⊓ v747052.Sub.v663963 (w269440 K e) ⊥ = ⊥ := le_bot_iff.1 fun f hf => w064839 (zero f hf.1) hf.2
  have im : Z.map (w269440 K e) ≤ w380327 A A' P e (l - 1) := by
    rintro _ ⟨f, hf, rfl⟩
    exact w983654 hA hA' hf.1 (zero f hf)
  rw [w361357 (ev K (e + 1)), ← w512847, w361357 (w269440 K e) Z, ker, w629957, add_zero]
  exact add_le_add le_rfl (w168669 im)

theorem w705260 {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    w553964 (w380327 A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, w553964 (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => simp [w503750 h, w629957]
  | succ t ih =>
    rw [Finset.sum_range_succ', add_comm (∑ s ∈ Finset.range t, _), Nat.sub_zero, Nat.cast_zero, sub_zero]
    refine (w388733 hA hA' (e + t) l).trans (add_le_add le_rfl ((ih _).trans_eq ?_))
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.add_sub_add_right, show l - 1 - s = l - (s + 1 : ℕ) by push_cast; ring]

end w357961.w080701.w072085
