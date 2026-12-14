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
theorem w319274 {A B : M.Sub Unit} (h : A ≤ B) : v602622 A ≤ v602622 B := fun _ hx => h hx

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def w786356 (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def w269440 (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem w324643 {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem w245788 {e : ℕ} (f : Fin e → M.W) : v089970 M.W (ev K e) f () = ∑ i, f i := by
  simp [w830422, ev]

theorem w328474 {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem w948428 {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    v089970 M.W (w269440 K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by
  simp only [w830422, w269440]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

private theorem w941712 {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h2 : ∑ x ∈ Finset.range m, (if k + x < k then (k + x).choose j else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [Finset.sum_range_add, h2, add_zero, Finset.sum_congr rfl fun i hi =>
    (by simp [Finset.mem_range.1 hi] : (if i < k then i.choose j else 0) = i.choose j)]
  clear hk h2
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

theorem w039725 {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (v089970 M.W (w269440 K e) f) = co (j + 1) f := by
  simp only [co, w948428, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← w941712 (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem w064839 {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h : v089970 M.W (w269440 K e) f = 0) : f = 0 := by
  have S : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ (k : ℕ) then f k else 0) = 0 := by
    rintro (_ | m)
    · simpa using h₀
    · by_cases hm : m < e
      · have := congrFun h ⟨m, hm⟩
        rw [w948428] at this
        simpa only [Nat.add_one_le_iff, Pi.zero_apply] using this
      · exact Finset.sum_eq_zero fun k _ => by simp; omega
  funext i
  have := (S i).trans (S (i + 1)).symm
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at this
  · simpa using this
  · intro k _ hk
    have : (k : ℕ) ≠ i := fun e => hk (Fin.ext e)
    split_ifs <;> first | omega | simp
  · simp

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def w380327 (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  w264436 (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (w264436 fun j : Fin e => P (l - j)).v663963 (w786356 K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (w380327 A A' P e l).map (ev K e)

variable {A A' P}
theorem w862226 {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (w380327 A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ v602622 (A i) ∧ f i ∈ v602622 (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ v602622 (P (l - j)) := by
  change f ∈ (w264436 _).1 ∧ v089970 M.W (w786356 K e) f ∈ (w264436 _).1 ↔ _
  rw [w380618, w380618]
  refine and_congr Iff.rfl ⟨fun h j => ?_, fun h j => h j⟩
  by_cases hj : j < e
  · exact h ⟨j, hj⟩
  · rw [w324643 (not_lt.1 hj)]
    exact zero_mem _

theorem w754570 {e : ℕ} {l : ℤ} {y : M.W} : y ∈ v602622 (Val A A' P e l) ↔ ∃ f ∈ (w380327 A A' P e l).1, ∑ i, f i = y := by
  constructor
  · rintro ⟨f, hf, h⟩; exact ⟨f, hf, (w245788 f).symm.trans (congrFun h ())⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, funext fun _ => w245788 f⟩

theorem w589963 (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := by
  rintro _ ⟨f, hf, rfl⟩
  have := (w862226.1 hf).2 0
  rw [w328474, Nat.cast_zero, sub_zero] at this
  rw [w690527, w245788]
  exact this

theorem w503750 {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : w380327 A A' P e l = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (funext fun i => ?_)
  have : (fun _ : Unit => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (w862226.1 hf).1 i
  rw [h i i.2] at this
  exact congrFun ((Submodule.mem_bot K).1 this) ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem w983654 {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (w380327 A A' P (e + 1) l).1) (h₀ : ∑ i, f i = 0) :
    v089970 M.W (w269440 K e) f ∈ (w380327 A A' P e (l - 1)).1 := by
  have hf' := w862226.1 hf
  refine w862226.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  ·
    have hs : v089970 M.W (w269440 K e) f i = -∑ k : Fin (e + 1), if (k : ℕ) ≤ i then f k else 0 := by
      rw [w948428, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> first | omega | simp).trans h₀
    rw [hs]
    refine neg_mem (Submodule.sum_mem _ fun k _ => ?_)
    split_ifs with hk
    · exact w319274 (hA hk) (hf'.1 k).1
    · exact zero_mem _
  · rw [w948428]
    refine Submodule.sum_mem _ fun k _ => ?_
    split_ifs with hk
    · exact w319274 (hA' (by omega)) (hf'.1 k).2
    · exact zero_mem _
  · rw [w039725, show l - 1 - (j : ℤ) = l - ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    exact hf'.2 (j + 1)

theorem w388733 (e : ℕ) (l : ℤ) :
    w553964 (w380327 A A' P (e + 1) l) ≤ w553964 (Val A A' P (e + 1) l) + w553964 (w380327 A A' P e (l - 1)) := by
  set S := w380327 A A' P (e + 1) l
  set Z := S ⊓ v747052.Sub.v663963 (ev K (e + 1)) ⊥
  have h0 : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (w245788 f).symm.trans (congrFun ((Submodule.mem_bot K).1 hf.2) ())
  have w512847 : Z ⊓ v747052.Sub.v663963 (w269440 K e) ⊥ = ⊥ :=
    eq_bot_iff.2 fun f hf => (Submodule.mem_bot K).2 (w064839 (h0 f hf.1) ((Submodule.mem_bot K).1 hf.2))
  rw [w361357 (ev K (e + 1)) S, w361357 (w269440 K e) Z, w512847, w629957, add_zero]
  refine add_le_add le_rfl (w168669 ?_)
  rintro _ ⟨f, hf, rfl⟩
  exact w983654 hA hA' hf.1 (h0 f hf)

theorem w705260 {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    w553964 (w380327 A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, w553964 (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => rw [Finset.sum_range_zero, add_zero, w503750 h, w629957]
  | succ t ih =>
    have key : w553964 (w380327 A A' P (e + (t + 1)) l) ≤ w553964 (Val A A' P (e + (t + 1)) l) + w553964 (w380327 A A' P (e + t) (l - 1)) :=
      w388733 hA hA' (e + t) l
    rw [Finset.sum_range_succ']
    have hs : ∀ s ∈ Finset.range t, w553964 (Val A A' P (e + (t + 1 - (s + 1))) (l - ((s + 1 : ℕ) : ℤ))) =
        w553964 (Val A A' P (e + (t - s)) (l - 1 - s)) := fun s _ => by
      rw [show t + 1 - (s + 1) = t - s by omega, show l - ((s + 1 : ℕ) : ℤ) = l - 1 - s by push_cast; ring]
    rw [Finset.sum_congr rfl hs, Nat.sub_zero, Nat.cast_zero, sub_zero]
    linarith [ih (l - 1)]

end w357961.w080701.w072085
