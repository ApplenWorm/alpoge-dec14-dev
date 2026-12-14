import Mathlib

set_option autoImplicit false
namespace w581521.LT.R
open Matrix Finset

def w413376 : List (List ℤ) :=
  [[1,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],
   [1,0,1,0,0,0,0],[0,1,0,1,0,0,0],[0,0,1,1,0,0,0],[0,0,0,1,1,0,0],[0,0,0,0,1,1,0],[0,0,0,0,0,1,1],[1,0,1,1,0,0,0],
   [0,1,1,1,0,0,0],[0,1,0,1,1,0,0],[0,0,1,1,1,0,0],[0,0,0,1,1,1,0],[0,0,0,0,1,1,1],[1,1,1,1,0,0,0],[1,0,1,1,1,0,0],
   [0,1,1,1,1,0,0],[0,1,0,1,1,1,0],[0,0,1,1,1,1,0],[0,0,0,1,1,1,1],[1,1,1,1,1,0,0],[1,0,1,1,1,1,0],[0,1,1,2,1,0,0],
   [0,1,1,1,1,1,0],[0,1,0,1,1,1,1],[0,0,1,1,1,1,1],[1,1,1,2,1,0,0],[1,1,1,1,1,1,0],[1,0,1,1,1,1,1],[0,1,1,2,1,1,0],
   [0,1,1,1,1,1,1],[1,1,2,2,1,0,0],[1,1,1,2,1,1,0],[1,1,1,1,1,1,1],[0,1,1,2,2,1,0],[0,1,1,2,1,1,1],[1,1,2,2,1,1,0],
   [1,1,1,2,2,1,0],[1,1,1,2,1,1,1],[0,1,1,2,2,1,1],[1,1,2,2,2,1,0],[1,1,2,2,1,1,1],[1,1,1,2,2,1,1],[0,1,1,2,2,2,1],
   [1,1,2,3,2,1,0],[1,1,2,2,2,1,1],[1,1,1,2,2,2,1],[1,2,2,3,2,1,0],[1,1,2,3,2,1,1],[1,1,2,2,2,2,1],[1,2,2,3,2,1,1],
   [1,1,2,3,2,2,1],[1,2,2,3,2,2,1],[1,1,2,3,3,2,1],[1,2,2,3,3,2,1],[1,2,2,4,3,2,1],[1,2,3,4,3,2,1],[2,2,3,4,3,2,1]]
def pm (L : List (List ℤ)) : List (List ℤ) := L ++ L.map (·.map Neg.neg)
def w589363 (n : ℕ) (l : List ℤ) : Fin n → ℤ := fun i => l.getD i 0
def v409239 : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + v409239 l m
  | _, _ => 0
def w778835 : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (w778835 n).flatMap fun l => [-1 :: l, 0 :: l, 1 :: l]
theorem w877276 {n : ℕ} (x : Fin n → ℤ) : w589363 n (List.ofFn x) = x := funext fun i => by simp [w589363]
theorem w607615 {n : ℕ} (l : List ℤ) (x : Fin n → ℤ) : v409239 l (List.ofFn x) = w589363 n l ⬝ᵥ x := by
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n i => cases l <;> simp [v409239, w589363, dotProduct, Fin.sum_univ_succ, i]
theorem w905996 {n : ℕ} (x : Fin n → ℤ) (h : ∀ i, -1 ≤ x i ∧ x i ≤ 1) : List.ofFn x ∈ w778835 n := by
  induction n with
  | zero => simp [w778835]
  | succ n i =>
    refine List.mem_flatMap.2 ⟨_, i (fun j => x j.succ) fun j => h _, ?_⟩
    have := h 0
    simp only [List.ofFn_succ, List.mem_cons, List.cons.injEq, and_true]
    omega
structure w189047 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (L : List (List ℤ)) (g : ℤ) (d : ℕ) : Prop where
  nd : L.Nodup ∧ ∀ l ∈ L, List.ofFn (w589363 n l) = l ∧ w589363 n l ⬝ᵥ M *ᵥ w589363 n l = 2
  one : ∀ i, List.ofFn (Pi.single i 1 : Fin n → ℤ) ∈ L
  w785338 : ∀ l ∈ L, ∀ i, List.ofFn (w589363 n l - Pi.single i ((w589363 n l ᵥ* M) i)) ∈ L
  w825663 : ∀ i j, (L.map fun l => (w589363 n l ᵥ* M) i * w589363 n l j).sum = if i = j then g else 0
  min : ∀ x ∈ w778835 n, (∀ l ∈ L, -1 ≤ v409239 l x ∧ v409239 l x ≤ 1) → x = List.replicate n 0 ∨ L.countP (v409239 · x = 1) = d
def w438664 := pm w413376
def w939296 := pm ((w413376.filter (·.getD 6 0 = 0)).map (·.take 6))
theorem w177578 : w189047 CartanMatrix.E₇ w438664 36 27 ∧ w438664.length = 126 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
theorem w924355 : w189047 CartanMatrix.E₆ w939296 24 16 ∧ w939296.length = 72 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

def w933418 (n : ℕ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℤ := of fun a => Pi.single ⟨min a (n + 1), by omega⟩ 1 +
  Pi.single ⟨min (a + 1) (n + 2), by omega⟩ (if a.1 = n + 2 then 1 else -1)
theorem w060070 (n : ℕ) : CartanMatrix.D (n + 3) = w933418 n * (w933418 n)ᵀ ∧
    ∀ i j, (∃ v, v ᵥ* w933418 n = Pi.single i 1 + Pi.single j 1) ∧ ∃ v, v ᵥ* w933418 n = Pi.single i 1 - Pi.single j 1 := by
  let M := w933418 n
  let Λ := LinearMap.range M.vecMulLinear
  have r : ∀ a, M a ∈ Λ := fun a => ⟨Pi.single a 1, single_one_vecMul a M⟩
  have s : ∀ i, Pi.single 0 1 - Pi.single i 1 ∈ Λ := fun i => by
    induction i using Fin.induction with
    | zero => simp
    | succ i h =>
      convert add_mem h (r i.castSucc) using 1
      ext j
      have := i.2
      simp only [M, w933418, of_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
  refine ⟨Matrix.ext fun a b => ?_, fun i j => ⟨(?_ : _ ∈ Λ), (?_ : _ ∈ Λ)⟩⟩
  · change _ = (_ + _) ⬝ᵥ M b
    simp only [M, w933418, CartanMatrix.D, add_dotProduct, single_dotProduct, of_apply, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  · convert sub_mem (add_mem (r (Fin.last _)) (add_mem (s ⟨n + 1, by omega⟩) (s (Fin.last _)))) (add_mem (s i) (s j)) using 1
    rw [show M (Fin.last _) = Pi.single ⟨n + 1, by omega⟩ 1 + Pi.single (Fin.last _) 1 from funext fun j => by simp [M, w933418, Fin.last]]
    abel
  convert sub_mem (s j) (s i) using 1
  abel

end w581521.LT.R
