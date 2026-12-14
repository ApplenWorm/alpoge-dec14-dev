module
public import P.M48164
public import P.M07945
public import P.M41141
public import P.M24467

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter

open Classical in
def w710799 (g : w566519) (f : ℕ → ℕ) : ℝ → ℕ := fun μ =>
  ∑ i ∈ Finset.range g.K, if μ ∈ g.w158275 i then f i else 0

def w794213 (k : ℕ) : v617641 → ℝ≥0
  | none => k
  | some _ => 0

def w002081 {w : w883580.w178017} {sc : w816080} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} [NeZero q] (m k : ℕ)
    (J : w.w514595 sc q a) (q' : ℕ) [NeZero q'] (ϖ : ℝ≥0) (R : ℕ) : w889322 w (Unit × Fin (m + 1) → ZMod q') :=
  w966174 ϖ R fun v => v173046.v493246 (fun _ : Unit × Fin (m + 1) => q') v (w794213 k v)
    (v173046.w782227 (Q := fun _ : Unit × Fin (m + 1) => q) (w794213 k v) fun _ => J)

def w967363 {w : w883580.w178017} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : w566519) (f : ℕ → ℕ) (P : Nat.Primes)
    (E : w131897 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then v795985.v475459 (w.sys P h) n ϖ m k (w710799 g f) fun o i => E o ((), i) else 0

def w601501 (r m k n : ℕ) (g : w566519) (i₀ kl w202795 : ℕ) : w228079 m := fun i j μ =>
  (if j < n then ((5 * r - k : ℕ) : ℝ≥0) else 0) + (5 * m : ℝ≥0) * v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), i) j μ

def w221593 {w : w883580.w178017} (r m k n : ℕ) (g : w566519) (i₀ kl w202795 : ℕ) (P : Nat.Primes)
    (E : w131897 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then w883580.Cone.v896483 (w.sys P h) n (w601501 r m k n g i₀ kl w202795) fun o i => E o ((), i) else 0

def w557181 (g : w566519) (f : ℕ → ℕ) (r k : ℕ) (α : Unit × Fin (r + 1)) : ℕ → ℝ → ℝ≥0 :=
  if (α.2 : ℕ) < k then 0 else w501028 g f

def w929982 (g : w566519) (f : ℕ → ℕ) (r m : ℕ) (α : Unit × Fin (r + 1)) : ℕ → ℝ → ℝ≥0 :=
  if m < (α.2 : ℕ) then 0 else w501028 g f

def w703146 {w : w883580.w178017} {sc : w816080} {g : w566519} {f : ℕ → ℕ} {Q : ℕ} [NeZero Q] (r k m : ℕ)
    (J₁ : ∀ α, w.w514595 sc Q (w557181 g f r k α)) (w119405 : ∀ α, w.w514595 sc Q (w929982 g f r m α)) (q' : ℕ) [NeZero q']
    (ϖ : ℝ≥0) (R : ℕ) : w889322 w (Unit × Fin (r + 1) → ZMod q') :=
  w966174 ϖ R fun v => match v with
    | none => v173046.v493246 (fun _ : Unit × Fin (r + 1) => q') none 0 (v173046.w782227 (Q := fun _ => Q) 0 w119405)
    | some u => v173046.v493246 (fun _ : Unit × Fin (r + 1) => q') (some u) 0 (v173046.w782227 (Q := fun _ => Q) 0 J₁)

def w142633 {w : w883580.w178017} {r : ℕ} (n : ℕ) (a : w228079 r) (P : Nat.Primes)
    (E : w131897 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then w883580.Cone.v896483 (w.sys P h) n a fun o i => E o ((), i) else 0

def w751062 {P : Nat.Primes} {n r : ℕ} (k m : ℕ) (E : w131897 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    w131897 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) :=
  fun o α => v795985.v121055 r k m (fun l => E o ((), l)) α.2

end w920300.v359527
