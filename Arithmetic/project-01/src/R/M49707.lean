import Mathlib
import R.M91027
import R.M99152

universe u

noncomputable section

namespace w947660

structure w696434 where
  w736107 : ∀ T : w933046.{u},
    (∀ S : w933046.{u}, S.dim < T.dim → S.v623521) → ℕ → T.v623521
  w899051 : ∀ T : w933046.{u},
    (∀ S : w933046.{u}, S.dim ≤ T.dim → S.v623521) → T.v623521
  w196899 : ∀ T : w933046.{u},
    (∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) → T.v623521

namespace w696434

def w645358 (B : w696434.{u}) (L : w015599.{u}) (j : ℕ) :
    w015599.{u} :=
  fun T => B.w736107 T (fun S _ => L S) j

theorem w967004 (B : w696434.{u}) (L : w015599.{u}) (j : ℕ)
    (T : w933046.{u}) :
    B.w645358 L j T = B.w736107 T (fun S _ => L S) j := rfl

def w506807 (B : w696434.{u}) (D : ℕ → w015599.{u}) :
    w015599.{u} :=
  fun T => B.w196899 T (fun S _ j => D j S)

theorem w026098 (B : w696434.{u}) (D : ℕ → w015599.{u})
    (T : w933046.{u}) :
    B.w506807 D T = B.w196899 T (fun S _ j => D j S) := rfl

def w984016 (B : w696434.{u}) (A : w015599.{u}) :
    w015599.{u} :=
  fun T => B.w899051 T (fun S _ => A S)

theorem w830392 (B : w696434.{u}) (A : w015599.{u})
    (T : w933046.{u}) :
    B.w984016 A T = B.w899051 T (fun S _ => A S) := rfl

def v791119 (B : w696434.{u}) (L : w534677.{u}) : w534677.{u} where
  w899051 := B.w984016 (B.w506807 (fun j => B.w645358 L.w899051 j))
  w196899 := B.w506807 (fun j => B.w645358 L.w899051 j)

@[simp] theorem w877154 (B : w696434.{u}) (L : w534677.{u}) :
    (B.v791119 L).w196899 = B.w506807 (fun j => B.w645358 L.w899051 j) := rfl

@[simp] theorem w600866 (B : w696434.{u}) (L : w534677.{u}) :
    (B.v791119 L).w899051 =
      B.w984016 (B.w506807 (fun j => B.w645358 L.w899051 j)) := rfl

def w721574 (B : w696434.{u}) : ℕ → w534677.{u}
  | 0 => w296028.{u}
  | n + 1 => B.v791119 (B.w721574 n)

def w022994 (B : w696434.{u}) (n : ℕ) : w534677.{u} := B.v791119 (B.w721574 n)

@[simp] theorem w192283 (B : w696434.{u}) :
    B.w721574 0 = w296028.{u} := rfl

theorem w166939 (B : w696434.{u}) (n : ℕ) :
    B.w022994 n = B.v791119 (B.w721574 n) := rfl

@[simp] theorem w215762 (B : w696434.{u}) (n : ℕ) :
    B.w721574 (n + 1) = B.w022994 n := rfl

def w011896 (B : w696434.{u}) (n : ℕ) (j : ℕ) : w015599.{u} :=
  B.w645358 (B.w721574 n).w899051 j

theorem w747315 (B : w696434.{u}) (n : ℕ) :
    (B.w022994 n).w196899 = B.w506807 (fun j => B.w011896 n j) := rfl

theorem w364967 (B : w696434.{u}) (n : ℕ) :
    (B.w022994 n).w899051 = B.w984016 (B.w022994 n).w196899 := rfl

structure w089194 (B : w696434.{u}) : Prop where
  w771762 : ∀ (n : ℕ) (L O : w015599.{u}),
    w715467 (fun d => d < n) L O →
    ∀ j : ℕ, w883508 (fun d => d ≤ n) j (B.w645358 L j) L
  w533633 : ∀ (n : ℕ) (L O : w015599.{u}),
    w715467 (fun d => d < n) L O →
    w516871 (fun d => d ≤ n) (fun j => B.w645358 L j)
  w710213 : ∀ (n : ℕ) (A L : w015599.{u}),
    w398405 (fun d => d ≤ n) A L →
    w715467 (fun d => d ≤ n) (B.w984016 A) A
  w956703 : ∀ (n : ℕ) (D : ℕ → w015599.{u}) (L O : w015599.{u}),
    w715467 (fun d => d < n) L O →
    (∀ j : ℕ, w883508 (fun d => d ≤ n) j (D j) L) →
    w516871 (fun d => d ≤ n) D →
    w398405 (fun d => d ≤ n) (B.w506807 D) L

private theorem w040910 (B : w696434.{u}) (L L' : w534677.{u})
    (T : w933046.{u})
    (h : ∀ S : w933046.{u}, S.dim < T.dim → L.w899051 S = L'.w899051 S) :
    (B.v791119 L).w196899 T = (B.v791119 L').w196899 T := by
  have w990265 : (fun (S : w933046.{u}) (_ : S.dim ≤ T.dim) (j : ℕ) =>
        B.w645358 L.w899051 j S)
      = (fun (S : w933046.{u}) (_ : S.dim ≤ T.dim) (j : ℕ) =>
        B.w645358 L'.w899051 j S) := by
    funext S hS j
    have hinner : (fun (S' : w933046.{u}) (_ : S'.dim < S.dim) => L.w899051 S')
        = (fun (S' : w933046.{u}) (_ : S'.dim < S.dim) => L'.w899051 S') := by
      funext S' h'
      exact h S' (lt_of_lt_of_le h' hS)
    show B.w736107 S (fun S' _ => L.w899051 S') j
        = B.w736107 S (fun S' _ => L'.w899051 S') j
    exact congrArg (fun f => B.w736107 S f j) hinner
  show B.w196899 T (fun S _ j => B.w645358 L.w899051 j S)
      = B.w196899 T (fun S _ j => B.w645358 L'.w899051 j S)
  exact congrArg (B.w196899 T) w990265

private theorem w740576 (B : w696434.{u}) (L L' : w534677.{u})
    (T : w933046.{u})
    (h : ∀ S : w933046.{u}, S.dim < T.dim → L.w899051 S = L'.w899051 S) :
    (B.v791119 L).w899051 T = (B.v791119 L').w899051 T := by
  have w990265 : (fun (S : w933046.{u}) (_ : S.dim ≤ T.dim) => (B.v791119 L).w196899 S)
      = (fun (S : w933046.{u}) (_ : S.dim ≤ T.dim) => (B.v791119 L').w196899 S) := by
    funext S hS
    exact w040910 B L L' S (fun S' h' => h S' (lt_of_lt_of_le h' hS))
  show B.w899051 T (fun S _ => (B.v791119 L).w196899 S)
      = B.w899051 T (fun S _ => (B.v791119 L').w196899 S)
  exact congrArg (B.w899051 T) w990265

private theorem w582387 (B : w696434.{u}) :
    ∀ (d : ℕ) (T : w933046.{u}), T.dim ≤ d → ∀ m M : ℕ, d < m → m ≤ M →
      (B.w721574 m).w899051 T = (B.w721574 M).w899051 T ∧
        (B.w721574 m).w196899 T = (B.w721574 M).w196899 T := by
  intro d
  induction d with
  | zero =>
      intro T hT m M hm hmM
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h0 : ∀ S : w933046.{u}, S.dim < T.dim →
          (B.w721574 m').w899051 S = (B.w721574 M').w899051 S := by
        intro S hS
        exact absurd (lt_of_lt_of_le hS hT) (Nat.not_lt_zero _)
      exact ⟨w740576 B (B.w721574 m') (B.w721574 M') T h0,
        w040910 B (B.w721574 m') (B.w721574 M') T h0⟩
  | succ d ih =>
      intro T hT m M hm hmM
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h0 : ∀ S : w933046.{u}, S.dim < T.dim →
          (B.w721574 m').w899051 S = (B.w721574 M').w899051 S := by
        intro S hS
        exact (ih S (by omega) m' M' (by omega) (by omega)).1
      exact ⟨w740576 B (B.w721574 m') (B.w721574 M') T h0,
        w040910 B (B.w721574 m') (B.w721574 M') T h0⟩

private theorem w648399 (B : w696434.{u}) (hB : B.w089194)
    (n : ℕ) :
    w715467 (fun d => d < n) (B.w721574 n).w899051 (B.w721574 n).w196899 := by
  induction n with
  | zero => exact w237361 _ (fun m => Nat.not_lt_zero m) _ _
  | succ n ih =>
      have w472461 : w398405 (fun d => d ≤ n) (B.w022994 n).w196899
          (B.w721574 n).w899051 :=
        hB.w956703 n (fun j => B.w645358 (B.w721574 n).w899051 j)
          (B.w721574 n).w899051 (B.w721574 n).w196899 ih
          (fun j => hB.w771762 n (B.w721574 n).w899051 (B.w721574 n).w196899 ih j)
          (hB.w533633 n (B.w721574 n).w899051 (B.w721574 n).w196899 ih)
      have hmax : w715467 (fun d => d ≤ n) (B.w022994 n).w899051
          (B.w022994 n).w196899 :=
        hB.w710213 n (B.w022994 n).w196899 (B.w721574 n).w899051 w472461
      exact hmax.mono (fun d => d < n + 1) (fun m hm => Nat.lt_succ_iff.mp hm)

theorem w150632 (B : w696434.{u}) (hB : B.w089194) (n : ℕ) :
    w398405 (fun d => d ≤ n) (B.w022994 n).w196899 (B.w721574 n).w899051 :=
  hB.w956703 n (fun j => B.w645358 (B.w721574 n).w899051 j)
    (B.w721574 n).w899051 (B.w721574 n).w196899
    (w648399 B hB n)
    (fun j => hB.w771762 n (B.w721574 n).w899051 (B.w721574 n).w196899
      (w648399 B hB n) j)
    (hB.w533633 n (B.w721574 n).w899051 (B.w721574 n).w196899
      (w648399 B hB n))

theorem w254489 (B : w696434.{u}) (hB : B.w089194) (n : ℕ) :
    w715467 (fun d => d ≤ n) (B.w022994 n).w899051 (B.w022994 n).w196899 :=
  hB.w710213 n (B.w022994 n).w196899 (B.w721574 n).w899051
    (w150632 B hB n)

theorem w732189 (B : w696434.{u}) {n N : ℕ} (hnN : n ≤ N)
    (T : w933046.{u}) (hT : T.dim ≤ n) :
    (B.w022994 N).w899051 T = (B.w022994 n).w899051 T :=
  (w582387 B n T hT (n + 1) (N + 1) (Nat.lt_succ_self n)
    (Nat.succ_le_succ hnN)).1.symm

theorem w199836 (B : w696434.{u}) (T : w933046.{u}) {N : ℕ}
    (hT : T.dim ≤ N) :
    (B.w022994 N).w899051 T = (B.w022994 T.dim).w899051 T :=
  w732189 B hT T le_rfl

theorem w685830 (B : w696434.{u}) {n N : ℕ} (hnN : n ≤ N)
    (T : w933046.{u}) (hT : T.dim ≤ n) :
    (B.w022994 N).w196899 T = (B.w022994 n).w196899 T :=
  (w582387 B n T hT (n + 1) (N + 1) (Nat.lt_succ_self n)
    (Nat.succ_le_succ hnN)).2.symm

theorem w259748 (B : w696434.{u}) (T : w933046.{u}) {N : ℕ}
    (hT : T.dim ≤ N) :
    (B.w022994 N).w196899 T = (B.w022994 T.dim).w196899 T :=
  w685830 B hT T le_rfl

end w696434

end w947660
