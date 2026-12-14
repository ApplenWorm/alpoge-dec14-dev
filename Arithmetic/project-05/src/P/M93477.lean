module

public import P.M68131
public import P.M59450
public import P.M62512
public import P.M63347
public import P.M22662
public import P.M38226
public import P.M61676
public import P.M75410
public import P.M40987
public import P.M68977
public import P.M32970
public import P.M71132

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

def v232698.w454235 {R : w913560} (S : v232698 R) (hn : 0 < R.n) {a b c : ℕ → ℕ}
    (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) (hc : R.v860484 (w220534 c)) :
    w370565 R a b c :=
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  { tow678855 := S.v319415
    w260479 := S.w260479 hn
    good := S.v392561 hn
    w343230 := S.w833695
    S := S.w744042
    w210876 := S.w813241
    w118274 := S.w118274
    w992900 := S.w992900 a c
    w140549 := S.w140549
    w375343 := S.w375343
    w786942 := S.w786942 hac hc
    w166576 := S.w166576
    w803620 := S.v463399 h hc
    κ₁ := S.κ₁
    w413790 := S.w413790 hn }

end w357961.w075803
