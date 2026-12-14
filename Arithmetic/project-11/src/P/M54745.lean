module

public import P.M84051
public import P.M49599
public import P.M77016
public import P.M02445
import P.M71135
import P.M78089

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
open w903466

def w454046 (q l : ℕ) : w131897 → ℕ := fun ω => ω (w080701.v558972 q l)
def v687841 {K : Type} [Field K] (W : w058570 K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![w501155 W l (w454046 q l₁), w501155 W l fun ω => (w454046 q l₁ ω + w454046 q l₂ ω) % q, w501155 W l (w454046 q l₂)]
def w392362 {K : Type} [Field K] (W : w058570 K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  w501155 W (3 / 2 * l) (w080701.v908891 (w454046 q l₁) (w454046 q l₂))

def w845315 (q l₁ l₂ : ℕ) : Fin 3 → w131897 → ℕ := ![w454046 q l₁, fun ω => (w454046 q l₁ ω + w454046 q l₂ ω) % q, w454046 q l₂]
def w738688 (q l₁ l₂ : ℕ) : Finset v642603 := {w080701.v558972 q l₁, w080701.v558972 q l₂}
section w851305
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem w945494 {K : Type} [Field K] (W : w058570 K) (v : Fin 3) : v687841 W l q l₁ l₂ v = w501155 W l (w845315 q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem w020749 : DependsOn (w080701.v908891 (w454046 q l₁) (w454046 q l₂)) (w738688 q l₁ l₂ : Set v642603) := fun ω ω' h => by
  simp only [w080701.v908891, w454046, h (w080701.v558972 q l₁) (by simp [w738688]), h (w080701.v558972 q l₂) (by simp [w738688])]
theorem w055201 (v : Fin 3) : DependsOn (w845315 q l₁ l₂ v) (w738688 q l₁ l₂ : Set v642603) := fun ω ω' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (w020749 h)
  fin_cases v <;> simp [w845315, h₁, h₂]

theorem w774430 {A : v746865} (P : Nat.Primes) (v : Fin 3) :
    A.w420401 P (v687841 A.tow058570 l q l₁ l₂ v) = v687841 (A.res P) l q l₁ l₂ v := by
  rw [w945494, w945494, w791305 P ⟨_, w055201 v⟩]
theorem w852189 {A : v746865} (P : Nat.Primes) :
    A.w420401 P (w392362 A.tow058570 l q l₁ l₂) = w392362 (A.res P) l q l₁ l₂ :=
  w791305 P ⟨_, w020749⟩

private theorem w982068 (hq : 2 ≤ q) (a : ℕ) : w454046 q a = fun ω => (w080701.v724479 q a ω).val := funext fun ω => by
  have lt : (ω (w080701.v558972 q a) : ℕ) < q - 2 + 2 := (ω (w080701.v558972 q a)).2
  exact (ZMod.val_cast_of_lt (lt.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem w996089 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) : w369767 (w080701.v908891 (w080701.v724479 q l₁) (w080701.v724479 q l₂)) :=
  w284437.w460177 (w080701.w750216 hq ⟨![l₁, l₂], by simp [h]⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩

variable {K : Type} [Field K] (W : w058570 K)
private theorem w292217 {Γ Δ : Type} (Z : w131897 → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    w501155 W l (fun ω => f (Z ω)) = w501155 W l Z :=
  congrArg (l • ·) (w080701.w715882 (fun _ _ e => congrArg f e) fun _ _ e => hf e)
private theorem w720404 [NeZero q] (hq : 2 ≤ q) : v687841 W l q l₁ l₂ =
    ![w501155 W l (w080701.v724479 q l₁), w501155 W l (w080701.v724479 q l₁ + w080701.v724479 q l₂), w501155 W l (w080701.v724479 q l₂)] := by
  simp only [v687841, w982068 hq, ← ZMod.val_add, w292217 W _ (ZMod.val_injective q)]
  rfl
private theorem w320329 [NeZero q] (hq : 2 ≤ q) :
    w392362 W l q l₁ l₂ = w501155 W (3 / 2 * l) (w080701.v908891 (w080701.v724479 q l₁) (w080701.v724479 q l₂)) := by
  rw [w392362, w982068 hq, w982068 hq]
  exact w292217 W (w080701.v908891 (w080701.v724479 q l₁) (w080701.v724479 q l₂)) ((ZMod.val_injective q).prodMap (ZMod.val_injective q))
end w851305

theorem w759707 {K : Type} [Field K] (W : w058570 K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    w903466.w225675 (w392362 W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, w903466.w225675 (v687841 W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      w903466.w530770 (v687841 W l q l₁ l₂ v) (w392362 W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  have w405995 := w996089 hq h
  have nested : ∀ {Z : w131897 → ZMod q}, w369767 Z → w080701.w704569 Z (w080701.v908891 (w080701.v724479 q l₁) (w080701.v724479 q l₂)) →
      w903466.w225675 (w501155 W l Z) ^ 2 = l ^ 2 * Real.log q ∧
        w903466.w530770 (w501155 W l Z) (w392362 W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := fun w512847 fn => by
    rw [w320329 W hq, w903466.w044525, w945764 W _ _ w405995.1 fn, w512847.H, ZMod.card]
    exact ⟨w284437.w008563 W l w512847, by push_cast; ring⟩
  refine ⟨?_, fun v => ?_⟩
  · rw [w320329 W hq, w982186 W _ w405995.1, w405995.H, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Real.log_mul (NeZero.ne _) (NeZero.ne _)]
    push_cast
    ring
  · rw [w720404 W hq]
    fin_cases v
    · exact nested (w080701.w250976.1 w405995).1 fun _ _ e => congrArg Prod.fst e
    · exact nested (w284437.w082672 w405995) fun _ _ e => congrArg (fun a => a.1 + a.2) e
    · exact nested (w080701.w250976.1 w405995).2.1 fun _ _ e => congrArg Prod.snd e
theorem w038937 {K : Type} [Field K] (W : w058570 K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) (v : Fin 3) :
    dist (v708981 ρ (v687841 W l q l₁ l₂ v)) (v687841 W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  have loc : Loc (w845315 q l₁ l₂ v) := ⟨_, w055201 v⟩
  rw [← ((w759707 W l hq h).2 v).1, w945494, w982186 _ _ loc, dist_comm]
  exact w585782 _ l loc hρ
theorem w922135 {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] (W : w058570 K) (l : ℝ≥0)
    {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (s : OnePoint K) :
    w903466.w225675 (v568159 2 (w447294 K) (v687841 W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  rw [w720404 W (by omega), w284437.w841019 2 W.mass]
  exact w284437.w849853 W l (by omega) ho (w996089 (by omega) h)
theorem w924189 {A : v746865} {d : v622112 A} {C} (hA : d.w339979 C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ} (hq : 3 ≤ q)
    (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    w903466.w225675 (v754111 A.mass (w447294 ℚ) (fun v => v708981 ρ (v687841 A.tow058570 l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  have red := w782167 hA (y := fun v => v708981 ρ (v687841 A.tow058570 l q l₁ l₂ v))
    (fun v => w945494 A.tow058570 v ▸ w496570 hA ⟨_, w055201 v⟩) (fun v => w154408 ρ _) P
  simp only [w608123, w774430] at red
  have w305471 := (w603710 (A.res P).mass P w692289 (fun v => v708981 ρ (v687841 (A.res P) l q l₁ l₂ v))
    (v687841 (A.res P) l q l₁ l₂) (0 : w637941 P)).1.trans
    (Finset.sum_le_card_nsmul _ _ _ fun v _ => w038937 (A.res P) (by omega) h hρ v)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at w305471
  have w592453 := Real.le_sqrt_of_sq_le (w922135 (K := AlgebraicClosure (ZMod 2)) (A.res P) l hq ho h (0 : w637941 P))
  exact red.trans ((dist_triangle _ _ 0).trans ((add_le_add w305471 w592453).trans_eq (add_comm _ _)))

end w357961.w075803
