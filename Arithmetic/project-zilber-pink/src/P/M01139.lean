module

public import P.M89237
public import P.M49599
public import P.M77016
public import P.M98952
import P.M11025
import P.M78089

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w534253.w357961.w075803
open _root_.w357961 _root_.w357961.w075803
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
theorem w945494 {K : Type} [Field K] (W : w058570 K) (v : Fin 3) :
    v687841 W l q l₁ l₂ v = w501155 W l (w845315 q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem w020749 : DependsOn (w080701.v908891 (w454046 q l₁) (w454046 q l₂)) (w738688 q l₁ l₂ : Set v642603) :=
  fun _ _ h => by
    simp [w738688] at h
    simp [w080701.v908891, w454046, h]
theorem w055201 (v : Fin 3) : DependsOn (w845315 q l₁ l₂ v) (w738688 q l₁ l₂ : Set v642603) :=
  fun _ _ h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (w020749 h)
    fin_cases v <;> simp [w845315, h₁, h₂]
theorem w774430 {A : v746865} (P : Nat.Primes) (v : Fin 3) :
    A.w420401 P (v687841 A.tow058570 l q l₁ l₂ v) = v687841 (A.res P) l q l₁ l₂ v := by
  simp only [w945494]
  exact w791305 P ⟨_, w055201 v⟩
theorem w852189 {A : v746865} (P : Nat.Primes) :
    A.w420401 P (w392362 A.tow058570 l q l₁ l₂) = w392362 (A.res P) l q l₁ l₂ :=
  w791305 P ⟨_, w020749⟩
private theorem w982068 (hq : 2 ≤ q) (a : ℕ) : w454046 q a = fun ω => (w080701.v724479 q a ω).val := by
  funext ω
  simp only [w454046, w080701.v724479, ZMod.val_natCast]
  exact (Nat.mod_eq_of_lt ((ω _).2.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem w996089 [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    w369767 (w080701.v908891 (w080701.v724479 q l₁) (w080701.v724479 q l₂)) :=
  w284437.w460177 (w080701.w750216 hq ⟨![l₁, l₂], fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩
private theorem w000708 [NeZero q] {U V : w131897 → ZMod q} (h : w369767 (w080701.v908891 U V))
    (v : Fin 3) :
    w369767 (![U, U + V, V] v) ∧ w080701.w704569 (![U, U + V, V] v) (w080701.v908891 U V) := by
  refine ⟨?_, fun a b e => ?_⟩
  · obtain ⟨hU, hV, -⟩ := w080701.w250976.1 h
    fin_cases v
    exacts [hU, w284437.w082672 h, hV]
  · fin_cases v <;> simp_all
variable {K : Type} [Field K] (W : w058570 K)
private theorem w292217 {Γ Δ : Type} (Z : w131897 → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    w501155 W l (fun ω => f (Z ω)) = w501155 W l Z :=
  congrArg (fun s => l • W.F (w142571.F s)) (Setoid.ext fun _ _ => ⟨fun e => hf e, congrArg f⟩)
private theorem w658394 {U V : w131897 → ZMod q} (v : Fin 3) :
    ![w501155 W l U, w501155 W l (U + V), w501155 W l V] v = w501155 W l (![U, U + V, V] v) := by
  fin_cases v <;> rfl
private theorem w720404 [NeZero q] (hq : 2 ≤ q) : v687841 W l q l₁ l₂ =
    ![w501155 W l (w080701.v724479 q l₁), w501155 W l (w080701.v724479 q l₁ + w080701.v724479 q l₂),
      w501155 W l (w080701.v724479 q l₂)] := by
  funext v
  fin_cases v <;>
  · refine (congrArg (w501155 W l) ?_).trans (w292217 W _ (ZMod.val_injective q))
    funext ω
    simp [w982068 hq, ZMod.val_add]
private theorem w320329 [NeZero q] (hq : 2 ≤ q) :
    w392362 W l q l₁ l₂ =
      w501155 W (3 / 2 * l) (w080701.v908891 (w080701.v724479 q l₁) (w080701.v724479 q l₂)) := by
  refine Eq.trans ?_ (w292217 W _ ((ZMod.val_injective q).prodMap (ZMod.val_injective q)))
  rw [w392362, w982068 hq, w982068 hq]
  rfl
end w851305

theorem w759707 {K : Type} [Field K] (W : w058570 K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) :
    w903466.w225675 (w392362 W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, w903466.w225675 (v687841 W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      w903466.w530770 (v687841 W l q l₁ l₂ v) (w392362 W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  have h2 := w996089 hq h
  rw [w320329 W hq, w720404 W hq]
  refine ⟨?_, fun v => ?_⟩
  · rw [w982186 W _ h2.1, h2.H, Fintype.card_prod, ZMod.card, ← sq, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  obtain ⟨u, f⟩ := w000708 h2 v
  rw [w658394, w982186 W _ u.1, w903466.w044525, w945764 W _ _ h2.1 f, u.H, ZMod.card]
  exact ⟨rfl, by push_cast; ring⟩
theorem w038937 {K : Type} [Field K] (W : w058570 K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (v708981 ρ (v687841 W l q l₁ l₂ v)) (v687841 W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  haveI : NeZero q := ⟨by omega⟩
  have u := (w000708 (w996089 hq h) v).1
  rw [w720404 W hq, w658394, dist_comm]
  simpa [u.H] using w585782 W l u.1 hρ
theorem w922135 {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2]
    (W : w058570 K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (s : OnePoint K) :
    w903466.w225675 (v568159 2 (w447294 K) (v687841 W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  rw [w720404 W (by omega), w284437.w841019 2 W.mass]
  exact w284437.w849853 W l (by omega) ho (w996089 (by omega) h)
theorem w924189 {A : v746865} {d : v622112 A} {C} (hA : d.w339979 C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ}
    (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    w903466.w225675 (v754111 A.mass (w447294 ℚ) (fun v => v708981 ρ (v687841 A.tow058570 l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  refine (w782167 hA (fun v => by simp only [w945494]; exact w496570 hA ⟨_, w055201 v⟩)
    (fun v => w154408 ρ _) ⟨2, Nat.prime_two⟩).trans
    ((dist_triangle _ (v568159 2 (w447294 _) (v687841 (A.res ⟨2, Nat.prime_two⟩) l q l₁ l₂) (.some 0)) 0).trans ?_)
  rw [add_comm]
  refine add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt (w922135 _ l hq ho h _)))
    ((w603710 (A.res ⟨2, Nat.prime_two⟩).mass 2 w692289 _ _ _).1.trans
      ((Finset.sum_le_sum fun v _ => (congrArg (dist · _) ((w608123 _ _).trans
        (congrArg (v708981 ρ) (w774430 _ v)))).trans_le (w038937 _ (by omega) h hρ v)).trans_eq ?_))
  simp
  ring
end w357961.w534253.w357961.w075803
