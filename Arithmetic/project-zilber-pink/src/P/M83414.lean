module
public import P.M77087
public import P.M03986
public import P.M51577
public import P.M49943
public import P.M93241
public import P.M29175
public import P.M22128

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

namespace w588881

theorem w610550 {Γ Δ : Type} {Z : w131897 → Γ} {Y : w131897 → Δ} (h : Loc Z) (hY : w704569 Y Z) : Loc Y := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => hY x y (hI hxy)⟩

theorem w108609 (q₁ w073512 : ℕ) [NeZero q₁] [NeZero w073512] :
    ∃ (X : w131897 → ZMod q₁) (Y : w131897 → ZMod w073512), w369767 (v908891 X Y) ∧ Loc (v908891 X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := w945056 (ZMod q₁ × ZMod w073512) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem w418397 {q₁ w073512 : ℕ} [NeZero q₁] [NeZero w073512] {X : w131897 → ZMod q₁} {Y : w131897 → ZMod w073512}
    (h : w369767 (v908891 X Y)) (k : ℤ) : w369767 (v156606 X fun ω => k * w136914 Y ω) := by
  obtain ⟨hX, -, hXY⟩ := w250976.mp h
  refine w357961.w080701.v887503.w515275 hX (hXY.mono (w063112.w656511 X) ?_)
  intro ω ω' he
  simp only [w136914, he]

theorem w677651 {q₁ w073512 : ℕ} {X : w131897 → ZMod q₁} {Y : w131897 → ZMod w073512} (h : Loc (v908891 X Y)) (k : ℤ) :
    Loc (w136914 (v156606 X fun ω => k * w136914 Y ω)) := by
  refine w610550 h ?_
  intro ω ω' he
  simp only [v908891, Prod.mk.injEq] at he
  simp only [w136914, v156606, he.1, he.2]

theorem w866054 {Γ : Type} [Fintype Γ] {Z : w131897 → Γ} (h : w369767 Z) : w369767 fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact w063112.w523873 h e

def w706863 {R : Type} [CommRing R] (u : Rˣ) (c : R) : R ≃ R :=
  (Units.mulLeft u).trans (Equiv.subLeft c)

theorem w953757 {R : Type} [CommRing R] (u : Rˣ) (c b : R) :
    w706863 u c b = c - (u : R) * b := rfl

def v715385 (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) : (ZMod ((P : ℕ) ^ 1))ˣ :=
  ZMod.unitOfCoprime 4 (by
    have h2 : Nat.Coprime 2 (P : ℕ) := (Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)
    have h4 : Nat.Coprime (2 ^ 2) ((P : ℕ) ^ 1) := Nat.Coprime.pow 2 1 h2
    simpa using h4)

theorem w380842 (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) : ((v715385 P hP : (ZMod ((P : ℕ) ^ 1))ˣ) : ZMod ((P : ℕ) ^ 1)) = 4 := by
  unfold v715385
  rw [ZMod.coe_unitOfCoprime]
  norm_num

theorem w360908 (A : w131897 → Prop) : 0 ≤ v780494 A := by
  unfold v780494
  exact measureReal_nonneg

theorem w806608 {q₁ w073512 : ℕ} [NeZero q₁] [NeZero w073512] {X : w131897 → ZMod q₁} {Y : w131897 → ZMod w073512}
    (hXY : w369767 (v908891 X Y)) {m : ℕ} [NeZero m] {E₆ E' : w131897 → ZMod m} (hE : w369767 (v908891 E₆ E')) {τ : ℝ}
    (hτ : v780494 (fun ω => E₆ ω ≠ w398963 m (w136914 (v156606 X fun ω => 6 * w136914 Y ω)) ω) + v780494 (fun ω => E' ω ≠ w398963 m (w136914 Y) ω) +
      12 * (w073512 : ℝ) / q₁ ≤ τ) (v : ℕ) (w573381 : v ≤ 6) :
    w098394 τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ => w136914 (v156606 X fun ω => (v : ℤ) * w136914 Y ω)) := by
  obtain ⟨w911673, -, w458281⟩ := w250976.mp hE
  have hu := (Indep.w381272 w911673 w458281.symm.symm (fun b => Equiv.subRight (((6 - v : ℕ) : ZMod m) * b))).1
  refine ⟨w866054 hu, fun _ => ?_⟩
  exact (w956275 hXY v w573381).trans hτ

theorem w488488 {q₁ w073512 : ℕ} [NeZero q₁] [NeZero w073512] {X : w131897 → ZMod q₁} {Y : w131897 → ZMod w073512}
    (hXY : w369767 (v908891 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {E₆ E' : w131897 → ZMod ((P : ℕ) ^ 1)}
    (hE : w369767 (v908891 E₆ E')) (hind : Indep E' (v908891 (w136914 (v156606 X fun ω => 6 * w136914 Y ω)) E₆)) {τ : ℝ}
    (hτ : v780494 (fun ω => E₆ ω ≠ w398963 ((P : ℕ) ^ 1) (w136914 (v156606 X fun ω => 6 * w136914 Y ω)) ω) +
      v780494 (fun ω => E' ω ≠ w398963 ((P : ℕ) ^ 1) (w136914 Y) ω) + 12 * (w073512 : ℝ) / q₁ ≤ τ) :
    w098394 τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) => w136914 (v156606 X fun ω => 6 * w136914 Y ω))
          (fun (_ : Unit) => w136914 (v156606 X fun ω => ((2 : ℕ) : ℤ) * w136914 Y ω))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (v908891 (fun o (_ : Unit) => w136914 (v156606 X fun ω => 6 * w136914 Y ω) o) (fun o (_ : Unit) => E₆ o)) := by
  set u := v715385 P hP with hu
  have w265392 : (u : ZMod ((P : ℕ) ^ 1)) = 4 := w380842 P hP
  let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
    { toFun := fun x α => Sum.elim (fun _ => x.1) (fun _ => x.1 - 4 * x.2) α
      invFun := fun f => (f (Sum.inl ()), (u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) * (f (Sum.inl ()) - f (Sum.inr ())))
      left_inv := fun x => by
        obtain ⟨a, b⟩ := x
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and]
        rw [← w265392, sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun f => by
        funext α
        rcases α with ⟨⟩ | ⟨⟩
        · rfl
        · simp only [Sum.elim_inr]
          rw [← w265392, ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel] }
  have w035851 : (fun o α => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω) α o) =
      fun ω => e (v908891 E₆ E' ω) := by
    funext o α
    rcases α with ⟨⟩ | ⟨⟩ <;> rfl
  refine ⟨⟨?_, fun α => ?_⟩, ?_⟩
  · rw [w035851]
    exact w063112.w523873 hE e
  · rcases α with ⟨⟩ | ⟨⟩
    · have h1 := w360908 (fun ω => E' ω ≠ w398963 ((P : ℕ) ^ 1) (w136914 Y) ω)
      have h2 : (0 : ℝ) ≤ 12 * (w073512 : ℝ) / q₁ := by positivity
      simp only [Sum.elim_inl]
      linarith
    · have h := (w956275 (m := (P : ℕ) ^ 1) (E₆ := E₆) (E' := E') hXY 2 (by norm_num)).trans hτ
      simp only [Sum.elim_inr]
      convert h using 4
  ·
    obtain ⟨-, h', -⟩ := w250976.mp hE
    have w800729 := (Indep.w381272 h' hind fun w => w706863 u w.2).2
    refine w800729.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [w953757, w265392] at h
      exact h
    · intro ω ω' h
      simp only [v908891, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem w979383 {σ : Type} [Fintype σ] [DecidableEq σ] {ω : v052466} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : w263960 ω S n a) {V : σ → w131897 → ℤ} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w098394 (v918804 S) E V) : w733139 ω S n a V :=
  ⟨hV, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

theorem w394413 {ω : v052466} {S r : ℝ} (hS : 1 ≤ S) (hrS : r ≤ S)
    (w463900 : ∀ P ∈ ω.S, Real.log P ≤ S) {γ : Nat.Primes → ℝ → ℝ≥0}
    (hγ : ∀ P ∈ ω.S, Measurable (γ P) ∧ ∀ μ, (γ P μ : ℝ) ≤ r) :
    w263960 ω S 1 fun P (_ : Unit) => w710744 (γ P) := by
  refine ⟨fun P hP => ⟨fun _ => ?_, fun _ m μ => ?_⟩, by simpa using hS, fun P hP => by simpa using w463900 P hP⟩
  · have hr : 0 ≤ r := le_trans (γ P 0).2 ((hγ P hP).2 0)
    exact w228168 (hγ P hP).1 ⟨r.toNNReal, fun μ => by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr]; exact (hγ P hP).2 μ⟩
  · by_cases hm : m = 0
    · simp only [w710744, hm, if_true]
      exact ((hγ P hP).2 μ).trans hrS
    · simp only [w710744, hm, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith [(hγ P hP).2 0, (γ P 0).2]

end w588881

end w883580
