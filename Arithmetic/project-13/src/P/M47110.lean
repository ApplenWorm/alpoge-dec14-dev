import P.M43251

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171)

def w445411 (F : Type) [Field F] [NumberField F] : ℝ :=
  100 * (1 + Real.log (Module.finrank ℚ F)) ^ 2
def w029595 {A : v166225} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z)
    (s : A.v129527) (Q : ℕ) : A.M.F :=
  C.E.v892529 ((s : A.F), (Q : A.F))

structure w995773 (A : v166225) (c : ℝ) : Prop where
  fin : ∀ {k R H N z} (C : A.w569116 k R H N z) (s : A.v129527) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
    A.w152852 (w029595 C s Q) ∧ w904492.w327685 (w029595 C s Q) (k * R)
  w464261 : ∀ {k R H N z} (C : A.w569116 k R H N z) (q : Nat.Primes) (m R' : ℕ) (s : A.v129527) (y : A.M.F),
      A.w152852 y → w904492.w327685 y R' →
    H < (q : ℕ) → (∀ v, N v ≠ 0) → IsCoprime s (((q : ℕ) : A.v129527) ^ m) → 2 * house (s : A.F) ≤
        ((q : ℕ) : ℝ) ^ m →
    A.w781854 q ((A.v132842 q).v885041 y) (w029595 C s (q ^ m)) ≤ ∑ v, A.w781854 q ((A.v132842 q).v885041 y) (z v) +
      m * Real.log (q : ℕ) * (w225675 (w029595 C s (q ^ m)).w219048 *
          (∑ v, w225675 (z v).w219048 - w225675 (w029595 C s (q ^ m)).w219048)) +
      (k + 1) * w023137 c k R H + (k * R : ℝ) ^ 2 * w445411 A.F
  red : ∀ {k R H N z} (C : A.w569116 k R H N z), ∃ (f : A.w682678 → ℝ) (g : Nat.Primes → ℝ), A.w098372 f g ∧
    w212787 g (2 * (k * R) * (∑ v, A.D (z v) + w993491 c k R H)) ∧
        ∀ (P : A.w682678) (s : A.v129527) (Q : ℕ) (σ : v608917 P.1),
      2 * H < (P.1 : ℕ) → IsUnit (Q : v608917 P.1) → Q * σ = P.2 s →
          (∀ v, IsUnit (σ - (N v : v608917 P.1))) →
      dist (A.w420401 P (w029595 C s Q))
        (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => A.w420401 P (z v)) (w356867 σ)) ^ 2 ≤
                 4 * (k * R) * f P

def w957949 : Prop := ∀ (A₀ : v746865) (d₀ : v622112 A₀) (F : Type) [Field F] [NumberField F],
    w347031 A₀ →
  ∃ (B : w585747 A₀ F) (dg : w122334 d₀ B), w995773 ⟨F, A₀, d₀, B, dg⟩ 2000

end w439130.w906888.w682013.v992012
