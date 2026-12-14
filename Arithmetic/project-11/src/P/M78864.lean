import P.M56484
section

noncomputable section
namespace w403962.w560503
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def w258180 (m N : ℕ) (w201609 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    w300491 p (Fin N) (v129527 K fun _ : Fin N => m + 1) :=
  fun i => ∑ j, WittVector.map (C : K →+* v129527 K fun _ : Fin N => m + 1) (w201609 i j) * w317477 p (fun _ :
      Fin N => m + 1) K j

def w486480 (m N : ℕ) (e : Fin N → ℕ) : w300491 p (Fin N) (v129527 K fun _ : Fin (N + 1) => m + 1) :=
  fun i => w317477 p (fun _ : Fin (N + 1) => m + 1) K 0 ^ e i * w317477 p (fun _ : Fin (N + 1) => m +
      1) K i.succ

def w610794 (m N : ℕ) (s : ℝ) : Submodule K (v129527 K fun _ : Fin (N + 1) => m + 1) :=
  restrictSupport K {a | s ≤ (a ⟨(0, 0), Nat.succ_pos m⟩ : ℝ) / (p : ℝ) ^ m}
end

def w951290 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q r₁ b c' l m T : ℕ)
    (w201609 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)),
    1 ≤ N → r₁ < p → 8 * (q + 1) * N ≤ 2 ^ b → 8 * (q + 1) * N * 2 ^ N * 2 ^ ((b + 1) *
        N) ≤ 2 ^ c' →
    m = 4 ^ ((l + 3 + b + 1) / 2) - 1 → (m + 1) * (m + 2) ≤ T →
    ∃ (P₀ : v129527 K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ w548977 p (fun _ : Fin N => m +
        1) K 1 γ ∧
      γ ≤ N * (l + 3 + (b + 1 + 2 * c')) * T ∧
      (∀ f i, ev K (fun _ : Fin N => m + 1) (w258180 p K m N (w201609 f)) P₀ ∈
        w360719 p (fun _ : Fin N => m + 1) K (w502878 {i}) ((l + 3) * T)) ∧
      ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ i, e i ≤ r₁) →
        ev K (fun _ : Fin N => m + 1) (w486480 p K m N e) (ev K (fun _ : Fin N => m + 1) (w258180
            p K m N (w201609 f)) P₀) ∈
          w610794 p K m N ((((l + 1) * (∑ i, e i : ℕ) : ℝ) - l - 3 - (b + 1 + 2 * c')) * T)

def w909731 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N r₁ m c : ℕ) (w201609 : Matrix (Fin N)
      (Fin N) (WittVector p K))
    (e : Fin N → ℕ) (P : v129527 K fun _ : Fin N => m + 1) (σ : ℝ), w201609.det.coeff 0 ≠ 0 → (∀ i, e i ≤ r₁) →
    ev K (fun _ : Fin N => m + 1) (w486480 p K m N e) (ev K (fun _ : Fin N => m + 1) (w258180 p K
        m N w201609) P) ∈
      w610794 p K m N σ →
    ∀ I : v174850 fun _ : Fin N => m + 1, v957260 p 1 I ≤ c →
      ev K (fun _ : Fin N => m + 1) (w486480 p K m N e)
          (ev K (fun _ : Fin N => m + 1) (w258180 p K m N w201609) (D p K I P)) ∈
        w610794 p K m N (σ - (m + 1) * (r₁ + 1) * c)

def w484407 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N m : ℕ) (w201609 : Matrix (Fin N) (Fin N)
      (WittVector p K))
    (P : v129527 K fun _ : Fin N => m + 1) (δ c : ℝ), w201609.det.coeff 0 ≠ 0 →
    (∀ j, ev K (fun _ : Fin N => m + 1) (w258180 p K m N w201609) P ∈ w360719 p (fun _ : Fin N => m + 1) K
        (w502878 {j}) δ) →
    ∀ I : v174850 fun _ : Fin N => m + 1, v957260 p 1 I ≤ c → ∀ j,
      ev K (fun _ : Fin N => m + 1) (w258180 p K m N w201609) (D p K I P) ∈
        w360719 p (fun _ : Fin N => m + 1) K (w502878 {j}) (δ - c)

end w403962.w560503
