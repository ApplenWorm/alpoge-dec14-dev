import P.M79517

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.v795747.w337283

variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure w192698 {s : ℕ} (Y₀ Y : v827334 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) : Prop where
  trdeg : w502629 k K n
  homogeneous : ∀ l, (g l).IsHomogeneous d
  smooth : ∀ b, Algebra.Smooth k (Y.w667821 b)
  w188066 : ∀ b, Y₀.w667821 (b₀ b) ≤ Y.w667821 b
  w391324 : ∀ b (q : PrimeSpectrum (Y.w667821 b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), w182612 Y₀ Y g d (b₀ b) b q z a l

abbrev w553713 {s : ℕ} (Y₀ Y : v827334 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) :
    Submodule (Y.w667821 b) (w849910 k K) :=
  w714957 Y b (w685838 Y₀ Y g d (b₀ b) b)

abbrev w334086 {s : ℕ} (Y₀ Y : v827334 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) :
    Submodule (Y.w667821 b) (Module.Dual K (w849910 k K)) :=
  w865887 Y b (w553713 Y₀ Y g d b₀ b)

structure w001041 {s : ℕ} (Y₀ Y : v827334 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) where
  R : ℕ
  P : ℕ
  S : ℕ
  e : ℕ
  kf : ℕ
  eB : ℕ
  ν : Fin R → w849910 k K
  ω : Fin P → Module.Dual K (w849910 k K)
  β : Fin S → K
  σ : Fin R → Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k
  θ : Fin R → Fin P → MvPolynomial (Fin (Y.M + 1)) k
  u : Fin P → MvPolynomial (Fin (Y.M + 1)) k
  B : Fin S → MvPolynomial (Fin (Y.M + 1)) k
  w473216 : 1 ≤ e
  w076502 : 1 ≤ eB
  w051546 : ∀ i l, (σ i l).IsHomogeneous e
  w871159 : ∀ i a, (θ i a).IsHomogeneous (e + kf)
  w033337 : ∀ a, (u a).IsHomogeneous (kf + 1)
  w871772 : ∀ l, (B l).IsHomogeneous eB
  w157659 : ∀ i l, aeval Y.x (σ i l) = w063778 (ν i) (Y.x l)
  w132438 : ∀ i a, aeval Y.x (θ i a) = ω a (ν i)
  w197113 : ∀ a, aeval Y.x (u a) = ω a (0, 1)
  w757942 : ∀ l, aeval Y.x (B l) = β l
  w711280 : ∀ b, w553713 Y₀ Y g d b₀ b =
    Submodule.span (Y.w667821 b) (Set.range fun i => (Y.x b ^ (e - 1))⁻¹ • ν i)
  w513246 : ∀ b, w334086 Y₀ Y g d b₀ b =
    Submodule.span (Y.w667821 b) (Set.range fun a => (Y.x b ^ (kf + 1))⁻¹ • ω a)
  w627126 : ∀ b, w685838 Y₀ Y g d (b₀ b) b =
    Submodule.span (Y.w667821 b) (Set.range fun l => (Y.x b ^ eB)⁻¹ • β l)
  w990904 : ∀ i l, ∃ A : Fin S → MvPolynomial (Fin (Y.M + 1)) k,
    (∀ l', (A l').IsHomogeneous (e - 1)) ∧
      aeval Y.x (∑ j, σ i j * pderiv j (B l)) = aeval Y.x (∑ l', A l' * B l')

end w439130.w772194.v795747.w337283
