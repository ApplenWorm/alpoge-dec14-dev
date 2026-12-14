import P.M70668
section

noncomputable section
namespace w403962.w560503
open _root_.NumberField MvPolynomial w403862

section Field
variable {F : Type} [Field F] [NumberField F]

def w431110 {d q : ℕ} (num : InfinitePlace F → Fin d) (w254510 : InfinitePlace F → Fin q) (ρ :
    Fin d) : Fin q :=
  w254510 (Function.invFun num ρ)

open Classical in
def w524666 {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ :
    Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem w321726 {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective
    num)
    (w254510 : InfinitePlace F → Fin q) (w : InfinitePlace F) : w431110 num w254510 (num w) = w254510 w := by
  unfold w431110
  rw [Function.leftInverse_invFun hnum w]

theorem w625474 {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : w524666 num c (num
        w) i = c w i := by
  unfold w524666
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem w271417 {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F →
    Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : w524666 num c ρ i = 0 := by
  unfold w524666
  rw [if_neg hρ]

theorem w698675 {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N →
    ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (w009678 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ w524666 num c ρ i ∧ w524666 num c ρ i ≤ 1 := by
  unfold w524666
  split_ifs
  · exact ⟨w009678 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def w447282 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (w546357 : Fin d → Fin
    q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (w916375 : w111218 N q (w818331 N t) → 𝓞 F)
    (y' : w111218 N q (w818331 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : w111218 N q (w818331 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : w549288 N q d (w818331 N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (w546357 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => w916375 g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ w851471 N q d t * θ, (∑ ρ, ε ρ) ^ w851471 N q d t * θ * ∏ g, w916375 g ^ w598375 N q t g,
      a, cc, gg, s₀, t₀] k

omit [NumberField F] in
theorem w490322 {N q d r₁ : ℕ} (z : w549288 N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (w316436 (𝓞 F) j) = w267720 (fun b i => z (w549288.y b i)) j := by
  unfold w316436 w267720
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

end Field
end w403962.w560503
