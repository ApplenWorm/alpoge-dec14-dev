import P.M53959
import P.M88889

noncomputable section
namespace w439130.w559789.w451509
open w439130.w469703 w439130.w057554

def w301767 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, v774258 s → Finset.univ.gcd s = 1 →
  ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * v925712 s ^ (2 * v258725 ((e 3 + 3) ^ 3))
def w035562 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i) → v774258 (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * v258725 ((e 3 + 3) ^ 3) + 1)

def w737251 : Prop := ∀ (R : Type) [Field R] [CharZero R] (u : Fin 4 → ℚ), v774258 u →
  ¬ w208215.w619517 fun i => (u i : R)
def v748001 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), w030724 K F → v078632 D → (∀ i, u i ≠ 0) → u 0 = 1 →
  w985607 K u (fun _ e => 8 ∣ e) → w877358 K v → (∃ t, w875373 (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), w030724 K L ∧ w236986 K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ v566686 K L, ∀ g, j g ∈ O ↔ v g ≤ 1
def w726305 : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → v296206 Ψ a b d L x y → Squarefree p → p.natDegree = 3 → v645675 p t z →
  ¬ v804745 (v957874 c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def w621101 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  v665085 n Ψ c f → v296206 Ψ a b d L x y → w133511 Ψ c f x y

def w015711 : Prop := w553869 → v827334 → w209990 → w807461 → w786986 → w567971 → w822221 → w303228 → v748001 →
  w040873 → w208215.w759762 → w376741.w208598 → w376741.w216856 → w208215.w325710 → w737251 → w726305
def w036594 : Prop := w216952 → w040873 → w726305 → w621101
def w489413 : Prop := ∀ e K G ρ, w015560 e K → w793295 ρ → w830581 G → w065918 → v782116 → v374654 →
  w621101 → w806347 → v472481 → w777685 → v687229 → w301767 e K G ρ ∧ w035562 e K G ρ

end w439130.w559789.w451509
