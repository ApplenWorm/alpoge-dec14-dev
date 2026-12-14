import P.M79455
import P.M57357

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

section w900565
variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]

def v490912 (ζ : L) (T : End L V) (W : Submodule L V) (j : ℕ) : ℕ := finrank L ↥(W ⊓ T.eigenspace (ζ ^ j))

def v662275 (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : ℝ := ∑ j ∈ range e, v490912 ζ T W j * ((j : ℝ) / e)

def w754151 (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : ℝ := ∑ j ∈ Ico 1 e, (v490912 ζ T W j : ℝ)

structure w710721 (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  fin : Module.Finite L W
  map : ∀ v ∈ W, T v ∈ W
  pow : ∀ v ∈ W, (T ^ e) v = v

variable (L) in
def w140197 {α : Type} (E : Finset α) (w278090 : α → α) : Submodule L (α → L) :=
  .span L {h | ∃ β ∈ E, h = Pi.single β 1 + Pi.single (w278090 β) 1}

end w900565

section w569116
variable {L K : Type} [Field L] [Field K] [Algebra L K]

def v089970 (φ : K ≃ₐ[L] K) (P : w877358 L K) : w877358 L K := P.v412612 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩

def w443008 (φ : K ≃ₐ[L] K) (P : w877358 L K) : ℕ := Function.minimalPeriod (v089970 φ) P

def w645499 (φ : K ≃ₐ[L] K) (P : w877358 L K) : L := P.val (φ P.v901826 / P.v901826)

def pull (X : Frame L K) (φ : K ≃ₐ[L] K) : End L K := LinearMap.mulRight L (X.D (φ X.x) ^ 2) ∘ₗ φ.toLinearMap

structure v296206 (X : Frame L K) (E : v211053 L K) (φ : K ≃ₐ[L] K) (e : ℕ) (ζ : L) (d s : ℕ) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  pow : φ ^ e = 1
  red : ∀ P, E P = 0 ∨ E P = 1
  inv : ∀ P, E (v089970 φ P) = E P
  card : E.v957260 = s
  deg : d + 2 = 2 * w236986 L K + s
  w050415 : 0 < d

end w569116

def w219311 (p : ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (_ : Frame L K) (_ : v211053 L K)
    (_ : K ≃ₐ[L] K) (_ : ℕ) (_ : L) (_ _ : ℕ), Prop) : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [w030724 L K] (X : Frame L K) (E : v211053 L K) (φ : K ≃ₐ[L] K)
    (e : ℕ) (ζ : L) (d s : ℕ), v296206 X E φ e ζ d s → p L K X E φ e ζ d s

section w753444
variable {L : Type} [Field L]

structure v298013 (S : w753444 L) where
  I : S.v463352 S
  Φ : (∀ i, S.K i) ≃ₐ[L] (∀ i, S.K i)
  π : Equiv.Perm S.w931005
  map : ∀ f i, Φ f (I.π i) = I.φ i (f i)
  w059037 : ∀ β, π β = I.w059037 β
  w224517 : ∀ β, π (S.w224517 β) = S.w224517 (π β)

namespace v298013
variable {S : w753444 L} (G : v298013 S)

def σ : Equiv.Perm S.ι := G.I.π

def T : End L (∀ i, S.K i) :=
  LinearMap.mulRight L ((fun i => (S.X i).D (G.Φ (fun j => (S.X j).x) i)) ^ 2) ∘ₗ G.Φ.toLinearMap

def w588642 (k : ℕ) (i : S.ι) (φ : S.K i ≃ₐ[L] S.K i) : Prop :=
  (G.σ ^ k) i = i ∧ (∀ f, (G.Φ ^ k) f i = φ (f i)) ∧ ∀ P, (G.π ^ k) ⟨i, P⟩ = ⟨i, v089970 φ P⟩

def v050344 (i : S.ι) : Prop := G.w588642 1 i 1

def w043798 : Finset S.w931005 := S.w076362.filter fun β => G.π β ≠ β ∧ G.π β ≠ S.w278090 β

def A (e : ℕ) (ζ : L) : ℝ := v662275 e ζ G.T (S.w380327 2 0)

end v298013

def v804236 (S : w753444 L) (i : S.ι) : Submodule L (∀ i, S.K i) :=
  ((S.X i).R 2 (S.w426872 i)).map (LinearMap.single L S.K i)

def w282760 (S : w753444 L) (e : ℕ) (lam : S.w931005 → ℕ) (β : S.w931005) : ℝ := ((lam β + lam (S.w278090 β) : ℕ) : ℝ) / e

structure v999155 (S : w753444 L) (G : v298013 S) (e : ℕ) (ζ : L) (lam : S.w931005 → ℕ) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  w093986 : S.w252693
  conn : S.w591428
  pow : G.Φ ^ e = 1
  len : ∀ β ∈ S.v259673, 0 < lam β ∧ lam (G.π β) = lam β
  edge : ∀ β ∈ S.v259673, ∀ k φ φ', (G.π ^ k) β = β → G.w588642 k β.1 φ → G.w588642 k (S.w224517 β).1 φ' →
    w645499 φ β.2 * w645499 φ' (S.w224517 β).2 = ζ ^ (k * lam β)

def w982565 (S : w753444 L) (l : S.w931005 → ℝ) (p : ℝ) : Prop :=
  (∃ τ : S.w931005 → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ (∀ i, ∑ β ∈ S.w076362 with β.1 = i, τ β ≤ S.d i) ∧
    p ≤ ∑ β ∈ S.w076362, (2 * τ β - τ β ^ 2) * l β / 2) ∨
  ∃ β ∈ S.w076362, w236986 L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ p ≤ 4 * l β

end w753444

def w780933 (p : ∀ (L : Type) [Field L] (S : w753444 L) (_ : v298013 S) (_ : ℕ) (_ : L) (_ : S.w931005 → ℕ), Prop) : Prop :=
  ∀ (L : Type) [Field L] (S : w753444 L) (G : v298013 S) (e : ℕ) (ζ : L) (lam : S.w931005 → ℕ), v999155 S G e ζ lam → p L S G e ζ lam

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

def v939934 (C : v861911 L F t) (γ : Ω ≃ₐ[C.N.1] Ω) : w205338 Ω F F := ⟨C.ρ γ, γ.toRingEquiv, C.w144029 γ⟩

structure v035323 {S : w753444 L} (M : w289150 Ω F S) (j : w205338 Ω F F) (G : v298013 S) (k : ℕ) : Prop where
  v : ∀ i f, M.v ((G.σ ^ k) i) (j.σ f) = M.v i f
  red : ∀ i i' f (y : ∀ i, S.K i), (G.σ ^ k) i = i' → M.v i f ≤ 1 → y i = M.red i f →
    (G.Φ ^ k) y i' = M.red i' (j.σ f)
  cls : ∀ β x, M.Over (x.v412612 j) ((G.π ^ k) β) ↔ M.Over x β

def w200138 (C : v861911 L F t) (b : w267866 L t) {S : w753444 L} (M : w289150 Ω F S) (N' : v752461 L t) : Prop :=
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.w492574 γ b → (∀ a ∈ N'.1, γ a = a) →
    ∀ i f, M.v i (C.ρ γ f) = M.v i f ∧ (M.v i f ≤ 1 → M.v i (C.ρ γ f - f) < 1)

structure w733139 (N N' : v752461 L t) (b : w267866 L t) (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  size : 0 < w553964 (b.1 u) ∧ e * w553964 (b.1 u) = b.v791575 N
  w727026 : b.w492574 γ b
  w991115 : γ u = algebraMap L Ω ζ * u
  pow : ∀ a ∈ N'.1, (γ ^ e) a = a
  int : ∀ a ∈ N'.1, ∃ n : ℤ, w553964 (b.1 a) = n * w553964 (b.1 u)
  gen : ∀ γ' : Ω ≃ₐ[N.1] Ω, b.w492574 γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a

structure v976633 (C : v861911 L F t) (b : w267866 L t) {r : ℕ} (q : Fin r → F) (c : Fin r → Ω) : Prop where
  span : Submodule.span Ω (Set.range q) = C.X.R 2 0
  inv : ∀ γ j, C.ρ γ (q j) = q j
  on : w430315 b.1 (C.ν 2 b) fun j => c j • q j
  size : ∀ j, 0 ≤ w553964 (b.1 (c j)) ∧ w553964 (b.1 (c j)) < b.v791575 C.N

def v599583 (N : v752461 L t) (b : w267866 L t) : ℝ := 1 - b.v791575 N + 2 * min 0 (w553964 (b.1 t))

def v511422 (X : Frame Ω F) {r : ℕ} (a₀ : Derivation ℤ F F) (a : Fin r → Derivation ℤ F F) (e : Fin (r + 1) → F) : Ω :=
  (Matrix.of fun i j => w076561 X (Matrix.vecCons a₀ a i) (e j)).det

def w316019 (C : v861911 L F t) {r : ℕ} (a₀ : Derivation ℤ F F) (a : Fin r → Derivation ℤ F F) (e : Fin (r + 1) → F)
    (b : w267866 L t) : ℝ := w553964 (w907786 Ω (C.ν 2 b) e) - w553964 (b.1 (v511422 C.X a₀ a e)) - v599583 C.N b

def w217371 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω)
    (_ : v861911 L F t) (_ : w267866 L t) (S : w753444 L), w289150 Ω F S → Prop) : Prop :=
  w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ (b : w267866 L t) (S : w753444 L) (M : w289150 Ω F S), w887255 C.X b.1 M →
    S.w252693 → C.w746031 b M → p L Ω F t C b S M

def w475216 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω)
    (_ : v861911 L F t) (r : ℕ) (_ : Derivation ℤ Ω Ω) (_ : Fin r → Derivation ℤ Ω Ω) (_ : Derivation ℤ F F),
    (Fin r → Derivation ℤ F F) → Prop) : Prop :=
  w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, w251271 C d₀ d a₀ a →
    p L Ω F t C r d₀ d a₀ a

end w439130.w902588.w526801
