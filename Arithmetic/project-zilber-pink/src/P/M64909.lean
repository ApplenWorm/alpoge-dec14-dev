import Mathlib
import P.M05346
import P.M24822
import P.M62824
import P.M11158

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w810099

open Filter NumberField IsDedekindDomain w099071 w733392
open w211692.Z (hyp)
open w598703 (w627172 v512875 w726142 v201174 v568159)

noncomputable section

variable (E : w574323)

def w492462 : Subring ℂ where
  carrier := {α | ∀ w ∈ E.L.lattice, α * w ∈ E.L.lattice}
  mul_mem' := fun {a b} ha hb w hw => by rw [mul_assoc]; exact ha _ (hb w hw)
  one_mem' := fun w hw => by rwa [one_mul]
  add_mem' := fun {a b} ha hb w hw => by rw [add_mul]; exact add_mem (ha w hw) (hb w hw)
  zero_mem' := fun w _ => by rw [zero_mul]; exact zero_mem _
  neg_mem' := fun {a} ha w hw => by rw [neg_mul]; exact neg_mem (ha w hw)

def w171064 : Submodule (w492462 E) ℂ where
  carrier := E.L.lattice
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem E.L.lattice
  smul_mem' := fun c _ hx => c.2 _ hx

abbrev w355979 : Type := ℂ ⧸ w171064 E

variable {E}

open Classical in
def w124289 (P : w355979 E) : ℂ := if P = 0 then 0 else v617636 E (Quotient.out P)
open Classical in
def w915658 (P : w355979 E) : ℂ := if P = 0 then 0 else v325544 E (Quotient.out P)
def co {ι : Type} (P : ι → w355979 E) : ι ⊕ ι → ℂ := Sum.elim (fun i => w124289 (P i)) fun i => w915658 (P i)
def v580090 {ι : Type} [Fintype ι] (a : ι → w492462 E) (P : ι → w355979 E) : w355979 E := ∑ i, a i • P i
def w802362 {ι κ : Type} [Fintype ι] (b : κ → ι → w492462 E) (P : ι → w355979 E) : κ → w355979 E := fun l => v580090 (b l) P
def w102134 (F : Set ℂ) (Q : w355979 E) : Prop := w124289 Q ∈ F ∧ w915658 Q ∈ F
def w851393 (Q : w355979 E) : Prop := IsAlgebraic ℚ (w124289 Q) ∧ IsAlgebraic ℚ (w915658 Q)
def w156585 {ι : Type} [Fintype ι] (P : ι → w355979 E) : Submodule (w492462 E) (ι → w492462 E) :=
  Submodule.span (w492462 E) {a | v580090 a P = 0}
def w381139 (F : Set ℂ) {ι : Type} [Fintype ι] (P : ι → w355979 E) : Submodule (w492462 E) (ι → w492462 E) :=
  Submodule.span (w492462 E) {a | w102134 F (v580090 a P)}
def w522481 {ι : Type} [Fintype ι] (P : ι → w355979 E) : Submodule (w492462 E) (ι → w492462 E) :=
  Submodule.span (w492462 E) {a | w851393 (v580090 a P)}
def w420949 {ι : Type} [Fintype ι] (P : ℕ → ι → w355979 E) : Submodule (w492462 E) (ι → w492462 E) :=
  Submodule.span (w492462 E) {a | ∀ᶠ m in hyp, v580090 a (P m) = 0}
def w102096 {ι : Type} [Fintype ι] (P : ℕ → ι → w355979 E) : Submodule (w492462 E) (ι → w492462 E) :=
  Submodule.span (w492462 E) {a | ∀ᶠ m in hyp, w851393 (v580090 a (P m))}
abbrev w407006 {ι : Type} (L : Submodule (w492462 E) (ι → w492462 E)) : ℕ := Module.finrank (w492462 E) L
def w689222 (C : IntermediateField w340002 ℂ) {ι : Type} (L : Submodule (w492462 E) (ι → w492462 E)) :
    Submodule C (ι → ℂ) :=
  Submodule.span C ((fun (a : ι → w492462 E) (i : ι) => (a i : ℂ)) '' (L : Set (ι → w492462 E)))
def w117227 {ι : Type} (a : ι → w492462 E) (S : ℝ) : Prop := ∀ i, ‖(a i : ℂ)‖ ≤ S
def w886667 {ι : Type} [Fintype ι] (P : ι → w355979 E) (S : ℝ) : Prop :=
  ∀ e : ι → w492462 E, w117227 e S → (∀ a ∈ w156585 P, a ⬝ᵥ e = 0) → e = 0
def w549820 {ι : Type} (P : ℕ → ι → w355979 E) : ℕ := w627172 ℚ (v512875 fun m => co (P m))
def v407895 (δ : ℂ → ℂ) (P : w355979 E) : ℂ := δ (w124289 P) / w915658 P
def w225675 (P : w355979 E) : ℝ := Real.sqrt (limUnder atTop fun k : ℕ => v818239 (w124289 ((2 ^ k : ℕ) • P)) / 4 ^ k)
def v769625 {ι : Type} [Fintype ι] (P : ι → w355979 E) : ℝ := ∑ i, w225675 (P i)

def w533961 (E : w574323) {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ i, IsAlgebraic ℚ (κ i)) ∧ E.l ∈ Set.range κ ∧ ∃ (ρ : w492462 E) (A B : Polynomial ℂ), ρ ≠ 0 ∧ IsCoprime A B ∧
    (ρ : ℂ) ∈ Set.range κ ∧ (∀ i, A.coeff i ∈ Set.range κ ∧ B.coeff i ∈ Set.range κ) ∧
    (∀ α : w492462 E, ∃ u v : ℤ, α = u + v * ρ ∧ ((ρ : ℂ).im = 0 → v = 0)) ∧ ∀ P : w355979 E, P ≠ 0 →
      (ρ • P = 0 ↔ B.eval (w124289 P) = 0) ∧ (ρ • P ≠ 0 → w124289 (ρ • P) * B.eval (w124289 P) = A.eval (w124289 P) ∧
        ρ * w915658 (ρ • P) * B.eval (w124289 P) ^ 2 =
          w915658 P * (Polynomial.derivative A * B - A * Polynomial.derivative B).eval (w124289 P))

abbrev w400965 {s : ℕ} (κ : Fin s → ℂ) : Type := ℂ ≃ₐ[IntermediateField.adjoin ℚ (Set.range κ)] ℂ

open Classical in
def v089970 (σ : ℂ → ℂ) (P : w355979 E) : w355979 E :=
  if h : ∃ Q : w355979 E, (Q = 0 ↔ P = 0) ∧ w124289 Q = σ (w124289 P) ∧ w915658 Q = σ (w915658 P) then h.choose else 0
def w929870 {ι : Type} (σ : ℂ → ℂ) (P : ι → w355979 E) : ι → w355979 E := fun i => v089970 σ (P i)
def w366884 {s : ℕ} (κ : Fin s → ℂ) {ι : Type} (P : ι → w355979 E) : ℕ := v201174 (Sum.elim κ (co P))

variable (E)

open Classical in
def w828684 : Prop :=
  (∀ z : ℂ, z ∉ E.L.lattice → w124289 (Submodule.Quotient.mk z : w355979 E) = v617636 E z ∧
    w915658 (Submodule.Quotient.mk z : w355979 E) = v325544 E z) ∧
  (∀ P : w355979 E, w915658 P ^ 2 = w124289 P * (w124289 P - 1) * (w124289 P - E.l) ∧ (w915658 P = 0 ↔ (2 : ℕ) • P = 0) ∧
    w124289 (-P) = w124289 P ∧ w915658 (-P) = -w915658 P) ∧
  (∀ P Q : w355979 E, P ≠ 0 → Q ≠ 0 → w124289 P = w124289 Q → w915658 P = w915658 Q → P = Q) ∧
  (∀ x y : ℂ, y ^ 2 = x * (x - 1) * (x - E.l) → ∃ P : w355979 E, P ≠ 0 ∧ w124289 P = x ∧ w915658 P = y) ∧
  (∃ e : w355979 E ≃+ (w651222 E.l).toAffine.Point, ∀ P, w972207 (e P) = w124289 P ∧ w733392.F.w281531 (e P) = w915658 P) ∧
  (∀ r : ℕ, 0 < r → {P : w355979 E | r • P = 0}.Finite ∧ {P : w355979 E | r • P = 0}.ncard = r ^ 2 ∧
    ∀ P : w355979 E, r • P = 0 → w851393 P)

def w413276 : Prop :=
  Module.Finite ℤ (w492462 E) ∧ IsNoetherianRing (w492462 E) ∧
  (∀ α : w492462 E, IsAlgebraic ℚ (α : ℂ) ∧ (α ≠ 0 → 1 ≤ ‖(α : ℂ)‖) ∧ ∃ (β : w492462 E) (N : ℕ),
    (β : ℂ) = starRingEnd ℂ α ∧ β * α = N) ∧ (∀ S : ℝ, {α : w492462 E | ‖(α : ℂ)‖ ≤ S}.Finite) ∧
  (∃ c : ℝ, ∀ u v : ℤ, |(u : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖ ∧ |(v : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖) ∧
  ∃ c : ℝ, ∀ (n Q : ℕ) (a : Fin n → w492462 E) (w271445 : Fin n), 1 ≤ Q → a w271445 ≠ 0 → w117227 a ‖(a w271445 : ℂ)‖ →
    ∃ (u : ℕ) (b : Fin n → w492462 E), b w271445 ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ w117227 b (c * (Q : ℝ) ^ (2 * n)) ∧
      w117227 (a w271445 • b - (u : w492462 E) • a) (c * ‖(a w271445 : ℂ)‖ / Q)

def w517145 : Prop := ∃ (s : ℕ) (κ : Fin s → ℂ), w533961 E κ

def w781405 : Prop :=
  (∀ (ι : Type) [Fintype ι] (u v : ι → ℂ), (∀ G : MvPolynomial ι ℤ,
    MvPolynomial.aeval u G = 0 ↔ MvPolynomial.aeval v G = 0) → ∃ σ : ℂ ≃+* ℂ, ∀ i, σ (u i) = v i) ∧
  (∀ (C A F : Type) [Field C] [CommRing A] [Field F] [CharZero C] [Algebra C A] [Algebra C F]
    [Algebra A F] [IsScalarTower C A F], Function.Injective (algebraMap A F) → ∀ D : Derivation C A F,
      ∃ D' : Derivation C F F, ∀ a, D' (algebraMap A F a) = D a) ∧
  ∃ θ : w211692.Z.v895175 ℂ ≃+* ℂ, ∀ c : ℂ, IsAlgebraic ℚ c → θ (w211692.Z.w260469 c) = c

def w550012 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ σ : ℂ →+* ℂ, (∀ i, σ (κ i) = κ i) → ∀ (P Q : w355979 E) (α : w492462 E), (v089970 σ P = 0 ↔ P = 0) ∧
    w124289 (v089970 σ P) = σ (w124289 P) ∧ w915658 (v089970 σ P) = σ (w915658 P) ∧ v089970 σ (P + Q) = v089970 σ P + v089970 σ Q ∧
    v089970 σ (α • P) = α • v089970 σ P) ∧
  (∀ (σ τ : w400965 κ) (P : w355979 E), v089970 (σ * τ : w400965 κ) P = v089970 σ (v089970 τ P) ∧ v089970 (1 : w400965 κ) P = P) ∧
  (∀ F : Subfield ℂ, (∀ i, κ i ∈ F) → ∀ (P Q : w355979 E) (α : w492462 E), w102134 F (0 : w355979 E) ∧ (w102134 F P →
    w102134 F (α • P) ∧ (w102134 F Q → w102134 F (P + Q))) ∧ (α ≠ 0 → w102134 F (α • P) →
      IsAlgebraic F (w124289 P) ∧ IsAlgebraic F (w915658 P))) ∧
  (∀ (ι : Type) [Fintype ι], (∀ (P : ι → w355979 E) (a : ι → w492462 E), (a ∈ w156585 P ↔ v580090 a P = 0) ∧
      (a ∈ w522481 P ↔ w851393 (v580090 a P)) ∧ ∀ C : IntermediateField w340002 ℂ, a ∈ w381139 C P ↔ w102134 C (v580090 a P)) ∧
    ∀ P : ℕ → ι → w355979 E, (∀ a, a ∈ w420949 P ↔ ∀ᶠ m in hyp, v580090 a (P m) = 0) ∧
      (∀ a, a ∈ w102096 P ↔ ∀ᶠ m in hyp, w851393 (v580090 a (P m))) ∧ (∀ᶠ m in hyp, w420949 P ≤ w156585 (P m)) ∧
      ∀ᶠ m in hyp, w102096 P ≤ w522481 (P m)) ∧
  ∀ (ι : Type) [Fintype ι] (P : ι → w355979 E), (∀ i, w851393 (P i)) →
    (Set.range fun σ : w400965 κ => w929870 σ P).Finite ∧ 1 ≤ w366884 κ P ∧
    (Set.range fun σ : w400965 κ => w929870 σ P).ncard * v201174 κ = w366884 κ P ∧
    ∀ σ : w400965 κ, w156585 (w929870 σ P) = w156585 P ∧ w366884 κ (w929870 σ P) = w366884 κ P ∧ ∀ i, w851393 (w929870 σ P i)

def w538605 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (S : ℕ) (a : ι → w492462 E) (P P' : ι → w355979 E), 2 ≤ S → w117227 a S →
    (∀ i, P i = 0 ↔ P' i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, w733392.G.w632472 G (S ^ c) →
      (MvPolynomial.aeval (Sum.elim κ (co P)) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co P')) G = 0)) →
    (v580090 a P = 0 ↔ v580090 a P' = 0) ∧ ∃ X Y Z : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ,
      w733392.G.w632472 X (S ^ c) ∧ w733392.G.w632472 Y (S ^ c) ∧ w733392.G.w632472 Z (S ^ c) ∧ ∀ U ∈ ({P, P'} : Set (ι → w355979 E)),
        MvPolynomial.aeval (Sum.elim κ (co U)) Z ≠ 0 ∧
        w124289 (v580090 a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) X ∧
        w915658 (v580090 a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) Y

def w488885 : Prop :=
  ∃ (θ : w211692.Z.v895175 ℂ ≃+* ℂ) (hat : (ℕ → w355979 E) →ₗ[w492462 E] w355979 E),
    (∀ c : ℂ, IsAlgebraic ℚ c → θ (w211692.Z.w260469 c) = c) ∧ ∀ Q : ℕ → w355979 E,
      (hat Q = 0 ↔ ∀ᶠ m in hyp, Q m = 0) ∧ w124289 (hat Q) = θ (Germ.ofFun fun m => w124289 (Q m)) ∧
        w915658 (hat Q) = θ (Germ.ofFun fun m => w915658 (Q m))

def w576432 : Prop :=
  ∀ (C : IntermediateField w340002 ℂ) (δ δ' : Derivation C ℂ ℂ) (P Q : w355979 E) (α : w492462 E),
    v407895 δ (P + Q) = v407895 δ P + v407895 δ Q ∧ v407895 δ (α • P) = α * v407895 δ P ∧ δ (w124289 P) = v407895 δ P * w915658 P ∧
      v407895 (⁅δ, δ'⁆ : Derivation C ℂ ℂ) P = δ (v407895 δ' P) - δ' (v407895 δ P)

def w466622 : Prop :=
  ∀ (C : IntermediateField w340002 ℂ) (δ : Derivation C ℂ ℂ) (P : w355979 E), δ (w124289 P) ≠ 0 →
    (∀ Q : w355979 E, w102134 (IntermediateField.adjoin C {w124289 P, w915658 P}) Q → ∃ α : w492462 E, v407895 δ Q = α * v407895 δ P) ∧
    ∀ w ∈ IntermediateField.adjoin C {w124289 P, w915658 P}, ∀ c ∈ C, δ w = c * v407895 δ P → c = 0

def w527224 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ (∀ P Q : w355979 E, w851393 P → w851393 Q → w225675 (P + Q) ≤ w225675 P + w225675 Q ∧
    (∀ k : ℤ, w225675 (k • P) = |(k : ℝ)| * w225675 P) ∧ (∀ α : w492462 E, w225675 (α • P) ≤ c * ‖(α : ℂ)‖ * w225675 P) ∧
    |w225675 P ^ 2 - v818239 (w124289 P)| ≤ c ∧ v818239 (w915658 P) ≤ 2 * v818239 (w124289 P) + c ∧ ∀ σ : w400965 κ, w225675 (v089970 σ P) = w225675 P) ∧
    ∀ (n Q : ℕ) (y : Fin n → w355979 E) (a : Fin n → w492462 E), (∀ i, w851393 (y i)) → 1 ≤ Q → a ≠ 0 → v580090 a y = 0 →
      ∃ b : Fin n → w492462 E, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ w117227 b (c * (Q : ℝ) ^ (2 * n)) ∧
        w225675 (v580090 b y) ≤ c * v769625 y / Q

def w620646 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℕ, ∀ (P : w355979 E) (d : ℕ), w851393 P → w366884 κ ![P] ≤ d → w225675 P * ((d : ℝ) + 1) ^ c ≤ 1 →
    ∃ k : ℕ, 0 < k ∧ k ≤ (d + 1) ^ c ∧ k • P = 0

def w883958 : Prop :=
  ∀ (F Γ : Type) [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (φ : F →+* ℂ)
    (l x y x' y' t : F) (Q Q' : w355979 E), φ l = E.l → v 2 = 1 → v l = 1 → v (1 - l) = 1 → Q ≠ 0 → Q' ≠ 0 →
    Q ≠ Q' → φ x = w124289 Q → φ y = w915658 Q → φ x' = w124289 Q' → φ y' = w915658 Q' → φ t = w124289 (Q' - Q) →
    ((v x ≤ 1 ∧ v (x' - x) < 1 ∧ v (y' - y) < 1) ∨ (1 < v x ∧ 1 < v x')) → 1 < v t

def w643057 : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule (w492462 E) (ι → w492462 E)),
    w407006 (B ⊔ L) + w407006 (B ⊓ L) = w407006 B + w407006 L ∧
    (∃ b : Fin (w407006 B) → ι → w492462 E, LinearIndependent (w492462 E) b ∧ (∀ l, b l ∈ B) ∧
      ∃ r : ℕ, 0 < r ∧ ∀ a ∈ B, r • a ∈ Submodule.span (w492462 E) (Set.range b)) ∧
    (∃ J : Finset ι, J.card + w407006 B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ w407006 B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → w492462 E, r • a ∈ B) ∧
    ((∀ a ∈ L, ∃ q : w492462 E, q ≠ 0 ∧ q • a ∈ B) → w407006 L ≤ w407006 B) ∧
    (∀ C : IntermediateField w340002 ℂ, Module.finrank C (w689222 C B) = w407006 B) ∧
    ∀ (τ : Type) [Fintype τ] (a : τ → ι → w492462 E),
      (∀ v ∈ L, ∃ q : w492462 E, q ≠ 0 ∧ q • v ∈ Submodule.span (w492462 E) (Set.range a)) →
      ∃ T : Finset τ, w407006 (B ⊔ L) ≤ T.card + w407006 B ∧ ∀ (C : IntermediateField w340002 ℂ) (lam : τ → C),
        (∑ l ∈ T, lam l • fun i => (a l i : ℂ)) ∈ w689222 C B → ∀ l ∈ T, lam l = 0) ∧
  (∀ (k n : ℕ) (L : Submodule (w492462 E) (Fin k × Fin n → w492462 E)), ∃ w283160 : Fin k → Submodule (w492462 E) (Fin n → w492462 E),
    w407006 L = ∑ i, w407006 (w283160 i) ∧ ∀ i a, a ∈ w283160 i ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
  ∀ (n : ℕ) (L : Submodule (w492462 E) (Fin n → w492462 E)) (S : ℝ), 1 ≤ S →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ w117227 b S) →
    (∃ b : Fin n → Fin n → w492462 E, (∀ l, b l ∈ L ∧ w117227 (b l) S) ∧
      ∀ v ∈ L, ∃ q : w492462 E, q ≠ 0 ∧ q • v ∈ Submodule.span (w492462 E) (Set.range b)) ∧
    (w407006 L < n → ∃ e : Fin n → w492462 E, e ≠ 0 ∧ w117227 e (S ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

structure Base {s : ℕ} (κ : Fin s → ℂ) : Prop where
  w927159 : w533961 E κ
  q0 : w828684 E
  w087246 : w413276 E
  aut : w781405
  act : w550012 E κ
  con : w538605 E κ
  hat : w488885 E
  om : w576432 E
  ht : w527224 E κ
  w583709 : w643057 E

def w750438 : Prop :=
  ∀ (C : IntermediateField w340002 ℂ) [IsAlgClosed C] (ι : Type) [Fintype ι] (P : ι → w355979 E) (γ : ι → C) (w : ℂ),
    (∀ δ : Derivation C ℂ ℂ, δ w = ∑ i, (γ i : ℂ) * v407895 δ (P i)) → (fun i => (γ i : ℂ)) ∈ w689222 C (w381139 C P)

def w485178 : Prop :=
  ∀ (C : IntermediateField w340002 ℂ) [IsAlgClosed C] (ι L Z : Type) [Fintype ι] [Fintype L] [Fintype Z]
    (Δ : Set (Derivation C ℂ ℂ)) (P : ι → w355979 E) (c : L → ι → C) (w : L → ℂ) (D : Z → Derivation C ℂ ℂ)
    (w899098 : Z → ι), (∀ f : ℂ, (∀ δ ∈ Δ, δ f = 0) → f ∈ C) →
    (∀ lam : L → C, (∑ l, lam l • fun i => (c l i : ℂ)) ∈ w689222 C (w381139 C P) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, (c l i : ℂ) * v407895 δ (P i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (w124289 (P (w899098 k'))) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ w627172 C (Sum.elim (co P) w)

def w552546 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → w355979 E),
    ∀ᶠ m in hyp, w407006 (w522481 (P m)) + w627172 w340002 (co (P m)) ≤ w407006 (w102096 P) + w726142 w340002 fun m => co (P m)

def w847755 (n : ℕ) : Prop :=
  ∀ P : ℕ → Fin n → w355979 E, (∀ m i, w851393 (P m i)) → w420949 P = ⊥ → ∀ᶠ m in hyp, w407006 (w156585 (P m)) ≤ w549820 P

variable {E}

def w839332 {n : ℕ} (P : ℕ → Fin n → w355979 E) : Prop :=
  0 < n ∧ (∀ m i, w851393 (P m i)) ∧ w420949 P = ⊥ ∧ ∀ (k : ℕ) (b : Fin k → Fin n → w492462 E), k < n →
    LinearIndependent (w492462 E) b → ∀ᶠ m in hyp, w549820 P + k <
      w549820 (fun m => w802362 b (P m)) + w407006 (Submodule.span (w492462 E) (Set.range b) ⊔ w156585 (P m))

def w220291 {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → w355979 E) (m : ℕ) : ℕ := w366884 κ (P m) + 2

def w354033 {n : ℕ} (P η : Fin n → w355979 E) : Prop :=
  w407006 (w522481 η) < n ∧ w407006 (w522481 η ⊔ w156585 P) ≤ w407006 (w522481 η) + w627172 w340002 (co η) ∧ ∀ b ∈ w522481 η, v580090 b η = v580090 b P

def w209264 {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → w355979 E) : Prop :=
  ∃ (σ : ℕ → w400965 κ) (η : ℕ → Fin n → w355979 E),
    (∀ G : MvPolynomial (Fin n ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (co (P m)) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (co (η m)) G = 0) ∧ ∀ᶠ m in hyp, w354033 (w929870 (σ m) (P m)) (η m)

def w115225 {k c e : ℕ} (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (a : Fin c → Fin k → ℂ) (p : Fin k → ℂ) : Prop :=
  ∃ (d : ℂ → Fin c × Fin e → ℂ) (ζ : ℂ → Fin k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ t in nhds (0 : ℂ), ζ t = p) ∧
    (∀ᶠ t in nhds (0 : ℂ), ζ t ∈ Z ∧ ∀ l, ∑ j, a l j * ζ t j = ∑ r, β r * d t (l, r)) ∧
    ∀ u u' : Fin c × Fin e, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ t in nhds (0 : ℂ), MvPolynomial.eval ![d t u, d t u'] H = 0

def w583172 {k : ℕ} (Z : Set (Fin k → ℂ)) : Prop :=
  ∀ p : Fin k → ℂ, ∃ (N : ℕ) (F : Fin N → (Fin k → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (F i) p) ∧
    ∀ᶠ ζ in nhds p, ζ ∈ Z → (∀ i, F i ζ = 0) ∧ ∀ᶠ ζ' in nhds ζ, (∀ i, F i ζ' = 0) → ζ' ∈ Z

def w715211 : Prop :=
  ∀ (k c e : ℕ) (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (ρ ε : ℝ), w583172 Z → 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ,
    1 ≤ T → ∀ (a : Fin c → Fin k → ℂ) (w421579 : Finset (Fin k → ℂ)),
      (∀ ζ ∈ w421579, ζ ∈ Z ∧ ‖ζ‖ ≤ ρ ∧ ∃ d : Fin c × Fin e → ℤ, (∀ u, |(d u : ℝ)| ≤ T) ∧
        ∀ l, ∑ j, a l j * ζ j = ∑ r, β r * (d (l, r) : ℂ)) →
      c0 * T ^ ε < (w421579.card : ℝ) → ∃ p ∈ w421579, w115225 Z β a p

variable (E)

def w679278 {n : ℕ} (w413139 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) : Set (Fin n → ℂ) :=
  {ζ | (∀ i, ζ i ∉ E.L.lattice) ∧ ∀ G ∈ w413139,
    MvPolynomial.aeval (Sum.elim (fun i => v617636 E (ζ i)) fun i => v325544 E (ζ i)) G = 0}

def w064955 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → w355979 E), (∀ k < n, w847755 E k) → (∀ m i, w851393 (P m i)) → w420949 P = ⊥ →
    (∀ᶠ m in hyp, w549820 P < w407006 (w156585 (P m))) → w839332 P

def v773960 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ (n : ℕ) (P : ℕ → Fin n → w355979 E), w839332 P → (∀ σ : ℕ → w400965 κ, w839332 fun m => w929870 (σ m) (P m)) ∧
    ∀ S : ℝ, ∀ᶠ m in hyp, w886667 (P m) S) ∧
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P P' : ℕ → ι → w355979 E) (b : τ → ι → w492462 E),
    (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ P' m i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp,
      MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co (P' m))) G = 0) →
      w549820 (fun m => w802362 b (P m)) = w549820 (fun m => w802362 b (P' m)) ∧ w549820 P = w549820 P' ∧
        w549820 (fun m => w802362 b (P m)) ≤ w549820 P

def v739701 : Prop := ∀ (n : ℕ) (w413139 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)), w583172 (w679278 E w413139)

def w171972 : Prop :=
  ∀ (n c : ℕ) (w413139 : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) (a : Fin c → Fin n → w492462 E) (p : Fin n → ℂ),
    w115225 (w679278 E w413139) ![E.L.ω₁, E.L.ω₂] (fun l j => (a l j : ℂ)) p →
    (∀ i, w851393 (Submodule.Quotient.mk (p i) : w355979 E)) →
    (∀ v ∈ w156585 fun i => (Submodule.Quotient.mk (p i) : w355979 E),
      ∃ q : w492462 E, q ≠ 0 ∧ q • v ∈ Submodule.span (w492462 E) (Set.range a)) →
      ∃ η : Fin n → w355979 E, (∀ G ∈ w413139, MvPolynomial.aeval (co η) G = 0) ∧
        w354033 (fun i => (Submodule.Quotient.mk (p i) : w355979 E)) η

def w534748 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → w355979 E), w839332 P → (∃ j : ℕ, ∀ᶠ m in hyp, v769625 (P m) ≤ (w220291 κ P m : ℝ) ^ j) → w209264 κ P
def w790561 {s : ℕ} (κ : Fin s → ℂ) : Prop := ∀ (n : ℕ) (P : ℕ → Fin n → w355979 E), w839332 P → w209264 κ P → False

variable {E}

def w733139 {s n : ℕ} (κ : Fin s → ℂ) (u : Fin n → w355979 E) (θ : ℝ) : Prop :=
  ∀ σ : w400965 κ, w929870 σ u ≠ u → ∃ b : Fin n → w492462 E, v580090 b (w929870 σ u - u) ≠ 0 ∧ w225675 (v580090 b (w929870 σ u - u)) ≤ θ

def v050344 {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → w355979 E) (Y : ℝ) : Set (w400965 κ) :=
  {σ | (∀ τ : w400965 κ, w929870 σ (w929870 τ u) = w929870 τ u) ∧ ∀ τ τ' : w400965 κ,
    (∀ k, w225675 (v089970 τ (P k) - v089970 τ' (P k)) ≤ Y) → w929870 σ (w929870 τ P - w929870 τ' P) = w929870 τ P - w929870 τ' P}

def w038703 {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → w355979 E) (Y : ℝ) : Set (Fin n → w355979 E) :=
  (fun σ : w400965 κ => w929870 σ P) '' v050344 κ P u Y

def w870640 {s n : ℕ} (κ : Fin s → ℂ) (P : Fin n → w355979 E) (B : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* ℂ), (∀ i, Sum.elim κ (co P) i ∈ Set.range φ) ∧
    Module.finrank ℚ K = w366884 κ P ∧ w280798 K ≤ B

def Proj {n : ℕ} (P : ℕ → Fin n → w355979 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → w492462 E) : Prop :=
  ∃ w271445 : ℕ, ∀ᶠ m in hyp, (∀ l, w117227 (A m l) ((X m : ℝ) ^ w271445)) ∧
    ∃ q : w492462 E, q ≠ 0 ∧ ∀ a ∈ w156585 (P m), ∑ l, a l • A m l = q • a

variable (E)

def w047994 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (n Q : ℕ) (u : Fin n → w355979 E), (∀ i, w851393 (u i)) → 1 ≤ Q →
    w886667 u ((c * (Q : ℝ) ^ (2 * n)) ^ n) → w733139 κ u (c * v769625 u / Q)

def w645496 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ (c : ℝ) (w314287 : ℕ), 0 < w314287 ∧ ∀ (w131897 : Type) [Field w131897] [NumberField w131897] [IsGalois ℚ w131897] (φ : w131897 →+* ℂ)
    (F : IntermediateField ℚ w131897) (n μ : ℕ) (u : Fin n → w355979 E) (θ : ℝ) (H : Subgroup (w131897 ≃ₐ[ℚ] w131897))
    (k : Fin s → F) (z : Fin n ⊕ Fin n → F), (∀ i, φ (k i) = κ i) → (∀ i, φ (z i) = co u i) → w733139 κ u θ →
    F.fixingSubgroup ≤ H → (∀ σ ∈ H, ∀ i, σ (k i : w131897) = k i) →
    ((fun (σ : w131897 ≃ₐ[ℚ] w131897) i => σ (z i : w131897)) '' (H : Set (w131897 ≃ₐ[ℚ] w131897))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, (w314287 : 𝓞 F) ∉ v.asIdeal ∧ ∃ w : HeightOneSpectrum (𝓞 w131897), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (w131897 ≃ₐ[ℚ] w131897) w.asIdeal ∧ ∃ i, σ (z i : w131897) ≠ z i) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (μ : ℝ) ^ 2 * (θ ^ 2 + c)

def w881752 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ n μ : ℕ, ∃ c : ℕ, ∀ (P : Fin n → w355979 E) (A : Fin n → Fin n → w492462 E) (Y w507880 w742904 : ℝ), (∀ i, w851393 (P i)) →
    0 ≤ Y → w733139 κ P w507880 → (∀ τ : w400965 κ, w733139 κ (w929870 τ (w802362 A P)) w742904) → (w038703 κ P (w802362 A P) Y).ncard ≤ μ →
      w870640 κ P (((w366884 κ P : ℝ) + 2) ^ c * (Y ^ 2 + w742904 ^ 2 + 1) + c * w507880 ^ 2)

def w413376 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → w355979 E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → ∃ A : ℕ → Fin n → Fin n → w492462 E,
    Proj P X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, w886667 (w802362 (A m) (P m)) ((X m : ℝ) ^ j)

def w223734 : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G G' : MvPolynomial ι ℤ, w733392.G.w632472 G (X m ^ j) →
      w733392.G.w632472 G' (X m ^ j) → (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G / MvPolynomial.aeval (η m) G') →
        v818239 (MvPolynomial.aeval (y m) G / MvPolynomial.aeval (y m) G') ≤ (X m : ℝ) ^ j')

def w211892 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → w355979 E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m i, w851393 (P m i)) →
    ∃ η : ℕ → ι → w355979 E, (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ η m i = 0) ∧
      (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp, MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔
        MvPolynomial.aeval (Sum.elim κ (co (η m))) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → w492462 E, w117227 a ((X m : ℝ) ^ j) →
        (v580090 a (P m) = 0 → v580090 a (η m) = 0) ∧ (w851393 (v580090 a (η m)) → w225675 (v580090 a (P m)) ≤ (X m : ℝ) ^ j')

def w506625 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → w355979 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → w492462 E) (σ : ℕ → ℕ → w400965 κ), w839332 P →
    (∀ m, 2 ≤ X m) → Proj P X A → (∀ k m, w802362 (A m) (w929870 (σ k m) (P m)) = w802362 (A m) (P m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ (r j : ℕ) (φ : Fin n → Fin i → Fin n → w492462 E), 0 < r ∧ ∀ᶠ m in hyp, ∀ l,
        w225675 (r • v089970 (σ i m) (P m l) - ∑ k : Fin i, v580090 (φ l k) (w929870 (σ k m) (P m))) ≤ (X m : ℝ) ^ j

def w269864 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → w355979 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → w492462 E), w839332 P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : w400965 κ → Fin (t0 + 1), ∀ σ τ : w400965 κ,
      w802362 (A m) (w929870 σ (P m)) = w802362 (A m) (P m) → w802362 (A m) (w929870 τ (P m)) = w802362 (A m) (P m) →
        cl σ = cl τ → ∀ l, w225675 (v089970 σ (P m l) - v089970 τ (P m l)) ≤ (X m : ℝ) ^ j

def w383877 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → w355979 E) (H : ℕ → Subgroup (w400965 κ)), w839332 P →
    (∀ m, ∀ σ ∈ H m, ∀ τ ∈ H m, w929870 τ (w929870 σ (P m) - P m) = w929870 σ (P m) - P m) →
      ∃ r : ℕ, 0 < r ∧ ∀ᶠ m in hyp, ∀ σ ∈ H m, r • (w929870 σ (P m) - P m) = 0

def w406518 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → w355979 E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → w492462 E), w839332 P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (w038703 κ (P m) (w802362 (A m) (P m)) ((X m : ℝ) ^ j)).ncard ≤ μ

variable {E}

def w885911 {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → w355979 E) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (w220291 κ P m : ℝ) ^ j < v769625 (P m)

def w488775 {n : ℕ} (P : ℕ → Fin n → w355979 E) (w798693 : ℕ → ℝ) (a : Fin n → w492462 E) : Prop :=
  ∃ C : ℝ, ∀ᶠ m in hyp, w225675 (v580090 a (P m)) ^ 2 ≤ C * w798693 m

def w914208 {n : ℕ} (P : ℕ → Fin n → w355979 E) (w798693 : ℕ → ℝ) : Prop :=
  ∀ (σ : Type) [Fintype σ] (b : Option σ → Fin n → w492462 E) (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    AlgebraicIndependent ℚ (v512875 fun m (i : σ) => w124289 (v580090 (b (some i)) (P m))) →
    (∀ᶠ m in hyp, MvPolynomial.aeval (fun i => w124289 (v580090 (b i) (P m))) F = 0 ∧ w915658 (v580090 (b none) (P m)) *
      MvPolynomial.aeval (fun i => w124289 (v580090 (b i) (P m))) (MvPolynomial.pderiv none F) ≠ 0) →
      ∃ C : ℝ, ∀ᶠ m in hyp, ∀ i, v818239 (w803459 F (fun i => w124289 (v580090 (b i) (P m))) (fun i => w915658 (v580090 (b i) (P m))) i) ≤
        ε * v568159 (fun i => w124289 (v580090 (b i) (P m))) + C * w798693 m

variable (E)

def w926895 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → w355979 E), w839332 P → w885911 κ P →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, w870640 κ (P m) (ε * v769625 (P m) ^ 2)

def w352017 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  w796037 → ∀ (n : ℕ) (P : ℕ → Fin n → w355979 E), w885911 κ P →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, w870640 κ (P m) (ε * v769625 (P m) ^ 2)) → ∃ w798693 : ℕ → ℝ, (∀ m, 1 ≤ w798693 m) ∧
      w914208 P w798693 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, w798693 m ≤ ε * v769625 (P m) ^ 2

def w492572 : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : ℕ → ι → ℂ) (u : ℕ → ℂ), (∀ m i, IsAlgebraic ℚ (g m i)) →
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v512875 g))) (Germ.ofFun u : w211692.Z.v895175 ℂ) →
      ∃ C : ℝ, ∀ᶠ m in hyp, v818239 (u m) ≤ C * (1 + v568159 (g m))

def w924598 : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (F : MvPolynomial (Option σ) ℤ) (U : Option σ → w355979 E)
    (b : τ → Option σ → w492462 E), MvPolynomial.aeval (fun i => w124289 (U i)) F = 0 →
    w915658 (U none) * MvPolynomial.aeval (fun i => w124289 (U i)) (MvPolynomial.pderiv none F) ≠ 0 →
    (∀ a : Option σ → w492462 E, IsAlgebraic (IntermediateField.adjoin ℚ
        (Set.range (w803459 F (fun i => w124289 (U i)) fun i => w915658 (U i)))) (w124289 (v580090 a U)) →
      ∃ q : w492462 E, q ≠ 0 ∧ q • a ∈ Submodule.span (w492462 E) (Set.range b)) →
      ¬ AlgebraicIndependent ℚ fun k => w124289 (v580090 (b k) U)

def w926680 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → w355979 E) (w798693 : ℕ → ℝ), (∀ m i, w851393 (P m i)) → (∀ m, 1 ≤ w798693 m) → w914208 P w798693 →
    ∀ (τ : Type) [Fintype τ] (c : τ → Fin n → w492462 E), (∀ k, w488775 P w798693 (c k)) →
      AlgebraicIndependent ℚ (v512875 fun m k => w124289 (v580090 (c k) (P m))) → ∀ (r : ℕ) (z : Fin r → Fin n → w492462 E),
        (∀ lam : Fin r → w492462 E, w488775 P w798693 (∑ l, lam l • z l) → lam = 0) →
          AlgebraicIndependent ℚ (v512875 fun m k => w124289 (v580090 (Sum.elim c z k) (P m)))

def v297605 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → w355979 E) (w798693 : ℕ → ℝ), w839332 P → (∀ m, 1 ≤ w798693 m) → w914208 P w798693 →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, w798693 m ≤ ε * v769625 (P m) ^ 2) → False

theorem w671986 {s : ℕ} {κ : Fin s → ℂ} (m1 : w064955 E) (w915672 : w534748 E κ) (w905775 : w790561 E κ) (e1 : w926895 E κ)
    (w247127 : w352017 E κ) (e2 : v297605 E) (h : w796037) (n : ℕ) : w847755 E n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hP h0
    by_contra hc
    have hb : w839332 P := m1 n P ih hP h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, v769625 (P m) ≤ (w220291 κ P m : ℝ) ^ j
    · exact w905775 n P hb (w915672 n P hb hs)
    · have hl : w885911 κ P := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      obtain ⟨w798693, h1, h2, h3⟩ := w247127 h n P hl (e1 n P hb hl)
      exact e2 n P w798693 hb h1 h2 h3

def w845598 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → w355979 E), (∀ m i, w851393 (P m i)) →
    ∀ᶠ m in hyp, w407006 (w156585 (P m)) ≤ w407006 (w420949 P) + w549820 P

def w074002 {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → w355979 E) (U : τ → w355979 E) (S : ℝ),
    AlgebraicIndependent ℚ (fun k => w124289 (U k)) → ∃ (P' : ι ⊕ τ → w355979 E) (r : ℕ), 0 < r ∧ (∀ i, w851393 (P' i)) ∧
      (∀ k, r • P' (Sum.inr k) = 0) ∧
      (∀ a : ι ⊕ τ → w492462 E, w117227 a S → (v580090 a (Sum.elim P U) = 0 ↔ v580090 a P' = 0)) ∧
      (∀ i, P' i = 0 ↔ Sum.elim P U i = 0) ∧ ∀ G : MvPolynomial (Fin s ⊕ ((ι ⊕ τ) ⊕ (ι ⊕ τ))) ℤ,
        MvPolynomial.aeval (Sum.elim κ (co (Sum.elim P U))) G = 0 → MvPolynomial.aeval (Sum.elim κ (co P')) G = 0

def w561525 : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → w355979 E) (t : τ → ℂ), AlgebraicIndependent ℚ t →
    ∃ k : ℕ, ∀ U : τ → w355979 E, (∀ i, w124289 (U i) = t i + k) → ∀ (a : ι → w492462 E) (c : τ → w492462 E),
      v580090 a P + v580090 c U = 0 → c = 0

def w519824 : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ℕ → ι → w355979 E) (t : ℕ → τ → ℂ),
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (t m)) → ∀ᶠ m in hyp,
      w407006 (w156585 (P m)) + Fintype.card τ ≤ w407006 (w420949 P) + w627172 ℚ (Sum.elim (v512875 fun m => co (P m)) (v512875 t))

def w979360 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n q → ∀ P : Fin n → w355979 E, (∀ i, P i ≠ 0) →
    Fin.append (fun i => w124289 (P i)) (fun i => w915658 (P i)) ∈ w687955 q →
    (∀ F : MvPolynomial (Fin (n + n)) w340002,
      MvPolynomial.aeval (Fin.append (fun i => w124289 (P i)) fun i => w915658 (P i)) F = 0 →
        MvPolynomial.map (algebraMap w340002 ℂ) F ∈ q) → w437001 E (w687955 q) = w407006 (w156585 P)

def w254642 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    ∃ S : Finset (MvPolynomial (Fin (n + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub E n q → p ≤ q → w316019 E n q < w316019 E n p → ∃ F ∈ S, F ∈ q

structure w772755 : Prop where
  q0 : ∀ E, w828684 E
  w087246 : ∀ E, w413276 E
  aut : w781405
  ex : w752223
  w687699 : ∀ E, w828684 E → w413276 E → w517145 E
  act : ∀ E {s} (κ : Fin s → ℂ), w533961 E κ → w828684 E → w413276 E → w781405 → w550012 E κ
  con : ∀ E {s} (κ : Fin s → ℂ), w533961 E κ → w828684 E → w413276 E → w538605 E κ
  hat : ∀ E {s} (κ : Fin s → ℂ), w533961 E κ → w828684 E → w781405 → w538605 E κ → w488885 E
  om : ∀ E {s} (κ : Fin s → ℂ), w533961 E κ → w828684 E → w576432 E
  ht : ∀ E {s} (κ : Fin s → ℂ), w533961 E κ → w828684 E → w413276 E → w550012 E κ → w527224 E κ
  w583709 : ∀ E, w413276 E → w643057 E
  w776065 : ∀ E, w828684 E → w466622 E
  red : ∀ E, w828684 E → w883958 E
  w938647 : w715211
  w944269 : w223734
  w579066 : w492572
  c1 : ∀ E, v739701 E
  w882408 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w620646 E κ
  res : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w466622 E → w750438 E
  w273546 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w750438 E → w485178 E
  wz : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w485178 E → w552546 E
  m1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w064955 E
  w066881 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → v773960 E κ
  c2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w485178 E → w171972 E
  w915672 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w620646 E κ → w715211 → v739701 E → w171972 E → w534748 E κ
  w905775 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → v773960 E κ → w552546 E → w790561 E κ
  p1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w047994 E κ
  w042049 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w883958 E → w645496 E κ
  w734003 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w902030.w212014 → w645496 E κ → w881752 E κ
  w902681 : w902030.w212014
  w868376 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w413376 E
  w670587 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w223734 → w211892 E κ
  w884570 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → v773960 E κ → w552546 E → w211892 E κ → w506625 E κ
  w597132 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w506625 E κ → w269864 E κ
  fin : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w750438 E → w383877 E κ
  w969214 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w269864 E κ → w383877 E κ → w406518 E κ
  e1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → v773960 E κ → w047994 E κ → w881752 E κ → w413376 E → w406518 E κ → w926895 E κ
  w247127 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w352017 E κ
  w668337 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w750438 E → w924598 E
  w187560 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w492572 → w924598 E → w926680 E
  e2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w926680 E → v297605 E
  w450000 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → (∀ n, w847755 E n) → w845598 E
  t2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w074002 E κ
  w823203 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w561525 E
  w484959 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w074002 E κ → w561525 E → w845598 E → w519824 E
  g1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w883958 E → w074002 E κ → w979360 E
  w802905 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → w979360 E → w519824 E → w254642 E
  w939410 : (w796037 → ∀ E, w254642 E) → w413159
  opt : w413159 → w797695

theorem w846923 (l : w772755) : w413159 ∧ w797695 ∧ w752223 := by
  have hO : w796037 → ∀ E, w254642 E := fun h E => by
    obtain ⟨s, κ, hk⟩ := l.w687699 E (l.q0 E) (l.w087246 E)
    have ha := l.act E κ hk (l.q0 E) (l.w087246 E) l.aut
    have hc := l.con E κ hk (l.q0 E) (l.w087246 E)
    have b : Base E κ := ⟨hk, l.q0 E, l.w087246 E, l.aut, ha, hc, l.hat E κ hk (l.q0 E) l.aut hc,
      l.om E κ hk (l.q0 E), l.ht E κ hk (l.q0 E) (l.w087246 E) ha, l.w583709 E (l.w087246 E)⟩
    have hres := l.res E κ b (l.w776065 E (l.q0 E))
    have hax := l.w273546 E κ b hres
    have hwz := l.wz E κ b hax
    have w304552 := l.w066881 E κ b
    have w418967 := l.red E (l.q0 E)
    have w128653 := l.w969214 E κ b (l.w597132 E κ b (l.w884570 E κ b w304552 hwz (l.w670587 E κ b l.w944269))) (l.fin E κ b hres)
    exact l.w802905 E κ b (l.g1 E κ b w418967 (l.t2 E κ b)) (l.w484959 E κ b (l.t2 E κ b) (l.w823203 E κ b) (l.w450000 E κ b
      (w671986 E (l.m1 E κ b) (l.w915672 E κ b (l.w882408 E κ b) l.w938647 (l.c1 E) (l.c2 E κ b hax))
        (l.w905775 E κ b w304552 hwz) (l.e1 E κ b w304552 (l.p1 E κ b) (l.w734003 E κ b l.w902681 (l.w042049 E κ b w418967))
          (l.w868376 E κ b) w128653) (l.w247127 E κ b) (l.e2 E κ b (l.w187560 E κ b l.w579066 (l.w668337 E κ b hres))) h)))
  exact ⟨l.w939410 hO, l.opt (l.w939410 hO), l.ex⟩

end

end w810099
