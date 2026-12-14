import Mathlib
import P.M70059
import P.M44476
import P.M62595
import P.M11457

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w598703

open Filter NumberField IsDedekindDomain w211692.Z w099071 w733392

noncomputable section

def w544947 {F ι : Type} [Field F] [Fintype ι] (a : ι → ℤ) (x : ι → F) : F := ∏ i, x i ^ a i

theorem w853020 {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : v454453 a x = w544947 a x := rfl

def w857491 {F ι κ : Type} [Field F] [Fintype ι] (b : κ → ι → ℤ) (x : ι → F) : κ → F := fun l => w544947 (b l) x

def w070671 {F ι : Type} [Field F] (x : ι → F) : Prop := ∀ i, x i ≠ 0

def w156585 {F ι : Type} [Field F] [Fintype ι] (x : ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | w544947 a x = 1}

def w404307 (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∃ c : C, algebraMap C F c = w544947 a x}

def w420949 {F ι : Type} [Field F] [Fintype ι] (x : ℕ → ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, w544947 a (x m) = 1}

def w102096 (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ℕ → ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = w544947 a (x m)}

abbrev w758239 {ι : Type} (L : Submodule ℤ (ι → ℤ)) : ℕ := Module.finrank ℤ L

def w689222 (C : Type) [Field C] {ι : Type} (L : Submodule ℤ (ι → ℤ)) : Submodule C (ι → C) :=
  Submodule.span C ((fun (a : ι → ℤ) (i : ι) => ((a i : ℤ) : C)) '' (L : Set (ι → ℤ)))

def w627172 (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ι → F) : ℕ :=
  (w211692.v857391 C (Set.range x)).toNat

def v512875 {F ι : Type} (x : ℕ → ι → F) : ι → w211692.Z.v895175 F := fun i => Germ.ofFun fun m => x m i

instance w667239 (F : Type) [Field F] [CharZero F] : CharZero (w211692.Z.v895175 F) :=
  charZero_of_injective_ringHom
    (RingHom.injective ((Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F) : F →+* w211692.Z.v895175 F))

abbrev w411358 (C F : Type) [Field C] [Field F] [Algebra C F] : Algebra (w211692.Z.v895175 C) (w211692.Z.v895175 F) :=
  (w812202 (algebraMap C F)).toAlgebra

def w726142 (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ℕ → ι → F) : ℕ :=
  letI := w411358 C F
  w627172 (w211692.Z.v895175 C) (v512875 x)

def w886667 {F ι : Type} [Field F] [Fintype ι] (x : ι → F) (L : ℕ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ (L : ℤ)) → (∀ a ∈ w156585 x, a ⬝ᵥ e = 0) → e = 0

def v568159 {F ι : Type} [Field F] [CharZero F] [Fintype ι] (x : ι → F) : ℝ := ∑ i, v818239 (x i)

abbrev w915440 : Type := w340002 ≃ₐ[ℚ] w340002

def w391106 {F ι : Type} [Field F] [Algebra ℚ F] (σ : F ≃ₐ[ℚ] F) (x : ι → F) : ι → F := fun i => σ (x i)

def v201174 {F ι : Type} [Field F] [Algebra ℚ F] (x : ι → F) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))

def w220291 {n : ℕ} (x : ℕ → Fin n → w340002) (m : ℕ) : ℕ := v201174 (x m) + 2

def w847755 (n : ℕ) : Prop :=
  ∀ x : ℕ → Fin n → w340002, (∀ m, w070671 (x m)) → w420949 x = ⊥ → ∀ᶠ m in hyp, w758239 (w156585 (x m)) ≤ w627172 ℚ (v512875 x)

def w751665 {n : ℕ} (x : ℕ → Fin n → w340002) : Prop :=
  ∀ (k : ℕ) (b : Fin k → Fin n → ℤ), k < n → LinearIndependent ℤ b →
    ∀ᶠ m in hyp, w627172 ℚ (v512875 x) + k <
      w627172 ℚ (v512875 fun m => w857491 b (x m)) + w758239 (Submodule.span ℤ (Set.range b) ⊔ w156585 (x m))

def w971503 : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [Algebra C F] [Fintype ι],
    (∀ x : ι → F, w070671 x → ∀ a b : ι → ℤ, w544947 (a + b) x = w544947 a x * w544947 b x ∧ w544947 a x ≠ 0 ∧
      (∀ r : ℤ, w544947 (r • a) x = w544947 a x ^ r) ∧ (a ∈ w156585 x ↔ w544947 a x = 1) ∧
      (a ∈ w404307 C x ↔ ∃ c : C, algebraMap C F c = w544947 a x)) ∧
    ∀ x : ℕ → ι → F, (∀ m, w070671 (x m)) →
      (∀ a, a ∈ w420949 x ↔ ∀ᶠ m in hyp, w544947 a (x m) = 1) ∧
      (∀ a, a ∈ w102096 C x ↔ ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = w544947 a (x m)) ∧
      (∀ᶠ m in hyp, w420949 x ≤ w156585 (x m)) ∧ (∀ᶠ m in hyp, w102096 C x ≤ w404307 C (x m)) ∧
      w070671 (v512875 x) ∧ ∀ a, w544947 a (v512875 x) = Germ.ofFun fun m => w544947 a (x m)

def w643057 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule ℤ (ι → ℤ)),
    w758239 (B ⊔ L) + w758239 (B ⊓ L) = w758239 B + w758239 L ∧
    (∃ b : Fin (w758239 B) → ι → ℤ, LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = B) ∧
    (∃ J : Finset ι, J.card + w758239 B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ w758239 B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → ℤ, (r : ℤ) • a ∈ B) ∧
    (∀ q : ℤ, q ≠ 0 → (∀ a ∈ L, q • a ∈ B) → w758239 L ≤ w758239 B) ∧
    ∀ (κ : Type) [Fintype κ] (a : κ → ι → ℤ),
      (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      ∃ T : Finset κ, w758239 (B ⊔ L) ≤ T.card + w758239 B ∧ ∀ (C : Type) [Field C] [CharZero C] (lam : κ → C),
        (∑ l ∈ T, lam l • fun i => ((a l i : ℤ) : C)) ∈ w689222 C B → ∀ l ∈ T, lam l = 0

def w101995 : Prop :=
  ∀ (α : Type) (O : ℕ → Set α) (P : ℕ → ℕ → α → Prop), (∀ m, (O m).Nonempty) →
    (∀ s : ℕ → α, (∀ m, s m ∈ O m) → ∃ t, ∀ᶠ m in hyp, P t m (s m)) →
      ∃ t0, ∀ᶠ m in hyp, ∀ s ∈ O m, ∃ t ≤ t0, P t m s

def w529457 : Prop :=
  (∀ (C E E' ι : Type) [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E'] [Fintype ι]
    (x : ι → E) (y : ι → E'),
    (∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) → w627172 C y ≤ w627172 C x) ∧
  (∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι] [Fintype κ]
    (x : ι → E) (y : ι → E') (b : κ → ι → ℤ), w070671 x → w070671 y →
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      w627172 ℚ (w857491 b x) = w627172 ℚ (w857491 b y) ∧ w627172 ℚ x = w627172 ℚ y) ∧
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, w857491 b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      w627172 C (Sum.elim p y) + w627172 ℚ (w857491 b y) ≤ w627172 C p + w627172 ℚ y) ∧
  ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = w627172 C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i)

def w553107 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F],
    (∀ u v : F, 0 ≤ v818239 u ∧ v818239 (u * v) ≤ v818239 u + v818239 v ∧ v818239 (u / v) ≤ v818239 u + v818239 v ∧
      v818239 (u - 1) ≤ v818239 u + 1 ∧ ∀ r : ℤ, v818239 (u ^ r) = |(r : ℝ)| * v818239 u) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (G : MvPolynomial ι ℤ),
      v818239 (MvPolynomial.aeval y G) ≤ G.totalDegree * v568159 y + w733392.G.w061632 G) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (a : ι → ℤ) (T : ℝ), (∀ i, |(a i : ℝ)| ≤ T) →
      v818239 (w544947 a y) ≤ T * v568159 y) ∧
    ∀ (n : ℕ) (y : Fin n → F) (a : Fin n → ℤ) (H : ℝ) (Q : ℕ), w070671 y → (∀ i, v818239 (y i) ≤ H) → a ≠ 0 →
      w544947 a y = 1 → 1 ≤ Q →
      (∃ b : Fin n → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ n) ∧ (∀ j, a j = 0 → b j = 0) ∧
        v818239 (w544947 b y) ≤ n * H / Q) ∧
      (50 * (n : ℝ) * H * (v201174 y : ℝ) ^ 3 < Q → ∃ c : Fin n → ℤ, c ≠ 0 ∧ w544947 c y = 1 ∧
        (∀ j, |c j| ≤ 2 * (v201174 y : ℤ) ^ 2 * (Q : ℤ) ^ n) ∧ ∀ j, a j = 0 → c j = 0)

def w399263 : Prop :=
  ∀ (n : ℕ) (L : Submodule ℤ (Fin n → ℤ)) (T : ℕ), 1 ≤ T →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ ∀ j, |b j| ≤ (T : ℤ)) →
    (∃ b : Fin n → Fin n → ℤ, (∀ l, b l ∈ L) ∧ (∀ l j, |b l j| ≤ (T : ℤ)) ∧
      ∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) ∧
    (w758239 L < n → ∃ e : Fin n → ℤ, e ≠ 0 ∧ (∀ j, |e j| ≤ (T : ℤ) ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

def w442963 : Prop :=
  ∀ (n : ℕ) (x : Fin n → w340002), (Set.range fun σ : w915440 => w391106 σ x).Finite ∧
    (Set.range fun σ : w915440 => w391106 σ x).ncard = v201174 x ∧ 1 ≤ v201174 x ∧
    ∀ σ : w915440, w156585 (w391106 σ x) = w156585 x ∧ v201174 (w391106 σ x) = v201174 x ∧ (∀ i, v818239 (w391106 σ x i) = v818239 (x i)) ∧
      ∀ a, w544947 a (w391106 σ x) = σ (w544947 a x)

def w745613 : Prop :=
  ∀ (C F κ : Type) [Field C] [Field F] [CharZero C] [Algebra C F] (y : κ → F),
    AlgebraicIndependent C y → ∀ v : κ → F, ∃ δ : Derivation C F F, ∀ k, δ (y k) = v k

def w411425 : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ι → F) (γ : ι → C) (w : F), w070671 η →
    (∀ δ : Derivation C F F, δ w = ∑ i, γ i • (δ (η i) / η i)) → γ ∈ w689222 C (w404307 C η)

def w092639 : Prop :=
  ∀ (C F ι L Z : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    [Fintype L] [Fintype Z] (Δ : Set (Derivation C F F)) (η : ι → F) (c : L → ι → C) (w : L → F)
    (D : Z → Derivation C F F) (w899098 : Z → ι), w070671 η →
    (∀ f : F, (∀ δ ∈ Δ, δ f = 0) → ∃ a : C, algebraMap C F a = f) →
    (∀ lam : L → C, (∑ l, lam l • c l) ∈ w689222 C (w404307 C η) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, c l i • (δ (η i) / η i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (η (w899098 k')) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ w627172 C (Sum.elim η w)

def w166946 : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ℕ → ι → F), (∀ m, w070671 (η m)) →
      ∀ᶠ m in hyp, w758239 (w404307 C (η m)) + w627172 C (η m) ≤ w758239 (w102096 C η) + w726142 C η

def w828004 : Prop := w971503 → w529457 → w745613 → w411425
def w951883 : Prop := w529457 → w411425 → w092639
def w183624 : Prop := w971503 → w643057 → w529457 → w745613 → w092639 → w166946

def w839332 {n : ℕ} (x : ℕ → Fin n → w340002) : Prop := 0 < n ∧ (∀ m, w070671 (x m)) ∧ w420949 x = ⊥ ∧ w751665 x

def w064955 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → w340002), (∀ k < n, w847755 k) → (∀ m, w070671 (x m)) → w420949 x = ⊥ →
    (∀ᶠ m in hyp, w627172 ℚ (v512875 x) < w758239 (w156585 (x m))) → w839332 x

def v773960 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → w340002), w839332 x → (∀ σ : ℕ → w915440, w839332 fun m => w391106 (σ m) (x m)) ∧
    ∀ L : ℕ, ∀ᶠ m in hyp, w886667 (x m) L

def w654583 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → w340002), w839332 x → ∀ B : Submodule ℤ (Fin n → ℤ), w758239 B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin k) ℤ), (∀ l, b l ∈ B) ∧ (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (w857491 b (x m)) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (w857491 b (x m)) (g i) * w544947 (α i) (x m) = 0

def w114365 : Prop := w971503 → w643057 → w064955
def w780959 : Prop := w971503 → w643057 → w529457 → w442963 → v773960
def w602209 : Prop := w971503 → w643057 → w529457 → w654583

abbrev w857780 : Type := FractionRing (PowerSeries ℂ)

def w059261 {ι : Type} (f : ι → PowerSeries ℂ) : ι → w857780 := fun i => algebraMap (PowerSeries ℂ) w857780 (f i)

def w388641 {k c : ℕ} (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) : Prop :=
  (∀ j, PowerSeries.derivative (R := ℂ) (η j) = PowerSeries.derivative (R := ℂ) (W j) * η j) ∧
    (∃ j, PowerSeries.derivative (R := ℂ) (W j) ≠ 0) ∧
    ∀ l l', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      MvPolynomial.aeval ![∑ j, a l j • W j, ∑ j, a l' j • W j] H = 0

def v739701 : Prop :=
  ∀ (k c : ℕ) (pr : Fin 0 → Fin 0 × Fin 0) (w413139 : Finset (MvPolynomial (w211692.w026710.w533961 0 k) ℂ))
    (a : Fin c → Fin k → ℤ) (p : w211692.w026710.w533961 0 k → ℂ), w211692.w026710.w177288 pr w413139 a p →
      ∃ η W : Fin k → PowerSeries ℂ, w388641 a η W ∧
        (∀ j, PowerSeries.constantCoeff (η j) = w211692.F.w221971 (p (Sum.inr j))) ∧
        ∀ G ∈ w413139, MvPolynomial.aeval (Sum.elim Fin.elim0 η) G = 0

def w207510 {k : ℕ} (L : Submodule ℤ (Fin k → ℤ)) (y : Fin k → ℂ) (η : Fin k → w857780) : Prop :=
  w758239 (w404307 ℂ η) < k ∧ w758239 (w404307 ℂ η ⊔ L) ≤ w758239 (w404307 ℂ η) + w627172 ℂ η ∧
    ∀ b ∈ w404307 ℂ η, w544947 b η = algebraMap ℂ w857780 (w544947 b y)

def w171972 : Prop :=
  ∀ (k c : ℕ) (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) (L : Submodule ℤ (Fin k → ℤ)),
    w388641 a η W → (∀ j, PowerSeries.constantCoeff (η j) ≠ 0) →
    (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      w207510 L (fun j => PowerSeries.constantCoeff (η j)) (w059261 η)

def w209264 {n : ℕ} (x : ℕ → Fin n → w340002) : Prop :=
  ∃ (σ : ℕ → w915440) (η : ℕ → Fin n → w857780), (∀ m, w070671 (η m)) ∧
    (∀ G : MvPolynomial (Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (η m) G = 0) ∧
    ∀ᶠ m in hyp, w207510 (w156585 (x m)) (fun j => ((w391106 (σ m) (x m) j : w340002) : ℂ)) (η m)

def w534748 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → w340002), w839332 x → (∃ j : ℕ, ∀ᶠ m in hyp, v568159 (x m) ≤ (w220291 x m : ℝ) ^ j) → w209264 x

def w790561 : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → w340002), w839332 x → w209264 x → False

def w518454 : Prop := w971503 → w643057 → w529457 → w092639 → w171972
def w531729 : Prop := w971503 → w553107 → w399263 → w442963 → v739701 → w171972 → w211692.w026710.w024267 → w534748
def w164152 : Prop := w971503 → w643057 → w529457 → w442963 → w166946 → w790561

def w558669 (F : Type) [Field F] [NumberField F] {ι : Type} (y : ι → F) (θ : ℝ) : Prop :=
  ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, ∃ i, v.valuation F (y i) ≠ 1) →
    ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * θ

def w907044 {F : Type} [Field F] [CharZero F] {n : ℕ} (u : Fin n → F) (θ : ℝ) : Prop :=
  ∀ σ : F ≃ₐ[ℚ] F, w391106 σ u ≠ u → ∃ b : Fin n → ℤ, w544947 b (w391106 σ u / u) ≠ 1 ∧ v818239 (w544947 b (w391106 σ u / u)) ≤ θ

def w047994 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (n Q : ℕ) (u : Fin n → F), w070671 u → 1 ≤ Q →
    w886667 u (Q ^ (n * n)) → w907044 u (2 * n * v568159 u / Q)

def w260135 : Prop :=
  ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (y : ι → F), w070671 y →
    w558669 F y (2 * v568159 y) ∧ (∀ L : ℕ, 1 ≤ L → w886667 y L → w558669 F y (2 * v568159 y / L)) ∧
    0 ≤ w201619 F y ∧ 0 ≤ w280798 F ∧
    (∀ (κ : Type) [Fintype κ] (f : κ → ι), w201619 F (y ∘ f) ≤ w201619 F y) ∧
    ∀ (κ κ' : Type) (z : κ → F) (z' : κ' → F) (θ θ' : ℝ), w558669 F z θ → w558669 F z' θ' →
      (∀ v : HeightOneSpectrum (𝓞 F), (∀ i, v.valuation F (z i) = 1) → (∀ i, v.valuation F (z' i) = 1) →
        ∀ i, v.valuation F (y i) = 1) → w201619 F y ≤ θ + θ'

def up {w131897 : Type} [Field w131897] [Algebra ℚ w131897] {F : IntermediateField ℚ w131897} {n : ℕ} (u : Fin n → F) :
    Fin n → w131897 := fun i => (u i : w131897)

def w645496 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [NumberField w131897] [IsGalois ℚ w131897] (F : IntermediateField ℚ w131897) (n μ : ℕ)
    (u : Fin n → F) (θ : ℝ) (H : Subgroup (w131897 ≃ₐ[ℚ] w131897)), w070671 u → 0 ≤ θ → w558669 F u θ → w907044 (up u) θ →
    F.fixingSubgroup ≤ H → ((fun σ => w391106 σ (up u)) '' (H : Set (w131897 ≃ₐ[ℚ] w131897))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, ∃ w : HeightOneSpectrum (𝓞 w131897), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (w131897 ≃ₐ[ℚ] w131897) w.asIdeal ∧ w391106 σ (up u) ≠ up u) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def w239012 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [NumberField w131897] [IsGalois ℚ w131897] (F : IntermediateField ℚ w131897) (n D : ℕ)
    (u : Fin n → F) (θ : ℝ), w070671 u → 0 ≤ θ → w558669 F u θ → w907044 (up u) θ → Module.finrank ℚ F ≤ D →
    ∀ Ps : Finset ℕ, (∀ p ∈ Ps, p.Prime ∧ ∃ w : HeightOneSpectrum (𝓞 w131897), (p : 𝓞 w131897) ∈ w.asIdeal ∧
        ∃ σ ∈ Ideal.inertia (w131897 ≃ₐ[ℚ] w131897) w.asIdeal, w391106 σ (up u) ≠ up u) →
      ∑ p ∈ Ps, Real.log p ≤ 3 * (D : ℝ) ^ 3 * (θ + 1)

def w210908 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [NumberField w131897] [IsGalois ℚ w131897] (K : IntermediateField ℚ w131897) (n μ : ℕ)
    (s : Fin n → K) (θ : ℝ) (H : Subgroup (w131897 ≃ₐ[ℚ] w131897)) (Ps : Finset ℕ), w070671 s → 0 ≤ θ → w558669 K s θ →
    w907044 (up s) θ → IntermediateField.adjoin ℚ (Set.range (up s)) = K → K.fixingSubgroup ≤ H →
    ((fun σ => w391106 σ (up s)) '' (H : Set (w131897 ≃ₐ[ℚ] w131897))).ncard ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 w131897),
      (p : 𝓞 w131897) ∈ w.asIdeal → Ideal.inertia (w131897 ≃ₐ[ℚ] w131897) w.asIdeal ≤ H) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      w280798 K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      w280798 K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def v050344 {n : ℕ} (s u : Fin n → w340002) (Y : ℝ) : Set w915440 :=
  {σ | (∀ (τ : w915440) (i : Fin n), σ (τ (u i)) = τ (u i)) ∧ ∀ τ τ' : w915440,
    (∀ k, v818239 (τ (s k) / τ' (s k)) ≤ Y) → ∀ l, σ (τ (s l) / τ' (s l)) = τ (s l) / τ' (s l)}

def w038703 {n : ℕ} (s u : Fin n → w340002) (Y : ℝ) : Set (Fin n → w340002) := (fun σ => w391106 σ s) '' v050344 s u Y

def w870640 {n : ℕ} (s : Fin n → w340002) (μ : ℕ) (w926895 E θ : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* w340002) (s' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (s' i) = s i) ∧ Module.finrank ℚ K = v201174 s ∧
      Module.finrank K1 K ≤ μ ∧ w280798 K1 ≤ w926895 ∧ w280798 K ≤ E ∧ w558669 K s' θ

def w881752 : Prop :=
  ∀ (n μ w413276 w565278 : ℕ) (s : Fin n → w340002) (A : Fin n → Fin n → ℤ) (Y : ℝ), 0 < n → w070671 s → 1 ≤ w413276 → 1 ≤ w565278 →
    0 ≤ Y → w886667 s (w413276 ^ (n * n)) → w886667 (w857491 A s) (w565278 ^ (n * n)) → (w038703 s (w857491 A s) Y).ncard ≤ μ →
      w870640 s μ (10 * n * (v201174 s : ℝ) ^ 9 * (Y + 2 * n * v568159 (w857491 A s) / w565278 + 1))
        (10 * n * (v201174 s : ℝ) ^ 9 * (Y + 2 * n * v568159 (w857491 A s) / w565278 + 1) +
          μ * (2 * n * v568159 s / w413276 + 2 * (μ : ℝ) ^ 2 * (2 * n * v568159 s / w413276 + 1))) (2 * n * v568159 s / w413276)

def Proj {n : ℕ} (x : ℕ → Fin n → w340002) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) : Prop :=
  ∃ w271445 : ℕ, ∀ᶠ m in hyp, (∀ l i, |A m l i| ≤ (X m : ℤ) ^ w271445) ∧
    ∃ q : ℤ, q ≠ 0 ∧ ∀ a ∈ w156585 (x m), ∑ l, a l • A m l = q • a

def w413376 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → w340002) (X : ℕ → ℕ), (∀ m, w070671 (x m)) → (∀ m, 2 ≤ X m) →
    ∃ A : ℕ → Fin n → Fin n → ℤ, Proj x X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, w886667 (w857491 (A m) (x m)) (X m ^ j)

def w371761 : Prop := w971503 → w643057 → w553107 → w399263 → w047994
def w750813 : Prop := w971503 → w260135
def w366239 : Prop := w971503 → w553107 → w260135 → w645496
def w119699 : Prop := w645496 → w239012
def w852235 : Prop := w645496 → w210908
def w243497 : Prop := w971503 → w553107 → w442963 → w047994 → w260135 → w239012 → w210908 → w881752
def w055273 : Prop := w971503 → w413376

def w320145 {I : Type} (m : Polynomial (MvPolynomial I ℤ)) (δ : ℕ) : Prop :=
  m.natDegree ≤ δ ∧ ∀ i, w733392.G.w632472 (m.coeff i) δ

def w634623 {I F : Type} [Field F] (t : I → F) (u : F) (m : Polynomial (MvPolynomial I ℤ)) : F :=
  Polynomial.eval₂ (MvPolynomial.aeval t : MvPolynomial I ℤ →ₐ[ℤ] F).toRingHom u m

def w588463 : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (I F : Type) [Field F] (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I ℤ)) (G : MvPolynomial ι ℤ) (δ : ℕ), 2 ≤ δ →
    (∀ j, 1 ≤ (m j).natDegree ∧ w320145 (m j) δ ∧ w634623 t (η j) (m j) = 0) → w733392.G.w632472 G δ →
      ∃ R : Polynomial (MvPolynomial I ℤ), R ≠ 0 ∧ w320145 R (δ ^ c) ∧ w634623 t (MvPolynomial.aeval η G) R = 0

def w678882 : Prop :=
  ∀ (A B L : Type) [CommRing A] [CommRing B] [IsDomain B] [Field L] [IsAlgClosed L] [Algebra A B]
    [Algebra.IsIntegral A B], Function.Injective (algebraMap A B) →
      ∀ φ : A →+* L, ∃ ψ : B →+* L, ∀ a, ψ (algebraMap A B a) = φ a

def w355143 : Prop :=
  ∀ (I ι : Type) [Fintype ι] (t z : I → ℂ) (y : ι → ℂ) (m : ι → Polynomial (MvPolynomial I ℤ)),
    AlgebraicIndependent ℚ t → (∀ j, MvPolynomial.aeval z (m j).leadingCoeff ≠ 0 ∧ w634623 z (y j) (m j) = 0) →
      ∃ η : ι → ℂ, (∀ j, w634623 t (η j) (m j) = 0) ∧ ∀ G : MvPolynomial (I ⊕ ι) ℤ,
        MvPolynomial.aeval (Sum.elim t η) G = 0 → MvPolynomial.aeval (Sum.elim z y) G = 0

def w886707 : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℤ, w733392.G.w632472 G (X m ^ j) →
      (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G) → v818239 (MvPolynomial.aeval (y m) G) ≤ (X m : ℝ) ^ j')

def w211892 : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → w340002) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m, w070671 (y m)) →
    ∃ η : ℕ → ι → ℂ, (∀ m, w070671 (η m)) ∧
      (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval (v512875 η) G = 0 ↔ MvPolynomial.aeval (v512875 y) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → ℤ, (∀ i, |a i| ≤ (X m : ℤ) ^ j) →
        (w544947 a (y m) = 1 → w544947 a (η m) = 1) ∧ (a ∈ w404307 w340002 (η m) → v818239 (w544947 a (y m)) ≤ (X m : ℝ) ^ j')

def w683382 {k n : ℕ} (i : Fin k) (L : Submodule ℤ (Fin k × Fin n → ℤ)) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ {a | ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)}

def w141886 : Prop :=
  ∀ k n : ℕ, (∀ L : Submodule ℤ (Fin k × Fin n → ℤ), w758239 L = ∑ i, w758239 (w683382 i L) ∧ ∀ i a, a ∈ w683382 i L ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
    ∀ (C E : Type) [Field C] [Field E] [Algebra C E] (y : Fin k × Fin n → E) (e : Fin k → ℕ),
      (∀ i, w627172 C (Sum.elim (fun p : {p : Fin k × Fin n // p.1 < i} => y p) fun l => y (i, l)) ≤
        w627172 C (fun p : {p : Fin k × Fin n // p.1 < i} => y p) + e i) → w627172 C y ≤ ∑ i, e i

def w889690 {n : ℕ} (X : ℕ → ℕ) (s : ℕ → ℕ → Fin n → w340002) (i : ℕ) (r : ℕ) (φ : Fin n → Fin i → Fin n → ℤ)
    (j m : ℕ) (s' : Fin n → w340002) : Prop :=
  0 < r ∧ ∀ l, v818239 (s' l ^ r / ∏ k : Fin i, w544947 (φ l k) (s k m)) ≤ (X m : ℝ) ^ j

def w506625 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → w340002) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) (σ : ℕ → ℕ → w915440), w839332 x →
    (∀ m, 2 ≤ X m) → Proj x X A → (∀ k m, w857491 (A m) (w391106 (σ k m) (x m)) = w857491 (A m) (x m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        w889690 X (fun k m => w391106 (σ k m) (x m)) i r φ j m (w391106 (σ i m) (x m))

def w269864 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → w340002) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), w839332 x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : w915440 → Fin (t0 + 1), ∀ σ τ : w915440,
      w857491 (A m) (w391106 σ (x m)) = w857491 (A m) (x m) → w857491 (A m) (w391106 τ (x m)) = w857491 (A m) (x m) → cl σ = cl τ →
        ∀ l, v818239 (σ (x m l) / τ (x m l)) ≤ (X m : ℝ) ^ j

def w406518 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → w340002) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), w839332 x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (w038703 (x m) (w857491 (A m) (x m)) ((X m : ℝ) ^ j)).ncard ≤ μ

def w085967 : Prop := w678882 → w355143
def w172695 : Prop := w588463 → w355143 → w886707
def w355661 : Prop := w971503 → w886707 → w211892
def w681541 : Prop := w971503 → w643057 → w529457 → w442963 → w166946 → v773960 → w211892 → w141886 → w506625
def w895385 : Prop := w971503 → w101995 → w553107 → w506625 → w269864
def w031676 : Prop := w971503 → w643057 → w442963 → w654583 → w269864 → w406518

def w885911 {n : ℕ} (x : ℕ → Fin n → w340002) : Prop := ∀ j : ℕ, ∀ᶠ m in hyp, (w220291 x m : ℝ) ^ j < v568159 (x m)

def v820467 {n : ℕ} (x : ℕ → Fin n → w340002) : Prop :=
  ∃ μ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    w870640 (x m) μ (v568159 (x m) / (w220291 x m : ℝ) ^ j) (ε * v568159 (x m)) (ε * v568159 (x m))

def w926895 : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → w340002), w839332 x → w885911 x → v820467 x
def v297605 : Prop := w012384 → ∀ (n : ℕ) (x : ℕ → Fin n → w340002), w839332 x → w885911 x → v820467 x → False
def w659979 : Prop := w553107 → w442963 → v773960 → w881752 → w413376 → w406518 → w926895
def w762534 : Prop := w971503 → w643057 → w553107 → w442963 → w654583 → w260135 → v297605

theorem w671986 (m1 : w064955) (w915672 : w534748) (w905775 : w790561) (e1 : w926895) (e2 : v297605) (h : w012384) (n : ℕ) : w847755 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx h0
    by_contra hc
    have hb : w839332 x := m1 n x ih hx h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, v568159 (x m) ≤ (w220291 x m : ℝ) ^ j
    · exact w905775 n x hb (w915672 n x hb hs)
    · have hl : w885911 x := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h n x hb hl (e1 n x hb hl)

def w845598 : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ℕ → ι → w340002), (∀ m, w070671 (x m)) →
    ∀ᶠ m in hyp, w758239 (w156585 (x m)) ≤ w758239 (w420949 x) + w627172 ℚ (v512875 x)

def w074002 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → ℂ) (t : κ → ℂ) (f : MvPolynomial (ι ⊕ κ) ℤ),
    AlgebraicIndependent ℚ t → MvPolynomial.aeval (Sum.elim x t) f ≠ 0 →
      ∃ (z : ι ⊕ κ → w340002) (r : ℕ), 0 < r ∧ (∀ k, z (Sum.inr k) ^ r = 1) ∧ MvPolynomial.aeval z f ≠ 0 ∧
        ∀ G : MvPolynomial (ι ⊕ κ) ℤ, MvPolynomial.aeval (Sum.elim x t) G = 0 → MvPolynomial.aeval z G = 0

def w561525 : Prop :=
  ∀ (E ι κ : Type) [Field E] [CharZero E] [Fintype ι] [Fintype κ] (x : ι → E) (T : κ → E), w070671 x →
    AlgebraicIndependent ℚ T → ∃ k : ℕ, ∀ (a : ι → ℤ) (c : κ → ℤ),
      w544947 a x * w544947 c (fun i => T i + (k : E)) = 1 → c = 0

def w519824 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ℕ → ι → ℂ) (T : ℕ → κ → ℂ), (∀ m, w070671 (x m)) →
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      w758239 (w156585 (x m)) + Fintype.card κ ≤ w758239 (w420949 x) + w627172 ℚ (Sum.elim (v512875 x) (v512875 T))

def w254642 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), v261831 p → ∃ S : Finset (Fin n → ℤ),
    (∀ a ∈ S, ∃ x ∈ w978905 p, v454453 a x ≠ 1) ∧ ∀ q, v261831 q → p ≤ q → w316019 q < w316019 p →
      ∃ a ∈ S, ∀ x ∈ w978905 q, v454453 a x = 1

def w643645 : Prop := w971503 → w643057 → w529457 → (∀ n, w847755 n) → w845598
def w151798 : Prop := w529457 → w678882 → w074002
def w031042 : Prop := w971503 → w561525
def w131416 : Prop := w971503 → w643057 → w529457 → w074002 → w561525 → w845598 → w519824
def w234736 : Prop := w971503 → w643057 → w529457 → w519824 → w254642
def w908462 : Prop := w971503 → (w012384 → w254642) → w413159
def w092927 : Prop := w413159 → w797695
def w516259 : Prop := w971503 → w643057 → (w012384 → w254642) → w894341
def w590407 : Prop := w260135 → w471585 ∧ w240827

theorem w846923 (w747348 : w971503) (w583709 : w643057) (w462446 : w101995) (w810668 : w529457) (w623347 : w553107) (w355749 : w399263) (w331617 : w442963) (ext : w745613)
    (res : w828004) (w273546 : w951883) (wz : w183624) (m1 : w114365) (w066881 : w780959) (w894543 : w602209) (c1 : v739701) (c2 : w518454)
    (w915672 : w531729) (w905775 : w164152) (w880723 : w211692.w026710.w024267) (p1 : w371761) (p2 : w750813) (w042049 : w366239) (w182631 : w119699)
    (w682313 : w852235) (w734003 : w243497) (w868376 : w055273) (r1 : w588463) (r2 : w678882) (w080042 : w085967) (w773159 : w172695) (w670587 : w355661)
    (w126696 : w141886) (w884570 : w681541) (w597132 : w895385) (w969214 : w031676) (e1 : w659979) (e2 : w762534) (w450000 : w643645) (t2 : w151798)
    (w823203 : w031042) (w484959 : w131416) (w802905 : w234736) (w939410 : w908462) (opt : w092927) (w107176 : w516259) (rel : w590407) :
    w894341 ∧ w413159 ∧ w797695 ∧ w471585 ∧ w240827 := by
  have w611673 := w273546 w810668 (res w747348 w810668 ext)
  have w067157 := wz w747348 w583709 w810668 ext w611673
  have hM2 := w066881 w747348 w583709 w810668 w331617
  have hM3 := w894543 w747348 w583709 w810668
  have hP2 := p2 w747348
  have w169846 := w042049 w747348 w623347 hP2
  have w276036 := w734003 w747348 w623347 w331617 (p1 w747348 w583709 w623347 w355749) hP2 (w182631 w169846) (w682313 w169846)
  have w999325 := w969214 w747348 w583709 w331617 hM3 (w597132 w747348 w462446 w623347 (w884570 w747348 w583709 w810668 w331617 w067157 hM2 (w670587 w747348 (w773159 r1 (w080042 r2))) w126696))
  have hO : w012384 → w254642 := fun h => w802905 w747348 w583709 w810668 (w484959 w747348 w583709 w810668 (t2 w810668 r2) (w823203 w747348) (w450000 w747348 w583709 w810668
    (w671986 (m1 w747348 w583709) (w915672 w747348 w623347 w355749 w331617 c1 (c2 w747348 w583709 w810668 w611673) w880723) (w905775 w747348 w583709 w810668 w331617 w067157)
      (e1 w623347 w331617 hM2 w276036 (w868376 w747348) w999325) (e2 w747348 w583709 w623347 w331617 hM3 hP2) h)))
  exact ⟨w107176 w747348 w583709 hO, w939410 w747348 hO, opt (w939410 w747348 hO), rel hP2⟩

end

end w598703
