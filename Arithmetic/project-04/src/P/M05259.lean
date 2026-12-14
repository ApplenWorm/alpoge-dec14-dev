import P.M65803
import P.M91589
import P.M48040

noncomputable section

open Set Module w439130.V.w052580

namespace w439130.w705092.Cone
open v746865
open w772194 (v506607 w142498 w685947)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k K n) in
abbrev w712604 : Type := v420879 k (![0, 1] : Fin (0 + 2) → K) n

def v056680.w260623 (P : v056680 K) (S : Set K) (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len) : Prop :=
  (∀ i, P.w i (l i) ≠ 0 ∧ ∀ j, P.w i j / P.w i (l i) ∈ S) ∧ (P.w 4 (l 4) ∈ S ∨ (P.w 4 (l 4))⁻¹ ∈ S) ∧
    P.w 3 (l 3) / P.w 2 (l 2) / ∏ i, z i ^ a i ∈ S ∧ (∏ i, z i ^ a i) / (P.w 3 (l 3) / P.w 2 (l 2)) ∈ S

def w538774 (A : w712604 k K n) (c : ℕ) (ω : Fin A.N → K) : Prop :=
  ∀ b, ω b ≠ 0 ∧ ∀ b', (A.σ b / A.σ b') ^ c * (ω b / ω b') ∈ A.ring b'

def w569275 (A : w712604 k K n) (a : Fin A.N → Fin n → ℕ) (b : Fin A.N) : K := A.w907786 b / v516291 (a b) (A.z b)

def w801208 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : v056680 K),
  Nonempty (v827334 k K) → w502629 k K n → (∀ i, ∃ l, P.w i l ≠ 0) → (∀ l, w685947 k (P.w 2) (P.w 3 l)) →
  ∃ Y : v827334 k K, ∀ b, Algebra.FormallySmooth k (Y.w667821 b) ∧ ∀ q : PrimeSpectrum (Y.w667821 b), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len), w806482 k ![0, 1] (w730142 (Y.w667821 b) q) z 0 ∧
      P.w260623 (w730142 (Y.w667821 b) q) z a l

def w493140 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : v056680 K),
  Nonempty (v827334 k K) → w502629 k K n → (∀ i, ∃ l, P.w i l ≠ 0) → (∀ l, w685947 k (P.w 2) (P.w 3 l)) →
    ∃ (A : w712604 k K n) (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len),
      ∀ b, P.w260623 (A.ring b) (A.z b) (a b) (l b)

def w376658 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : v056680 K)
  (A : w712604 k K n) (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len),
  (∀ b, P.w260623 (A.ring b) (A.z b) (a b) (l b)) → ∃ c, A.w650763 c ∧
    w538774 A c (w569275 A a) ∧ w538774 A c fun b => P.w 0 (l b 0) / P.w 1 (l b 1)

def w151349 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (z : Fin n → K) (a : Fin n → ℕ)
  (D : Fin n → Derivation k K K) (O : ValuationSubring K), (∀ i, z i ∈ O ∧ z i ≠ 0) → ∃ u : Fin n → K,
    (1 ≤ O.valuation (∏ i, z i ^ a i) → ∀ i, O.valuation (u i) = 1) ∧
      O.valuation (w927390 D u) = O.valuation (v511422 D z / v516291 a z)

def w149190 : Prop := w057414 fun {n _ _ _} _ U _ _ T c => ∀ Λ, U.w021741 Λ → (∀ γ, (T γ).v137734 Λ) →
  U.v307400 Λ (c * (n + 2))

def w374336 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (T : Fin N → v930162 X n)
  (θ κ : X → ℝ) (a : Fin N → Fin n → ℕ), U.w712291 → v665085 U T → ContinuousOn θ U.Ω → ContinuousOn κ U.Ω →
  (∀ γ, ((T γ).v472058 θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) ∧ (T γ).v472058 κ fun ζ => (T γ).J ((T γ).ι ζ) / v516291 (a γ) ζ) →
    ∀ ε > (0 : ℝ), U.v296260 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤

def w525041 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (φ φ' : X → ℝ),
  (∀ (T : v930162 X n) (l l' : v506607 n → ℂ) (e : ℤ), T.v472058 φ l → T.v472058 φ' l' →
    T.v472058 (φ + (e : ℝ) • φ') fun ζ => l ζ * l' ζ ^ e) ∧
  (∀ (T : v930162 X n) (e : ℤ), T.v137734 0 ∧ (T.v137734 φ → T.v137734 φ' → T.v137734 (φ + (e : ℝ) • φ'))) ∧
  (∀ (N : ℕ) (T : Fin N → v930162 X n), U.w712291 → v665085 U T → ContinuousOn φ U.Ω → ContinuousOn φ' U.Ω →
    (∀ γ, ∃ l, (T γ).v472058 φ l ∧ (T γ).v472058 φ' l) → U.Le φ φ') ∧
  (U.Le φ φ' → U.v832321 φ ⊆ U.v832321 φ' ∧ (U.w618655 φ → U.w618655 φ') ∧
    (U.Le φ' φ → ∀ A : v298554 X, A.v225917 U φ → A.v225917 U φ'))

def w185796 : Prop := ∀ (n e a b : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (φ φ' B : X → ℝ), U.w712291 →
  (∀ ε > (0 : ℝ), U.w618655 (φ + ε • U.α)) → (∀ ε > (0 : ℝ), U.w618655 (φ' + ε • U.α)) → U.Le 0 B →
    U.w618655 ((e : ℝ) • B - U.α) → U.w618655 ((a : ℝ) • φ + (b : ℝ) • φ' + B)

def w589155 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (y : Fin r → X → ℂ)
  (b : Fin n → Fin r) (Λ : X → ℝ), U.w712291 → (∀ i, U.w418478 (y i)) → U.Indep (y ∘ b) 1 → ContinuousOn Λ U.Ω →
    U.w618655 Λ → ∃ g ∈ U.v179057 (Λ + (n + 1 : ℝ) • fun x => Real.log (1 + v728589 y x)), g ≠ 0

def w554310 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (A : v298554 X) (κ Λ : X → ℝ),
  U.w169128 → A.w723051 U κ Λ → U.v179057 Λ ⊆ U.v832321 (κ + Λ)

variable [Algebra k ℂ]

def v847804 (A : w712604 k K n) {R : Subalgebra k K} (U : w166840 (w703009 R) n) (c : ℕ) (ω : Fin A.N → K) (φ : w703009 R) : ℝ :=
  Real.log (w142498 (φ.v821038 fun b => A.σ b ^ c * ω b)) - c * U.α φ

def v056680.w641148 (P : v056680 K) {R : Subalgebra k K} (φ : w703009 R) : ℝ := Real.log (1 + w142498 (φ.v821038 (P.w 4)))

def w088040 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n c : ℕ) (A : w712604 k K n)
  (R : Subalgebra k K) (U : w166840 (w703009 R) n), A.w650763 c → A.w077896 R → w126579 U A.v932159 A.D →
  (∀ ω, w538774 A c ω → (∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) → U.w026923 (v847804 A U c ω + (c : ℝ) • U.α) ∧
    ∀ b T, A.w374000 b T → T.w892331 U → T.v472058 (v847804 A U c ω) (w703009.val (ω b) ∘ T.ι)) ∧
  ∀ b T, A.w374000 b T → T.w892331 U → (∀ s ∈ R, DifferentiableOn ℂ (w703009.val s ∘ T.ι) T.v202846) ∧
    ∀ (r : ℕ) (w : Fin r → K) (s : K), s ≠ 0 → s ∈ R → s⁻¹ ∈ R → (∀ j, w j / s ∈ A.ring b) → (∃ j, s / w j ∈ A.ring b ∧
      w j ≠ 0) → T.v472058 (fun φ => Real.log (w142498 (φ.v821038 w))) (w703009.val s ∘ T.ι)

def w824609 (Q : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {R : Subalgebra k K}
    (A : w712604 k K n), v056680 K → (Fin A.N → Fin n → ℕ) → w166840 (w703009 R) n → ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n c : ℕ) (P : v056680 K) (A : w712604 k K n)
    (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len) (R : Subalgebra k K) (U : w166840 (w703009 R) n), (∀ b, P.w260623 (A.ring b) (A.z b) (a b) (l b)) →
    A.w650763 c → w538774 A c (w569275 A a) → (w538774 A c fun b => P.w 0 (l b 0) / P.w 1 (l b 1)) → A.w077896 R →
    (∀ i j, P.w i j ∈ R ∧ (P.w i j)⁻¹ ∈ R) → w126579 U A.v932159 A.D → 0 < P.m → Q A P a U c

def w789266 : Prop := w824609 fun A P a U c => (∀ i, U.w026923 (P.v456095 i)) ∧ U.w026923 P.w641148 ∧
  ∃ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → v930162 _ _) (w568087 ψ : _ → ℝ) (σ : _) (a₀ : _),
    U.w919787 (w703009.v821038 ![0, 1]) ∧ w731189 U (w703009.v821038 ![0, 1]) w568087 T σ a₀ c ∧ U.Le ψ P.ψ ∧ U.Le P.ψ ψ ∧ U.Le 0 P.θ ∧
    U.w026923 ((P.m : ℝ) • ψ + (c : ℝ) • U.α) ∧ U.w026923 (v847804 A U c (w569275 A a) + (c : ℝ) • U.α) ∧ ∀ γ,
      ((T γ).v472058 P.θ fun ζ => (∏ i, ζ i ^ a (b γ) i)⁻¹) ∧
      ((T γ).v472058 (v847804 A U c (w569275 A a)) fun ζ => (T γ).J ((T γ).ι ζ) / v516291 (a (b γ)) ζ) ∧
      (T γ).v137734 U.α ∧ (T γ).v137734 ((P.m : ℝ) • ψ) ∧ (T γ).v137734 (v847804 A U c (w569275 A a)) ∧
      (T γ).v137734 P.w641148 ∧ ∀ i, (T γ).v137734 (P.v456095 i)

def target (A : w712604 k K n) (P : v056680 K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K} (U : w166840 (w703009 R) n)
    (c M j e r : ℕ) : w703009 R → ℝ :=
  (M : ℝ) • v847804 A U c (w569275 A a) - (j : ℝ) • (P.v456095 0 - P.v456095 1) - (e : ℝ) • P.v456095 4 + (r : ℝ) • P.w641148

def w224391 : Prop := w824609 fun {_ _} _ _ _ _ {n _} A P a U c => ∀ B : v298554 _, 0 < n → B.v225917 U P.ψ →
  B.w768802 U P.θ → U.v722125 P.θ → (∀ ε > (0 : ℝ), U.w618655 (v847804 A U c (w569275 A a) - P.ψ + ε • U.α)) ∧ ∀ M j e r,
    ContinuousOn (target A P a U c M j e r) U.Ω ∧
      U.v179057 (target A P a U c M j e r) ⊆ U.v832321 (target A P a U c (M + 1) j e r)

def w781345 : Prop := w824609 fun {_ K} _ _ _ _ {_ _} A P a U c => ∀ M j e r,
  (∃ h ∈ U.v832321 (target A P a U c M j e r), h ≠ 0) → ∃ f ≠ (0 : K), ∀ (O : ValuationSubring K) b,
    (∀ x ∈ A.ring b, x ∈ O) → ∀ B, 1 ≤ B → (∀ p, O.valuation (P.w 4 p) ≤ B) → ∀ l p, ∃ l',
      O.valuation (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤ O.valuation (P.w 1 l') ^ j * B ^ r * O.valuation (w569275 A a b) ^ M

structure w486896 : Prop where
  w727006 : v602443
  point : w558446
  w514618 : w772194.v795747.w941595
  w265628 : w772194.w365929
  w107538 : w857359
  away : w390787
  w946033 : w690398
  w978141 : w339065
  two : w265376
  glue : w198344
  w641148 : w524132
  w207695 : w555688
  projection : v717034
  w150829 : w512201
  w719954 : w920481
  common : w677248
  w793227 : w991409
  cover : w644023
  integral : w001859
  limit : w627542
  level : w506709
  bound : w518751
  w998487 : w487826
  w825250 : w057328.w155422
  w045661 : w057328.w170343
  positive : w824210

def w788069 : Prop := w486896 → w801208
def w734670 : Prop := w486896 → w801208 → w493140
def w540969 : Prop := w486896 → w376658
def w866603 : Prop := w486896 → w525041
def w539815 : Prop := w486896 → w525041 → w149190
def w985981 : Prop := w486896 → w374336
def w898422 : Prop := w486896 → w185796
def w647774 : Prop := w486896 → w589155
def w414322 : Prop := w486896 → w554310
def w356250 : Prop := w486896 → w088040
def w068334 : Prop := w486896 → w525041 → w088040 → w789266
def w203532 : Prop := w486896 → w525041 → w149190 → w374336 → w554310 → w789266 → w224391
def w278454 : Prop := w486896 → w789266 → w781345
def w795007 : Prop := w486896 → w493140 → w376658 → w151349 → w185796 → w589155 → w224391 →
  w781345 → w873987
def w053569 : Prop := w873987 → w827992

theorem w289587 (loc : w788069) (atlas : w734670) (cocycles : w540969) (frame : w151349)
    (principal : w866603) (exact : w539815) (finite : w985981) (sum : w898422)
    (adjoint : w647774) (base : w414322) (weights : w356250) (w150829 : w068334)
    (w483221 : w203532) (form : w278454) (w382262 : w795007) (h : w486896) : w873987 :=
  have hd := w150829 h (principal h) (weights h)
  w382262 h (atlas h (loc h)) (cocycles h) frame (sum h) (adjoint h)
    (w483221 h (principal h) (exact h (principal h)) (finite h) (base h) hd) (form h hd)

end w439130.w705092.Cone
