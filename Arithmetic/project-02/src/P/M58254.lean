import P.M40530
import P.M69993
import P.M24245
import P.M22873

noncomputable section
namespace w439130.v240138
open w563048.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def gen (R : Subring K) (s : Set L) : Subring L := Subring.closure (algebraMap K L '' R ∪ s)

instance (R : Subring K) (s : Set L) : Algebra R (gen R s) := (((algebraMap K L).comp R.subtype).codRestrict (gen R s)
  fun a => Subring.subset_closure (.inl ⟨a, a.2, rfl⟩)).toAlgebra

def w831806 {R : Subring K} {s t : Set L} (h : gen R s ≤ gen R t) : gen R s →ₐ[R] gen R t :=
  { Subring.inclusion h with commutes' := fun _ => rfl }

def w163803 (R : Subring K) (φ : L) : Subring L := (integralClosure (gen R {φ}) L).toSubring

def w883243 (C : Subring L) (x : L) : Prop := x ≠ 0 ∧ x ∈ C ∧ x⁻¹ ∈ C

def w652623 (W : ValuationSubring K) (U : ValuationSubring L) : Prop := ∀ a, algebraMap K L a ∈ U ↔ a ∈ W

variable (K) in
def w492574 (U : ValuationSubring L) (x : L) : Prop := x ∈ U ∧ ∀ a : K, 1 ≤ U.valuation (x - algebraMap K L a)

def v954721 (S : Set L) : ValuationSubring L := if h : ∃ U : ValuationSubring L, (U : Set L) = S then h.choose else ⊤

variable (W : ValuationSubring K)

variable (L) in
@[ext] structure v005280 : Type where
  V : ValuationSubring L
  above : w652623 W V
  w641148 : ∃ x, w492574 K V x

namespace v005280
variable {W} (V : v005280 L W)

abbrev v760515 : Type := ResidueField V.V

def v926054 : W →+* V.V := ((algebraMap K L).comp W.subtype).codRestrict V.V fun a => (V.above a).2 a.2

instance : IsLocalHom V.v926054 := ⟨fun a h => by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have e : algebraMap K L a * u = 1 := congrArg Subtype.val hu
  have a0 : (a : K) ≠ 0 := fun z => by simp [z] at e
  have : algebraMap K L (a : K)⁻¹ ∈ V.V := by rw [map_inv₀, ← eq_inv_of_mul_eq_one_right e]; exact u.2
  exact .of_mul_eq_one ⟨_, (V.above _).1 this⟩ (Subtype.ext (mul_inv_cancel₀ a0))⟩

instance : Algebra (ResidueField W) V.v760515 := (ResidueField.map V.v926054).toAlgebra

def v040221 (x : L) : V.v760515 := if h : x ∈ V.V then residue V.V ⟨x, h⟩ else 0

def g : ℤ := w236986 (ResidueField W) V.v760515

end v005280

variable (L) in
abbrev v782116 : Type := Σ V : v005280 L W, v921748 (ResidueField W) V.v760515

def w037300 (f : L) : Set (v005280 L W) := {V | w492574 K V.V f}

def w404988 (Q : v921748 K L) : ValuationSubring L := v954721 {x | Q.1 x ≤ 1 ∧ Q.ev x ∈ W}

def v807956 (f : L) (U : ValuationSubring L) : Subring L := Subring.closure {x | ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U ∧
  ∃ s ∈ w163803 W.toSubring φ, U.valuation s = 1 ∧ s * x ∈ w163803 W.toSubring φ}

variable {W}

def v782116.ring (b : v782116 L W) : ValuationSubring L := v954721 {x | x ∈ b.1.V ∧ b.2.1 (b.1.v040221 x) ≤ 1}

def v782116.v807956 (b : v782116 L W) (f : L) : Subring L := v240138.v807956 W f b.ring

variable (W) in
structure w984841 (f : L) {m : ℕ} (Q : Fin m → v921748 K L) : Type where
  N : Finset (v782116 L W)
  w538610 : Fin m → v782116 L W
  tr : Transcendental K f
  on : ∀ b ∈ N, b.1 ∈ w037300 W f
  w256846 : ∀ j, (w538610 j).1 ∈ w037300 W f
  pair : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ b'.v807956 f = b.v807956 f
  off : ∀ j, w538610 j ∉ N
  inj : Function.Injective w538610
  centre : ∀ j, (w538610 j).v807956 f = v807956 W f (w404988 W (Q j))
  count : 2 * (w236986 K L : ℤ) - 2 ≤ ∑ᶠ V ∈ w037300 W f, (2 * V.g - 2) + N.card

namespace w984841
variable {f : L} {m : ℕ} {Q : Fin m → v921748 K L} (ν : w984841 W f Q)

def v259673 (V : v005280 L W) : ℤ := (ν.N.filter fun b => b.1 = V).card

def w156835 (V : v005280 L W) : ℤ := ν.v259673 V + (Finset.univ.filter fun j => (ν.w538610 j).1 = V).card

def v776336 : Prop := ∀ V ∈ w037300 W f, 0 < 2 * V.g - 2 + ν.w156835 V

def w021741 : Prop := (∀ b, b ∈ ν.N ∨ b ∈ Set.range ν.w538610 → ∃ a : K, W.valuation a = 1 ∧
  b.2.v121985 (b.1.v040221 (f - algebraMap K L a)) = 1) ∧ ∀ b : v782116 L W, b.1 ∈ w037300 W f → |b.2.v121985 (b.1.v040221 f)| ≤ 1

end w984841

variable (W) in
structure w590459 (f : L) : Type where
  t : Subring L → L
  D : w385141 K L
  E : ∀ V : v005280 L W, w385141 (ResidueField W) V.v760515
  unit : ∀ b : v782116 L W, b.1 ∈ w037300 W f → b.1.V.valuation (t (b.v807956 f)) = 1
  w630204 : ∀ Q, D Q = -Q.v121985 (t (v807956 W f (w404988 W Q)))
  closed : ∀ b : v782116 L W, b.1 ∈ w037300 W f → E b.1 b.2 = -b.2.v121985 (b.1.v040221 (t (b.v807956 f)))

def w590459.w650763 {f : L} (c : w590459 W f) (y : ∀ V : v005280 L W, V.v760515) : Prop := (∀ V ∈ w037300 W f, y V ∈ w169090 (c.E V)) ∧
  ∀ b b' : v782116 L W, b.1 ∈ w037300 W f → b'.1 ∈ w037300 W f → b.v807956 f = b'.v807956 f →
    b.2.ev (y b.1 / b.1.v040221 (c.t (b.v807956 f))) = b'.2.ev (y b'.1 / b'.1.v040221 (c.t (b'.v807956 f)))

def v608009 (G : K[X][Y]) : K[X][Y] := G.sum fun n a => monomial n (derivative a)

def w494919 (G : K[X][Y]) : K[X][Y] := v608009 (v608009 G) * derivative (derivative G) - v608009 (derivative G) ^ 2

variable (K L) in
structure w289150 (m : ℕ) : Type where
  φ : L
  z : L
  G : K[X][Y]
  h : K[X][Y]
  w538610 : Option (Fin m)

namespace w289150
variable {m : ℕ} (c : w289150 K L m) (R : Subring K) (Q : Fin m → v921748 K L)

def val (p : K[X][Y]) : L := aevalAeval c.φ c.z p

abbrev ring : Subring L := gen R {c.φ, c.z, (c.val c.h)⁻¹}

def v294300 : L := c.w538610.elim 1 fun j => c.φ - algebraMap K L ((Q j).ev c.φ)

def v222264 (d : Derivation K L L) : L := d c.φ / (c.val (derivative c.G) * c.v294300 Q)

structure w767388 : Prop where
  tr : Transcendental K c.φ
  monic : c.G.Monic
  degree : c.G.natDegree = finrank K⟮c.φ⟯ L
  root : c.val c.G = 0
  top : K⟮c.φ, c.z⟯ = ⊤
  coeff : ∀ i j, (c.G.coeff i).coeff j ∈ R ∧ (c.h.coeff i).coeff j ∈ R
  ne : c.val c.h ≠ 0
  nodal : ∃ p ∈ ({v608009 c.G, derivative c.G, w494919 c.G} : Set K[X][Y]), w883243 (c.ring R) (c.val p)
  off : ∀ j, c.w538610 ≠ some j → 1 < (Q j).1 c.φ ∨ (Q j).1 (c.val c.h) < 1
  point : ∀ j, c.w538610 = some j → w883243 (c.ring R) (c.val (derivative c.G)) ∧
    (∀ y ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L), (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ R) ∧
    (c.z - algebraMap K L ((Q j).ev c.z)) / c.v294300 Q ∈ c.ring R

def w755449 : Prop := ∃ α ∈ c.ring R, ∃ β ∈ c.ring R, α * c.val (v608009 c.G) + β * c.val (derivative c.G) = 1

end w289150

def w130144 (R : Subring K) {n : ℕ} (e : Fin n → L) (y : L) : Prop := ∃ a : Fin n → K, (∀ i, a i ∈ R) ∧ y = ∑ i, a i • e i

def w388255 (φ y : L) (p : K[X]) : Prop := (Algebra.trace K⟮φ⟯ L y : L) = aeval φ p

variable (K L) in
structure w194980 (m : ℕ) : Type where
  n : ℕ
  e : Fin n → L
  f : L
  η : L
  w961102 : Bool → Finset (w289150 K L m)

namespace w194980
variable {m : ℕ} (Δ : w194980 K L m) (R : Subring K) (Q : Fin m → v921748 K L)

def φ (b : Bool) : L := if b then Δ.f⁻¹ else Δ.f

def u (b : Bool) : L := if b then Δ.η * Δ.f ^ 2 else Δ.η

abbrev ring (b : Bool) : Subring L := gen R (Set.range fun i => Δ.e i / Δ.u b)

structure w767388 (d : Derivation K L L) (k : ℕ) : Prop where
  tr : Transcendental K Δ.f
  indep : LinearIndependent K Δ.e
  span : ∀ C, w714403 d C → Submodule.span K (Set.range Δ.e) = w169090 (k • (C + ∑ j, v749107 (Q j)))
  mem : ∀ b, w130144 R Δ.e (Δ.u b) ∧ Δ.φ b ∈ Δ.ring R b
  integral : ∀ b i, Δ.e i / Δ.u b ∈ w163803 R (Δ.φ b)
  normal : ∀ b, w163803 (⊤ : Subring K) (Δ.φ b) ≤ Δ.ring ⊤ b
  w667821 : ∀ b, ∀ c ∈ Δ.w961102 b, c.φ = Δ.φ b ∧ c.w767388 R Q ∧ c.z ∈ Δ.ring R b ∧ (∀ i, Δ.e i / Δ.u b ∈ c.ring R) ∧
    w883243 (c.ring R) (Δ.u b / c.v222264 Q d ^ k)
  cover : ∀ b, ∃ β : w289150 K L m → L, (∀ c, β c ∈ Δ.ring R b) ∧ ∑ c ∈ Δ.w961102 b, β c * c.val c.h = 1
  discr : ∀ b, ∃ (β : Fin (finrank K⟮Δ.φ b⟯ L) → L) (p : Matrix _ _ K[X]) (i : ℕ), (∀ a, β a ∈ Δ.ring R b) ∧
    (∀ a a', w388255 (Δ.φ b) (β a * β a') (p a a')) ∧ w883243 R (p.det.coeff i)
  dual : ∃ (γ : Fin Δ.n → L) (p : Fin Δ.n → Fin Δ.n → K[X]) (i : Fin Δ.n → ℕ), (∀ a, γ a ∈ Δ.ring R false) ∧
    (∀ a a', w388255 Δ.f (Δ.e a / Δ.η * γ a') (p a a')) ∧ w883243 R (Matrix.of fun a a' => (p a a').coeff (i a')).det

end w194980

def v449027 {F ι : Type} [Field F] (ρ : ι → F) (j : ι) : Subring F :=
  Subring.closure (Set.range (Rat.cast : ℚ → F) ∪ Set.range fun i => ρ i / ρ j)

structure v420879 {m : ℕ} (Q : Fin m → v921748 K L) (d : Derivation K L L) (k : ℕ) : Type where
  n : ℕ
  ρ : Fin n → K
  J : Finset (Fin n)
  Δ : Fin n → w194980 K L m
  r : Fin n → K
  ne : ∀ j ∈ J, ρ j ≠ 0 ∧ r j ≠ 0
  cover : ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j ∈ J, v449027 ρ j ≤ W.toSubring
  good : ∀ j ∈ J, (Δ j).w767388 (v449027 ρ j) Q d k
  glue : ∀ j ∈ J, ∀ j' ∈ J, r j' / r j ∈ v449027 ρ j ∧
    (∀ i, w130144 (v449027 ρ j) (Δ j).e ((r j' / r j) • (Δ j').e i)) ∧
      ∀ b, w130144 (v449027 ρ j) (Δ j).e ((r j' / r j) • (Δ j').u b)

end w439130.v240138
