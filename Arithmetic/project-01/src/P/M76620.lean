import P.M60241

namespace w823596

open Height Polynomial

section
variable {Ω : Type} [Field Ω]

def v050344 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end

abbrev w340002 := AlgebraicClosure ℚ

abbrev w870640 := IntermediateField ℚ w340002

noncomputable abbrev v419327 (k : w870640) := v050344 (k : Set w340002)

def w963085 {p : ℕ} [Fact p.Prime] (e : w340002 →+* PadicAlgCl p) (q : ℕ) (g : RingAut w340002) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

inductive v425721
  | var (i : ℕ)
  | nat (n : ℕ)
  | add (a b : v425721)
  | mul (a b : v425721)
  | neg (a : v425721)
  | inv (a : v425721)

inductive w651995
  | eq (a b : v425721)
  | base (a : v425721)
  | int (a : v425721)
  | not (φ : w651995)
  | and (φ ψ : w651995)
  | ex (φ : w651995)
  | w876644 (l : List ℕ) (φ : w651995)

def v425721.v775217 : v425721 → ℕ
  | var i => Nat.pair 0 i
  | nat n => Nat.pair 1 n
  | add a b => Nat.pair 2 (Nat.pair a.v775217 b.v775217)
  | mul a b => Nat.pair 3 (Nat.pair a.v775217 b.v775217)
  | neg a => Nat.pair 4 a.v775217
  | inv a => Nat.pair 5 a.v775217

def w651995.v775217 : w651995 → ℕ
  | eq a b => Nat.pair 0 (Nat.pair a.v775217 b.v775217)
  | base a => Nat.pair 1 a.v775217
  | int a => Nat.pair 2 a.v775217
  | not φ => Nat.pair 3 φ.v775217
  | and φ ψ => Nat.pair 4 (Nat.pair φ.v775217 ψ.v775217)
  | ex φ => Nat.pair 5 φ.v775217
  | w876644 l φ => Nat.pair 6 (Nat.pair (Encodable.encode l) φ.v775217)

def v425721.eval {Ω : Type} [Field Ω] (v : ℕ → Ω) : v425721 → Ω
  | var i => v i
  | nat n => n
  | add a b => a.eval v + b.eval v
  | mul a b => a.eval v * b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹

def w651995.v795985 (p : ℕ) [Fact p.Prime] : w651995 → (ℕ → PadicAlgCl p) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | int a, v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | not φ, v => ¬ φ.v795985 p v
  | and φ ψ, v => φ.v795985 p v ∧ ψ.v795985 p v
  | ex φ, v => ∃ x, φ.v795985 p fun i => Nat.casesOn i x v
  | w876644 l φ, v => φ.v795985 p fun i => v (l.getD i 0)

abbrev w262670 := ∀ (p : ℕ) [Fact p.Prime], w340002 →+* PadicAlgCl p

structure w618655 [Primcodable w340002] (e : w262670) : Prop where
  add : Computable₂ fun a b : w340002 => a + b
  mul : Computable₂ fun a b : w340002 => a * b
  conj : ComputablePred fun x : List w340002 × List w340002 => ∃ g : RingAut w340002, x.1.map g = x.2
  sat : ComputablePred fun x : (ℕ × ℕ) × List w340002 => ∃ (_ : Fact x.1.1.Prime) (φ : w651995),
    φ.v775217 = x.1.2 ∧ φ.v795985 x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def w199237 (b : ℕ) : Set w340002 :=
  {z | ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ b ∧ (∀ i, (g.coeff i).natAbs ≤ b) ∧ aeval z g = 0}

noncomputable abbrev gen (α : w340002) : w870640 := IntermediateField.adjoin ℚ {α}

instance (α : w340002) : NumberField (gen α) where
  to_finiteDimensional :=
    IntermediateField.adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral

def v750849 {A : Type} [Primcodable A]
    (P : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ∃ φ : A → w651995, Computable (fun a => (φ a).v775217) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), P a p v ↔ (φ a).v795985 p v

end w823596

namespace w823596.w686899

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem w196189 {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    (h : ∀ a, ∃ b, r a b) : ∃ f : α → β, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let P : α → ℕ → Prop := fun a n => ∃ b ∈ (Encodable.decode n : Option β).toList, r a b
  have hP : ComputablePred fun x : α × ℕ => P x.1 x.2 :=
    w288997 (r := fun (x : α × ℕ) b => r x.1 b) (w536098 hr (g := fun y : (α × ℕ) × β => (y.1.1, y.2))
      (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, P a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, b, by simp, hb⟩
  choose f h1 h2 using fun a => Nat.find_spec (ex a)
  refine ⟨f, Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hP ex)).of_eq fun a => ?_), h2⟩
  simpa using h1 a

class w064767 [Primcodable w340002] : Prop where
  add : Computable₂ fun a b : w340002 => a + b
  mul : Computable₂ fun a b : w340002 => a * b

variable [Primcodable w340002]

theorem _root_.w823596.w618655.w692093 {e : w262670} (he : w618655 e) : w064767 := ⟨he.add, he.mul⟩

variable [w064767] {f g : α → w340002}

@[fun_prop] theorem w873618 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  w064767.add.comp hf hg

@[fun_prop] theorem w307261 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  w064767.mul.comp hf hg

@[fun_prop] theorem w961099 (hf : Computable f) : Computable fun a => -f a :=
  (w307261 (const (-1)) hf).of_eq fun _ => by simp

@[fun_prop] theorem w477626 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  (w873618 hf (w961099 hg)).of_eq fun _ => by ring

@[fun_prop] theorem w389306 (hf : Computable f) : Computable fun a => (f a)⁻¹ := by
  obtain ⟨i, h1, h2⟩ := w196189 (r := fun a b : w340002 => a * b = 1 ∨ a = 0 ∧ b = 0)
    (w639121 (w432057 (by fun_prop) (by fun_prop))
      (w912576 (w432057 (by fun_prop) (by fun_prop)) (w432057 (by fun_prop) (by fun_prop))))
    fun a => ⟨a⁻¹, by by_cases h : a = 0 <;> simp [h]⟩
  refine (h1.comp hf).of_eq fun a => ?_
  rcases h2 (f a) with h | h
  · exact eq_inv_of_mul_eq_one_right h
  · rw [h.2, h.1, inv_zero]

@[fun_prop] theorem w690624 (hf : Computable f) (hg : Computable g) : Computable fun a => f a / g a :=
  (w307261 hf (w389306 hg)).of_eq fun _ => (div_eq_mul_inv _ _).symm

@[fun_prop] theorem w446065 (hf : Computable f) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => f a ^ n a :=
  (iterate (h := fun a x => f a * x) (by fun_prop) hn (const 1)).of_eq fun a => by simp

@[fun_prop] theorem w791760 {n : α → ℕ} (hn : Computable n) : Computable fun a => (n a : w340002) :=
  (iterate (h := fun _ (x : w340002) => 1 + x) (by fun_prop) hn (const 0)).of_eq fun a => by simp

@[fun_prop] theorem w015453 {n : α → ℤ} (hn : Computable n) : Computable fun a => (n a : w340002) :=
  (w477626 (w791760 (v200066 hn)) (w791760 (v200066 (w360408 hn)))).of_eq fun a => by
    have := congrArg (Int.cast : ℤ → w340002) (Int.toNat_sub_toNat_neg (n a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

@[fun_prop] theorem w408437 {l : α → List w340002} (hl : Computable l) : Computable fun a => (l a).sum :=
  (foldr hl (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

@[fun_prop] theorem w020357 {l : α → List w340002} (hl : Computable l) : Computable fun a => (l a).prod :=
  (foldr hl (h := fun _ b s => b * s) (s := fun _ => 1) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

open Classical in
noncomputable def w497969 (w846178 ws : List w340002) (z : w340002) : w340002 := ws.getD (w846178.idxOf z) 0

omit [w064767] in
@[fun_prop] theorem w844281 {w846178 ws : α → List w340002} (hz : Computable w846178) (hw : Computable ws)
    (hf : Computable f) : Computable fun a => w497969 (w846178 a) (ws a) (f a) := by
  classical
  exact v456483 hw (by convert v660752 hz hf) (const 0)

omit [Primcodable w340002] [w064767] in
theorem w200499 {w846178 : List w340002} (σ : w340002 → w340002) {z : w340002} (h : z ∈ w846178) :
    w497969 w846178 (w846178.map σ) z = σ z := by
  classical
  have := List.idxOf_lt_length_iff.2 h
  unfold w497969
  rw [List.getD_eq_getElem _ _ (by simpa using this)]
  simp

omit [Primcodable w340002] [w064767] in
theorem w240783 {p : ℕ} [Fact p.Prime] (e e' : w340002 →+* PadicAlgCl p) :
    ∃ σ : RingAut w340002, e' = e.comp (σ : w340002 →+* w340002) := by
  have : IsAlgClosure ℚ w340002 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ w340002 := IsAlgClosure.isGalois ℚ w340002
  let _ : Algebra w340002 (PadicAlgCl p) := e.toAlgebra
  have : IsScalarTower ℚ w340002 (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : w340002 →ₐ[ℚ] PadicAlgCl p := e'.toRatAlgHom
  exact ⟨(φ.restrictNormal' w340002).toRingEquiv, RingHom.ext fun z =>
    (φ.restrictNormal_commutes w340002 z).symm⟩

omit [Primcodable w340002] [w064767] in
theorem w712455 {α : w340002} {g : RingAut w340002} : g ∈ v419327 (gen α) ↔ g α = α := by
  refine ⟨fun h => h α (IntermediateField.mem_adjoin_simple_self ℚ α), fun h z hz => ?_⟩
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, h]
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

omit [Primcodable w340002] [w064767] in
theorem w797310 {a b : ℕ} (h : a ≤ b) : w199237 a ⊆ w199237 b :=
  fun _ ⟨g, h0, h1, h2, h3⟩ => ⟨g, h0, h1.trans h, fun i => (h2 i).trans h, h3⟩

omit [Primcodable w340002] [w064767] in
theorem w645472 {b : ℕ} {z : w340002} (σ : RingAut w340002) (h : z ∈ w199237 b) : σ z ∈ w199237 b := by
  obtain ⟨g, h0, h1, h2, h3⟩ := h
  refine ⟨g, h0, h1, h2, ?_⟩
  have := Polynomial.hom_eval₂ g (algebraMap ℤ w340002) (σ : w340002 →+* w340002) z
  rw [← Polynomial.aeval_def, h3, map_zero, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ w340002)]
    at this
  exact this.symm

omit [Primcodable w340002] [w064767] in
theorem w345464 {b p : ℕ} [Fact p.Prime] (e : w340002 →+* PadicAlgCl p) {z : w340002}
    (h : z ∈ w199237 b) : (minpoly ℚ_[p] (e z)).natDegree ≤ b := by
  obtain ⟨g, h0, h1, -, h3⟩ := h
  have h4 : g.map (algebraMap ℤ ℚ_[p]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ_[p]).injective_int).2 h0
  have h5 : Polynomial.aeval (e z) (g.map (algebraMap ℤ ℚ_[p])) = 0 := by
    have := Polynomial.hom_eval₂ g (algebraMap ℤ w340002) e z
    rw [← Polynomial.aeval_def, h3, map_zero] at this
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, this]
    congr 1
    exact RingHom.ext_int _ _
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h5) h4).trans
    (Polynomial.natDegree_map_le.trans h1)

end w823596.w686899

namespace w823596

def w122581 : Prop :=
  ComputablePred fun x : ℕ × ℕ => ∃ (_ : Fact x.1.Prime) (φ : w651995),
    φ.v775217 = x.2 ∧ φ.v795985 x.1 fun _ => 0

def w012093 [Primcodable w340002] : Prop :=
  ComputablePred fun x : List w340002 × List w340002 => ∃ g : RingAut w340002, x.1.map g = x.2

def w953227 [Primcodable w340002] (e : w262670) : Prop :=
  ComputablePred fun x : (ℕ × ℕ) × List w340002 => ∃ (_ : Fact x.1.1.Prime) (φ : w651995),
    φ.v775217 = x.1.2 ∧ φ.v795985 x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def w477931 [Primcodable w340002] (e : w262670) : Prop :=
  ComputablePred fun x : (ℕ × ℕ) × List w340002 × List w340002 => ∃ (_ : Fact x.1.1.Prime)
    (g : RingAut w340002), w963085 (e x.1.1) x.1.2 g ∧ x.2.1.map g = x.2.2

end w823596

namespace w823596

open Polynomial

def w651995.w165908 {Ω : Type} [Field Ω] (P O : Set Ω) : w651995 → (ℕ → Ω) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => a.eval v ∈ P
  | int a, v => a.eval v ∈ O
  | not φ, v => ¬ φ.w165908 P O v
  | and φ ψ, v => φ.w165908 P O v ∧ ψ.w165908 P O v
  | ex φ, v => ∃ x, φ.w165908 P O fun i => Nat.casesOn i x v
  | w876644 l φ, v => φ.w165908 P O fun i => v (l.getD i 0)

section
variable {K K' : Type} [Field K] [Field K']

structure w896417 (p : ℕ) (O : ValuationSubring K) : Prop where
  char : CharZero K
  proper : (p : K)⁻¹ ∉ O
  residue : ∀ x ∈ O, ∃ a : ℕ, a < p ∧ ∃ y ∈ O, x = (a : K) + p * y
  group : ∀ n : ℕ, ∀ x : K, ∃ i ≤ n, ∃ y : K,
    O.valuation x = O.valuation ((p : K) ^ i * y ^ (n + 1))
  root : ∀ f : K[X], (∀ i, f.coeff i ∈ O) → O.valuation (f.coeff 0) < 1 →
    O.valuation (f.coeff 1) = 1 → ∃ b, O.valuation b < 1 ∧ f.eval b = 0

def w280684 (O : ValuationSubring K) : Prop :=
  ∀ (g h : ℕ → K[X]) (n : ℕ → ℕ) (c : ℕ → K),
    (∀ m, ∃ x, ∀ i < m, O.valuation ((g i).eval x) < O.valuation ((h i).eval x) ∧
      ∃ y, y ^ n i = c i * x) →
    ∃ x, ∀ i, O.valuation ((g i).eval x) < O.valuation ((h i).eval x) ∧ ∃ y, y ^ n i = c i * x

structure v818778 (O : ValuationSubring K) (O' : ValuationSubring K') {k : Type} [Field k]
    (f : k →+* K) (f' : k →+* K') : Prop where
  int : ∀ x, f x ∈ O ↔ f' x ∈ O'
  pow : ∀ (n : ℕ) x, (∃ y, y ^ n = f x) ↔ ∃ y, y ^ n = f' x

end

variable {Ω : Type} [Field Ω]

def w887255 (p : ℕ) (P O : Set Ω) : Prop :=
  IsAlgClosed Ω ∧ ∃ (P' : Subfield Ω) (O' : ValuationSubring P'),
    P = P' ∧ O = Subtype.val '' (O' : Set P') ∧ w896417 p O'

def w949130 (p : ℕ) (P O : Set Ω) : Prop :=
  IsAlgClosed Ω ∧ ∃ (P' : Subfield Ω) (O' : ValuationSubring P'),
    P = P' ∧ O = Subtype.val '' (O' : Set P') ∧ w896417 p O' ∧ w280684 O' ∧
      ∀ a : ℕ → Ω, ∃ x : Ω, Transcendental (Subfield.closure (P ∪ Set.range a)) x

end w823596

namespace w823596.w454763

open w686899

macro "w462320" : tactic => `(tactic| repeat' first
  | (with_reducible show Computable _); fun_prop
  | with_reducible first
    | assumption
    | refine w912576 ?_ ?_ | refine w639121 ?_ ?_ | refine w873789 ?_ ?_ | refine w409585 ?_ ?_
    | refine w288997 ?_ ?_ | refine ComputablePred.not ?_ | refine w377136 ?_ ?_ | refine w132371 ?_ ?_
    | refine w487574 ?_ ?_ | refine w919419 ?_ ?_ | refine w754871 ?_ ?_ | refine w747957 ?_ ?_
    | refine w069711 ?_ | refine w432057 ?_ ?_ | refine w161629 fun _ => ?_)

end w823596.w454763
