module
public import P.M67032
public import P.M33750

@[expose] public section

namespace w439130.V.w052580
def w000184 (h : w394550) : ℕ → ℕ :=
  w618655.w126701 fun g => w056610.w685127 g + w137081 h g
end w439130.V.w052580

noncomputable section
namespace w439130.V.w052580
open NumberField Module MvPolynomial w439130.V.w618655

structure w624375 {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K) (n : ℕ) where
  s : ℕ
  x : Fin n ⊕ Fin s → K
  ρ : Fin s → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ
  inv : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ
  ne : ∀ i, x i ≠ 0
  root : ∀ i, aeval (Sum.elim y x) (ρ i) = 0
  unit : aeval (Sum.elim y x) (inv * (Matrix.of fun i j => pderiv (.inr (.inr j)) (ρ i)).det) = 1
  top : gen (Sum.elim y x) = ⊤

def v028727 {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K} (A : Fin J → w624375 y n) : Prop :=
  ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → ∃ j, ∀ i, (A j).x i ∈ O

def w572412 : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n : ℕ) (Y : Fin a ⊕ Fin n → K) (ϑ : K),
  AlgebraicIndependent ℚ Y → IsAlgebraic (gen Y) ϑ → (gen fun o : Option _ => o.elim ϑ Y) = ⊤ →
    ∃ (J : ℕ) (A : Fin J → w624375 (Y ∘ .inl) n), v028727 A
def w713249 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (a n : ℕ)
  (Y : Fin a ⊕ Fin n → K) (w : ι → K), a + n + Fintype.card ι ≤ g → AlgebraicIndependent ℚ Y →
    (∀ l, w854558 g Y (w l)) → gen (Sum.elim Y w) = ⊤ → ∃ J ≤ G g, ∃ A : Fin J → w624375 (Y ∘ .inl) n,
      v028727 A ∧ ∀ j, (A j).s ≤ G g ∧ (∀ i, w854558 (G g) Y ((A j).x i)) ∧ (∀ i, v992012 (G g) ((A j).ρ i)) ∧
        v992012 (G g) (A j).inv
def w842928 (G : ℕ → ℕ) : Prop := ∀ (a n : ℕ) (w : List v107705) (c : List w706430),
  w058978 (a, n, w) c = true → ∀ (K : Type) [Field K] [CharZero K] (x : ℕ → K),
    (AlgebraicIndependent ℚ fun i : Fin (a + n) => x i) → (v107705.v730958 (a + n) w).val x = 0 →
    (gen fun i : Fin (a + n + 1) => x i) = ⊤ → let g := G (Encodable.encode c)
      ∃ J ≤ g, ∃ A : Fin J → w624375 (fun i : Fin a => x i) n, v028727 A ∧ ∀ j, (A j).s ≤ g ∧
        (∀ i, w913216 g (fun i : Fin (a + n + 1) => x i) ((A j).x i)) ∧ (∀ i, v992012 g ((A j).ρ i)) ∧
          v992012 g (A j).inv
def w913995 (G : ℕ → ℕ) : Prop := ∀ (g a n : ℕ) (w : List v107705), a + n + w.length ≤ g →
  (∀ p ∈ w, p.length ≤ 2 ^ g ∧ ∀ m ∈ p, m.2.length ≤ g ∧ ∀ i ∈ m.2, i ≤ g) → Encodable.encode (a, n, w) ≤ G g
def w924231 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
  (y : Fin 0 → K) (A : w624375 y n), w502629 k K n → w372872 n (Algebra.adjoin k (Set.range A.x)) ∧
    ∀ q, ∀ z ∈ w730142 (Algebra.adjoin k (Set.range A.x)) q, ∃ c : Fin n → K,
      (∀ i, c i ∈ w730142 (Algebra.adjoin k (Set.range A.x)) q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i))

def w736076 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → w187923 k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => w172914 k n t : w187923 k K n m)
  w816067 k n m ω ∧ ∀ i (O : ValuationSubring K), w556954 k n O → w818004 k n m (O : Set K) (ω i)
def w513902 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : w475708 k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.v777681),
    let w := w223371 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, w854558 g t (w o)) →
      (∀ i, w913216 g w (f i)) → w736076 k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.w884527 x → x b ≠ 0 →
        (w536890 (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w101337 : Prop := w282382 → w572412
def w612245 : Prop := w173926 → w572412 → w394550
def w707353 : Prop := w173926 → ∀ G G', Lift G G' → w842928 G'
def w307914 : Prop := ∀ G G', Lift G G' → w913995 G'
def w973855 : Prop := V.w866641 → w173926 → ∀ h G G', Lift G G' → (∀ b, w137081 h b ≤ G b) →
  v074912.v602443 G → Field.w352047 G → w913995 G → w842928 G → w713249 G'
def w177978 : Prop := w930427 → w394570 → w892421 → w924231 →
  w613402 → w330179 → ∀ G G', Lift G G' → v074912.v602443 G → w713249 G →
    w056610.w910345 G → w513902 G'
def w471591 : Prop := ∀ G, w513902 G → w610358

def w393565 (h : w394550) : Prop :=
  Computable (w000184 h) ∧ w713249 (w000184 h) ∧ w513902 (w000184 h)

end w439130.V.w052580
