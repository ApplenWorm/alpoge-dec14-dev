import P.M07340
import P.M83567
import P.M17821
import P.M72561

namespace w595962.w325710

open Finset Matrix w242173.K w342339 v531393

abbrev w363232 (n : ℕ) : Type := List (Fin n → ℚ) × List (List ((Fin n → ℚ) × List ℕ))

section
variable {s n g m j : ℕ} {f : Fin (s + 1) → ℤ} (k : ℕ) (ζ : w507421 f) (y : w529675 (Fin g) (w019135 g k) → w507421 f)

def w631975 {r t : ℕ} (l : w529675 (Fin g) t) (b : w529675 (Fin g) r) : w507421 f :=
  v493246 ζ y (w561525.up l) ((w019135 g k / r) • w561525.up b)

def w180981 (Z : Finset (w507421 f)) (κ : Fin n → w507421 f) (δ : w507421 f) (c : Finset (w529675 (Fin g) k))
    (v : Fin m → w529675 (Fin g) (16 * k * w019135 g k) → w507421 f) (o : Fin m → w507421 f)
    (F : Fin j → (Fin (w100696 g (16 * k)) → Fin m) → w507421 f) : Prop :=
  let M := w019135 g k
  let t := fun (b : w529675 (Fin g) (16 * k)) (l : w529675 (Fin g) (16 * k * M)) =>
    if ∀ a ∈ c, (k : ℤ) ∣ (w561525.up b).1 ⬝ᵥ (w561525.up a).2 - (w561525.up b).2 ⬝ᵥ (w561525.up a).1 then w631975 k ζ y l b else 0
  let z := fun {r : ℕ} (b : w529675 (Fin g) r) => w631975 k ζ y (0 : w529675 (Fin g) 1) b
  ((∃ a ∈ c, w561525.up a = 0) ∧ w313030 ζ y) ∧ (w345566 (Sum.elim v t) = w345566 v ∧ w345566 v = w345566 t) ∧
    ((∀ i l, ∑ μ, F i μ * ∏ a, v (μ a) l = 0) ∧ w345566 F +
      w345566 (fun l (μ : Fin (w100696 g (16 * k)) → Fin m) => ∏ a, v (μ a) l) = m ^ w100696 g (16 * k)) ∧
    (∀ l, w561525.up l = 0 → ∀ i, v i l = o i) ∧
    (∀ a b : w529675 (Fin g) 8, w654987 Z w865754
      (fun b' : w529675 (Fin g) 8 => if v341837 2 (w561525.up b') (w561525.up b) then z b' else 0) (2 * δ) (z a)) ∧
    (∀ a b : w529675 (Fin g) (16 * k), v341837 (16 * k / 9) (w561525.up a) 0 → v341837 (16 * k / 9) (w561525.up b) 0 →
      w654987 Z w865754
        (fun b' : w529675 (Fin g) (16 * k) => if v341837 (16 * k / 3) (w561525.up b') (w561525.up b) then z b' else 0) (3 * δ) (z a)) ∧
    ∀ l, ∀ a ∈ c, ∀ i i', (v341837 (4 * M * k) (w561525.up l) ((4 * M) • w561525.up a) → w833040 Z κ (2 * δ) (v i l) (v i' l)) ∧
      (v341837 (16 * M / 3 * k) (w561525.up l) ((16 * M / 3) • w561525.up a) → w833040 Z κ (3 * δ) (v i l) (v i' l))

instance (Z : Finset (w507421 f)) (κ : Fin n → w507421 f) (δ : w507421 f) (c : Finset (w529675 (Fin g) k))
    (v : Fin m → w529675 (Fin g) (16 * k * w019135 g k) → w507421 f) (o : Fin m → w507421 f)
    (F : Fin j → (Fin (w100696 g (16 * k)) → Fin m) → w507421 f) : Decidable (w180981 k ζ y Z κ δ c v o F) := by
  unfold w180981
  iterate 6 refine @instDecidableAnd _ _ inferInstance ?_
  infer_instance

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def w496151 (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → w507421 f) → Prop) : Prop :=
  ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => v557460 f (w704859 B), v149832 T H B κ ∧ P κ

instance (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → w507421 f) → Prop) [∀ s f κ, Decidable (@P s f κ)] :
    Decidable (w496151 T H B P) := by
  unfold w496151
  infer_instance

def w776169 (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (w100696 g (16 * k)) → Fin m) → Fin n → ℚ) : Prop := w496151 T H B fun {_ f} κ =>
  ∃ ζ ∈ v557460 f (w704859 B), ∃ y ∈ Fintype.piFinset fun _ => v557460 f (w704859 B), ∃ c,
    ∃ v ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => v557460 f (w704859 B),
      w180981 k ζ y (v248950 f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i, F a μ i • κ i

instance (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (w100696 g (16 * k)) → Fin m) → Fin n → ℚ) : Decidable (w776169 T δ g k H B o F) := by
  unfold w776169
  infer_instance

def w600780 {d m j : ℕ} (o : Fin m → Fin n → ℚ) (F : Fin j → (Fin d → Fin m) → Fin n → ℚ) : w363232 n :=
  (List.ofFn o, List.ofFn fun a => List.ofFn fun c =>
    (F a (finFunctionFinEquiv.symm c), List.ofFn fun i => (finFunctionFinEquiv.symm c i : ℕ)))

def w671104 (δ : Fin n → ℚ) (b k H B : ℕ) : Finset (w363232 n) :=
  (range (b + 1) ×ˢ range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
    {x ∈ (Fintype.piFinset fun _ : Fin p.2.1 => box T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2.2 =>
      Fintype.piFinset fun _ : Fin (w100696 p.1 (16 * k)) → Fin p.2.1 => box T ((H + 1) ^ (3 * n)) |
        w776169 T δ p.1 k H B x.1 x.2}.image fun x => w600780 x.1 x.2

def v547797 (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (w363232 n)) :=
  (Nat.rfind fun B => Part.some (decide (w496151 T H B fun _ => True))).map (w671104 T δ b k H)

def w175247 (δ : Fin n → ℚ) (b : ℕ) : ℕ :=
  n.factorial * (n * (∑ i, ∑ j, ∑ k, (T i j k).natAbs) ^ 2) ^ n + (v152324 T δ).det.num.natAbs + (b + n) + 3

def w478641 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (w363232 n)) :=
  let S := w385343 (b + n) (w175247 T δ b) E
  let k := (w657636 (b + n) S).factorial
  v547797 T δ b k (w966917 (b + n) (w175247 T δ b) S + 2 * w019135 b k ^ 2)

def w417359 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (w363232 n)) :=
  w478641 T (w072227 e C (b + n)) δ b

open w807688

noncomputable def v994059 {K : w870640} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : w340002 := (∑ i, v i • β i : K)

noncomputable def w363232.v377247 {K : w870640} (β : Module.Basis (Fin n) ℚ K) (x : w363232 n) : w965667 :=
  (x.1.map (v994059 β), x.2.map (·.map (Prod.map (v994059 β) id)))

def w691063 : Prop := ∀ e C, w313156.w299671 e C → ∀ (K : w870640) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (v994059 β δ) → ∃ out ∈ w417359 T e C δ b,
      (∀ x ∈ out, ∃ A : w589644 K, w085875 b (v994059 β δ) A ∧ w807485 (x.v377247 β) A) ∧
        ∀ A : w589644 K, w085875 b (v994059 β δ) A → ∃ x ∈ out, w807485 (x.v377247 β) A

end w595962.w325710
