import P.M14940
import P.M87860

section
open w403962.v050459 w403962.w732699
namespace w595962.w325710

open Finset Matrix v531393

abbrev w363232 (n : ℕ) : Type := List (Fin n → ℚ) × List (List ((Fin n → ℚ) × List ℕ))

section
variable {s n g m j : ℕ} {f : Fin (s + 1) → ℤ} (k : ℕ) (ζ : w507421 f) (y : v892385 (Fin g)
    (w019135 g k) → w507421 f)

def w631975 {r t : ℕ} (l : v892385 (Fin g) t) (b : v892385 (Fin g) r) : w507421 f :=
  v493246 ζ y (w881019 l) ((w019135 g k / r) • w881019 b)

def w094771 (Z : Finset (w507421 f)) (κ : Fin n → w507421 f) (δ : w507421 f)
    (c : Finset (v892385 (Fin g) k))
    (v : Fin m → v892385 (Fin g) (16 * k * w019135 g k) → w507421 f) (o : Fin m → w507421 f)
    (F : Fin j → (Fin (w100696 g (16 * k)) → Fin m) → w507421 f) : Prop :=
  let M := w019135 g k
  let t := fun (b : v892385 (Fin g) (16 * k)) (l : v892385 (Fin g) (16 * k * M)) =>
    if ∀ a ∈ c, (k : ℤ) ∣ (w881019 b).1 ⬝ᵥ (w881019 a).2 - (w881019 b).2 ⬝ᵥ
      (w881019 a).1 then w631975 k ζ y l b else 0
  let z := fun {r : ℕ} (b : v892385 (Fin g) r) => w631975 k ζ y (0 : v892385 (Fin g) 1) b
  ((∃ a ∈ c, w881019 a = 0) ∧ w313030 ζ y) ∧ (w345566 (Sum.elim v t) = w345566 v ∧
    w345566 v = w345566 t) ∧
    ((∀ i l, ∑ μ, F i μ * ∏ a, v (μ a) l = 0) ∧ w345566 F +
      w345566 (fun l (μ : Fin (w100696 g (16 * k)) → Fin m) => ∏ a,
        v (μ a) l) = m ^ w100696 g (16 * k)) ∧
    (∀ l, w881019 l = 0 → ∀ i, v i l = o i) ∧
    (∀ a b : v892385 (Fin g) 8, w654987 Z w865754
      (fun b' : v892385 (Fin g) 8 =>
        if v341837 2 (w881019 b') (w881019 b) then z b' else 0) (2 * δ) (z a)) ∧
    (∀ a b : v892385 (Fin g) (16 * k), v341837 (16 * k / 9) (w881019 a) 0 →
      v341837 (16 * k / 9) (w881019 b) 0 →
      w654987 Z w865754
        (fun b' : v892385 (Fin g) (16 * k) =>
          if v341837 (16 * k / 3) (w881019 b') (w881019 b) then z b' else 0) (3 * δ)
            (z a)) ∧
    ∀ l, ∀ a ∈ c, ∀ i i', (v341837 (4 * M * k) (w881019 l) ((4 * M) • w881019 a) →
      w833040 Z κ (2 * δ) (v i l) (v i' l)) ∧
      (v341837 (16 * M / 3 * k) (w881019 l) ((16 * M / 3) • w881019 a) →
        w833040 Z κ (3 * δ) (v i l) (v i' l))

instance (Z : Finset (w507421 f)) (κ : Fin n → w507421 f) (δ : w507421 f)
    (c : Finset (v892385 (Fin g) k))
    (v : Fin m → v892385 (Fin g) (16 * k * w019135 g k) → w507421 f) (o : Fin m → w507421 f)
    (F : Fin j → (Fin (w100696 g (16 * k)) → Fin m) → w507421 f) :
      Decidable (w094771 k ζ y Z κ δ c v o F) := by
  unfold w094771
  iterate 6 refine @instDecidableAnd _ _ inferInstance ?_
  infer_instance

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def w496151 (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → w507421 f) → Prop) : Prop :=
  ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => v557460 f (v193216.w718459 B), v149832 T H B κ ∧ P κ

instance (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → w507421 f) → Prop) [∀ s f κ,
    Decidable (@P s f κ)] :
    Decidable (w496151 T H B P) := by
  unfold w496151
  infer_instance

def w776169 (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (w100696 g (16 * k)) → Fin m) → Fin n → ℚ) : Prop :=
      w496151 T H B fun {_ f} κ =>
  ∃ ζ ∈ v557460 f (v193216.w718459 B), ∃ y ∈ Fintype.piFinset fun _ =>
    v557460 f (v193216.w718459 B), ∃ c,
    ∃ v ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => v557460 f (v193216.w718459 B),
      w094771 k ζ y (v248950 f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i,
        F a μ i • κ i

instance (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (w100696 g (16 * k)) → Fin m) → Fin n → ℚ) :
      Decidable (w776169 T δ g k H B o F) := by
  unfold w776169
  infer_instance

def w600780 {d m j : ℕ} (o : Fin m → Fin n → ℚ) (F : Fin j → (Fin d → Fin m) → Fin n → ℚ) :
    w363232 n :=
  (List.ofFn o, List.ofFn fun a => List.ofFn fun c =>
    (F a (finFunctionFinEquiv.symm c), List.ofFn fun i => (finFunctionFinEquiv.symm c i : ℕ)))

def w671104 (δ : Fin n → ℚ) (b k H B : ℕ) : Finset (w363232 n) :=
  (range (b + 1) ×ˢ range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
    {x ∈ (Fintype.piFinset fun _ : Fin p.2.1 =>
      v193216.w610775 T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2.2 =>
      Fintype.piFinset fun _ : Fin (w100696 p.1 (16 * k)) → Fin p.2.1 =>
        v193216.w610775 T ((H + 1) ^ (3 * n)) |
        w776169 T δ p.1 k H B x.1 x.2}.image fun x => w600780 x.1 x.2

def w175247 (δ : Fin n → ℚ) (b : ℕ) : ℕ :=
  n.factorial * (n * (∑ i, ∑ j, ∑ k, (T i j k).natAbs) ^ 2) ^ n +
    (v193216.w852012 T δ).det.num.natAbs + (b + n) + 3

end w595962.w325710

end

namespace w595962.w325710

def w381669 (D R c : ℕ) : ℕ := c * D.factorial * (c * D * R ^ (2 * D) + 1) ^ D

def w682417 (A : ℕ) : ℕ :=
  let N := (2 * A + 1) ^ (A + 1) * A
  let D := A ^ N
  let R := (N + 1) * (N * D ^ 2 + 1) ^ N * (A.factorial * (A + 1))
  D + (2 * R) ^ D + w381669 D R A.factorial

def w929288 {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H : ℕ) : ℕ :=
  w682417 (H + n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n)

end w595962.w325710

namespace w595962.w325710

open v531393

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def w685768 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (w363232 n) :=
  let S := w385343 (b + n) (w175247 T δ b) E
  let k := (w657636 (b + n) S).factorial
  let H := w966917 (b + n) (w175247 T δ b) S + 2 * w019135 b k ^ 2
  w671104 T δ b k H (w929288 T H)

def w344547 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (w363232 n) :=
  w685768 T (w072227 e C (b + n)) δ b

end w595962.w325710
