import P.M34665

section
open w403962.w732699
namespace w595962

open Matrix NumberField MvPolynomial

abbrev w920138 (g k : ℕ) : Type := v892385 (Fin g) (16 * k * w019135 g k)

def w289046 (g q d : ℕ) : ℕ := w100696 g (16 * q) * d + 8 * d + d * d + 1

end w595962

end

section
open w403962.v050459 w403962.w732699
namespace w595962.w325710

open Finset v531393

section
variable {s n g k m m' : ℕ} {f : Fin (s + 1) → ℤ}

instance : DecidableEq (w920138 g k) := inferInstance

instance : Fintype (w920138 g k) := inferInstance

instance : DecidableEq (w363232 n) := inferInstance

def w231021 (q d : ℕ) (o : Fin m → w507421 f) (v : Fin m → w920138 g k → w507421 f)
    (v' : Fin m' → w920138 g k → w507421 f) (S : Finset (w920138 g k × w920138 g k)) :
      Prop :=
  let w581994 := fun (x : S × Fin m' × Fin m') (u : Fin m' × (Fin d → Fin m)) =>
    (∏ t, v (u.2 t) x.1.1.1) *
    ((if u.1 = x.2.1 then v' x.2.2 x.1.1.2 else 0) - if u.1 = x.2.2 then v' x.2.1 x.1.1.2 else 0)
  (∀ l, v341837 q (w881019 l) 0 → ∃ l', (l, l') ∈ S) ∧
    ∃ i, w345566 (fun z : Option _ => z.elim (fun u => if u.1 = i then ∏ t,
      o (u.2 t) else 0) w581994) ≠ w345566 w581994

instance (q d : ℕ) (o : Fin m → w507421 f) (v : Fin m → w920138 g k → w507421 f)
    (v' : Fin m' → w920138 g k → w507421 f) (S : Finset (w920138 g k × w920138 g k)) :
    Decidable (w231021 q d o v v' S) := @instDecidableAnd _ _ inferInstance inferInstance

def w891620 (r : w507421 f) (v : Fin m → w920138 g k → w507421 f) (l l' : w920138 g k) :
    Prop :=
  ∀ i j, v251235 r (v i l) * v j l' = v251235 r (v j l) * v i l'

instance (r : w507421 f) (v : Fin m → w920138 g k → w507421 f) (l l' : w920138 g k) :
    Decidable (w891620 r v l l') := by
  unfold w891620
  infer_instance

variable (f g k n) in
abbrev w702225 : Type := Σ m, ((Fin m → w507421 f) × (Fin m → w920138 g k → w507421 f)) × w363232 n

instance : DecidableEq (w702225 n g k f) := @Sigma.instDecidableEqSigma _ _ _ fun _ => inferInstance

variable (Z : Finset (w507421 f)) (κ : Fin n → w507421 f) (q d : ℕ)

def v379283 (x y : w702225 n g k f) : Prop := ∃ S : Finset (w920138 g k × w920138 g k),
  (∃ p ∈ S, w881019 p.1 = 0 ∧ w881019 p.2 = 0) ∧
    (∀ p ∈ S, ∃ p' ∈ S, v341837 (16 * k * w019135 g k) (w881019 p'.1) (2 • w881019 p.1) ∧
      v341837 (16 * k * w019135 g k) (w881019 p'.2) (2 • w881019 p.2)) ∧
    (∀ r ∈ Z, (∀ i, v251235 r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, w891620 r x.2.1.2 p.1 p'.1 ∧ w891620 r y.2.1.2 p.2 p'.2) ∧
    w231021 q d x.2.1.1 x.2.1.2 y.2.1.2 S ∧ w231021 q d y.2.1.1 y.2.1.2 x.2.1.2 (S.image Prod.swap)

instance (x y : w702225 n g k f) : Decidable (v379283 Z κ q d x y) := @Fintype.decidableExistsFintype _ _
  (fun _ => @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance))
    _

def w363232.v994059 (x : w363232 n) : ℕ :=
  Encodable.encode (x.1.map List.ofFn, x.2.map (·.map (Prod.map List.ofFn id)))

def w813658 (L : Finset (w702225 n g k f)) : Finset (w363232 n) :=
  {x ∈ L | ∀ y ∈ L, v379283 Z κ q d x y → x.2.2.v994059 ≤ y.2.2.v994059}.image (·.2.2)

variable (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def w666200 (B : ℕ) (ζ : w507421 f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (w100696 g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m →
      w920138 g k → w507421 f) : Prop :=
  ∃ c : Finset _, (∀ a, v341837 q (w881019 a) 0 → a ∈ c) ∧ ∃ y ∈ Fintype.piFinset fun _ =>
    v557460 f (v193216.w718459 B),
    w094771 k ζ y (v248950 f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i,
      F a μ i • κ i

instance (B : ℕ) (ζ : w507421 f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (w100696 g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m →
      w920138 g k → w507421 f) :
    Decidable (w666200 κ q δ B ζ o F v) :=
  @Fintype.decidableExistsFintype _ _ (fun _ => @instDecidableAnd _ _ inferInstance inferInstance) _

variable (g k) in
def w979313 (H B : ℕ) (ζ : w507421 f) : Finset (w702225 n g k f) :=
  (range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
  {x ∈ ((Fintype.piFinset fun _ : Fin p.1 =>
    v193216.w610775 T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2 =>
    Fintype.piFinset fun _ : Fin (w100696 g (16 * k)) → Fin p.1 =>
      v193216.w610775 T ((H + 1) ^ (3 * n))) ×ˢ
      Fintype.piFinset fun _ : Fin p.1 => Fintype.piFinset fun _ : w920138 g k =>
        v557460 f (v193216.w718459 B) |
    w666200 κ q δ B ζ x.1.1 x.1.2 x.2}.image fun x => ⟨p.1, (fun a => ∑ i, x.1.1 a i • κ i, x.2),
      w600780 x.1.1 x.1.2⟩

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def w465648 (g k q d H B : ℕ) : Finset (Finset (w363232 n)) := (range B).biUnion fun s =>
  (Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B).biUnion fun f =>
    {x ∈ (Fintype.piFinset fun _ : Fin n => v557460 f (v193216.w718459 B)) ×ˢ v557460 f
      (v193216.w718459 B) | v149832 T H B x.1 ∧
      x.2 ^ (2 * w019135 g k ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * w019135 g k ^ 2),
        x.2 ^ j ≠ 1}.image fun x =>
        w813658 (v248950 f B) x.1 q d (w979313 g k x.1 q T δ H B x.2)

def w409779 (S : Finset (Finset (w363232 n))) : Finset (w363232 n) :=
  {o ∈ S | ∀ o' ∈ S, ∑ x ∈ o, 2 ^ x.v994059 ≤ ∑ x ∈ o', 2 ^ x.v994059}.biUnion id

def w979895 (b n S k : ℕ) : ℕ :=
  let B := v531393.w334599 b n S (w660788 b k)
  let D := w419404 b n k B + n * B * (2 * w660788 b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def w252253 (E b : ℕ) : Finset (w363232 n) :=
  let S := w385343 (b + n) (w175247 T δ b) E
  let q := (w657636 (b + n) S).factorial
  let d := 4 ^ w825686 (b + n) S (q * q)
  (range (b + 1)).biUnion fun g =>
    let k := q * q * (w289046 g q d).factorial
    let H := w979895 (b + n) (w175247 T δ b) S k + 2 * w019135 g k ^ 2
    w409779 (w465648 T δ g k q d H (w929288 T H))

def w174425 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : Finset (w363232 n) :=
  w252253 T δ (w072227 e C (b + n)) b

end w595962.w325710

end
