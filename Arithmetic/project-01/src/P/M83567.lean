import P.M32315

namespace w595962.w325710

open Finset Matrix w342339

variable {s : ℕ} (f : Fin (s + 1) → ℤ)

def w294354 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ := fun i j =>
  if j = Fin.last s then f i else if i.1 = j.1 + 1 then 1 else 0

def w507421 : Type := Algebra.adjoin ℚ {w294354 f}

instance : CommRing (w507421 f) :=
  { (inferInstance : Ring (Algebra.adjoin ℚ {w294354 f})) with
    mul_comm := fun a b => Subtype.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute b.2
      (Algebra.commute_of_mem_adjoin_self a.2).symm) }

instance : Algebra ℚ (w507421 f) := inferInstanceAs (Algebra ℚ (Algebra.adjoin ℚ {w294354 f}))

instance : DecidableEq (w507421 f) := fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

def v485831 : w507421 f := ⟨w294354 f, Algebra.self_mem_adjoin_singleton ℚ _⟩

def v557460 (Q : Finset ℚ) : Finset (w507421 f) :=
  (Fintype.piFinset fun _ : Fin (s + 1) => Q).image fun v => ∑ i, v i • v485831 f ^ i.1

def v248950 (B : ℕ) : Finset (w507421 f) := {r ∈ v557460 f (w704859 B) | r ^ (s + 1) = ∑ i, f i • r ^ i.1}

variable {f}

def v251235 (r x : w507421 f) : w507421 f := ∑ i, x.1 i 0 • r ^ i.1

def v149832 {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → w507421 f) : Prop :=
  (∀ x ∈ v557460 f (w704859 ((2 * (∑ i, (f i).natAbs + 1)) ^ (s + 1))), x = 0 ∨ x.1.det ≠ 0) ∧ #(v248950 f B) = s + 1 ∧
    ((∃ i, κ i ≠ 0) ∧ ∀ i j, κ i * κ j = ∑ k, T i k j • κ k) ∧
      ∀ d ∈ range (H + 1), ∀ P ∈ Fintype.piFinset fun _ : Fin (d + 1) => Icc (-H : ℤ) H, P (Fin.last d) ≠ 0 →
        ∃ r ∈ Fintype.piFinset fun _ : Fin d => v557460 f (w704859 B), ∀ j ∈ range (d + 1),
          ((∑ i, P i * j ^ i.1 : ℤ) : w507421 f) = P (Fin.last d) * ∏ i, (j - r i)

instance {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → w507421 f) :
    Decidable (v149832 T H B κ) := by
  unfold v149832
  infer_instance

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Finset (w507421 f)) (w : ι → ℕ) (z : ι → w507421 f)

def w158369 (k : ℕ) : ℚ := (∑ j : Z → ι with ∑ r, w (j r) = k, ∏ r : Z, v251235 r (z (j r))).1 0 0

def w098372 (u : w507421 f) : Prop :=
  let a := w158369 Z w z
  let a' := w158369 Z (fun o : Option ι => o.elim 0 (w · + 1)) fun o => o.elim u z
  let I := range (#Z * (univ.sup w + 1) + 1)
  let Q : ℚ := ∏ k ∈ I, (a k).den * (a' k).den
  (∃ i, z i ≠ 0) ∧ ∀ k ∈ I, (I.gcd fun l => (Q * a l).num) ∣ (Q * a' k).num

instance (u : w507421 f) : Decidable (w098372 Z w z u) := by
  unfold w098372
  infer_instance

def size (x : w507421 f) : ℕ := (∑ i, ∑ j, (x.1 i j).den).factorial ^ (s + 1) * (x.1.det.num.natAbs + 1)

def w654987 (δ u : w507421 f) : Prop := w098372 Z w z (δ ^ ((s + 1) * (size u * ∑ i, size (z i))) * u)

instance (δ u : w507421 f) : Decidable (w654987 Z w z δ u) := inferInstanceAs (Decidable (w098372 _ _ _ _))

end

variable (f) in
def v796865 : ℕ := (of fun i j : Fin (s + 1) => (w294354 f ^ (i.1 + j.1)).trace).det.num.natAbs

def w853171 (Z : Finset (w507421 f)) (v : Fin (s + 1) → Fin (v796865 f + 1)) : w507421 f :=
  let x := ∑ i, ((v i : ℕ) / v796865 f : ℚ) • v485831 f ^ i.1
  if w098372 Z (fun _ : Unit => 0) (fun _ => 1) x then x else 0

def w833040 {n : ℕ} (Z : Finset (w507421 f)) (κ : Fin n → w507421 f) (δ x y : w507421 f) : Prop :=
  ∀ r ∈ Z, (∀ i, v251235 r (κ i) = κ i) → v251235 r x * y = x * v251235 r y ∨
    w654987 Z (fun v => finFunctionFinEquiv v) (fun v => v251235 r (w853171 Z v) - w853171 Z v) δ 1

instance {n : ℕ} (Z : Finset (w507421 f)) (κ : Fin n → w507421 f) (δ x y : w507421 f) :
    Decidable (w833040 Z κ δ x y) := by
  unfold w833040
  infer_instance

end w595962.w325710
