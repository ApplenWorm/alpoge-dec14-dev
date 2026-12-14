import P.M09754
import P.M72790
import P.M57288

noncomputable section

namespace w439130.w824234.w906534

open MvPolynomial V.w052580
open private w730653 w526946 w096108 w911337 from
  P.M72790

variable {α : Type} [Primcodable α]

def v122109 : v107705 := [(false, [])]

def w422109 (f : ℕ → ℕ) (c : v107705) : v107705 := c.map fun m => (m.1, m.2.map f)

def w566154 (L : List ℕ) (d : ℕ → v107705) : v107705 := L.foldr (fun i acc => v107705.mul (d i) acc) v122109

def w392222 (c : v107705) (d : ℕ → v107705) : v107705 := c.flatMap fun m => v107705.mul [(m.1, [])] (w566154 m.2 d)

def w597540 (i k : ℕ) : ℕ :=
  Nat.pair ((Nat.unpair k).1 + min ((Nat.unpair k).1 + 1 - i) 1) ((Nat.unpair k).2 + 1)

def w462797 (n : ℕ) (c : v107705) : v107705 :=
  (List.range (n + 1)).flatMap fun i => v107705.mul [(Nat.bodd i, [Nat.pair i 0])] (w422109 (w597540 i) c)

def w645077 : ℕ → v107705
  | 0 => v122109
  | n + 1 => w462797 n (w645077 n)

def w630204 (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial ℕ ℤ) := Matrix.of fun i j => X (Nat.pair i j)

theorem w887634 {R : Type} [CommRing R] (x : ℕ → R) (p q : v107705) :
    v107705.val x (p ++ q) = v107705.val x p + v107705.val x q := by
  simp [v107705.val]

theorem w584438 {β R : Type} [CommRing R] (x : ℕ → R) (L : List β) (g : β → v107705) :
    v107705.val x (L.flatMap g) = (L.map fun b => v107705.val x (g b)).sum := by
  induction L with
  | nil => simp [v107705.val]
  | cons b L ih => rw [List.flatMap_cons, w887634, ih, List.map_cons, List.sum_cons]

theorem w168284 {R : Type} [CommRing R] (x : ℕ → R) (b : Bool) (l : List ℕ) :
    v107705.val x [(b, l)] = (if b then -1 else 1) * (l.map x).prod := by
  simp [v107705.val]

theorem v511997 {R : Type} [CommRing R] (x : ℕ → R) : v107705.val x v122109 = 1 := by
  simp [v122109, v107705.val]

theorem w019295 {R : Type} [CommRing R] (x : ℕ → R) (f : ℕ → ℕ) (c : v107705) :
    v107705.val x (w422109 f c) = v107705.val (fun i => x (f i)) c := by
  simp [v107705.val, w422109, Function.comp_def]

theorem w183978 {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem w316434 {M : Type} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.prod_range_succ, ih]

theorem v633047 (i : ℕ) : ((-1 : MvPolynomial ℕ ℤ) ^ i) = if Nat.bodd i then -1 else 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ih, Nat.bodd_succ]; cases Nat.bodd i <;> simp

theorem w363045 {n : ℕ} (i : Fin (n + 1)) (i' : Fin n) :
    (i.succAbove i' : ℕ) = (i' : ℕ) + min ((i' : ℕ) + 1 - (i : ℕ)) 1 := by
  rcases lt_or_ge (i' : ℕ) i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    simp only [Fin.val_castSucc]
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    simp only [Fin.val_succ]
    omega

section Laws

variable (hC : w173926)
include hC

theorem w215723 (p q : v107705) : v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (p ++ q) = v107705.val (X : ℕ → MvPolynomial ℕ ℤ) p + v107705.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).1

theorem w606434 (p q : v107705) : v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (p.v121055 q) = v107705.val (X : ℕ → MvPolynomial ℕ ℤ) p - v107705.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).2.1

theorem w254328 (p q : v107705) : v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (p.mul q) = v107705.val (X : ℕ → MvPolynomial ℕ ℤ) p * v107705.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).2.2.1

theorem w419443 (p : v107705) (l : ℕ) : v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (p.v187407 l) = pderiv l (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) p) := (hC p p).2.2.2.1 l

theorem w975827 (p : v107705) : p.v450230 = true ↔ v107705.val (X : ℕ → MvPolynomial ℕ ℤ) p = 0 := (hC p p).2.2.2.2.1

theorem w748205 {R : Type} [CommRing R] (x : ℕ → R) (p : v107705) : p.val x = aeval x (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) p) :=
  (hC p p).2.2.2.2.2.1 R x

theorem w281930 (f : ℕ → ℕ) (c : v107705) : v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (w422109 f c) = rename f (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) c) := by
  rw [w019295, w748205 hC, ← aeval_X_left_apply (rename f _), aeval_rename]
  rfl

theorem w267589 (L : List ℕ) (d : ℕ → v107705) :
    v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (w566154 L d) = (L.map fun i => v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)).prod := by
  induction L with
  | nil => simp [w566154, v511997]
  | cons i L ih =>
    rw [w566154, List.foldr_cons, w254328 hC, ← w566154, ih, List.map_cons, List.prod_cons]

theorem w813402 (c : v107705) (d : ℕ → v107705) :
    v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (w392222 c d) = v107705.val (fun i => v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)) c := by
  rw [w392222, w584438]
  change _ = (c.map fun m => (if m.1 then -1 else 1) *
    (m.2.map fun i => v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)).prod).sum
  congr 1
  refine List.map_congr_left fun m _ => ?_
  rw [w254328 hC, w267589 hC, w168284]
  simp

theorem w605613 (n : ℕ) : v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (w645077 n) = (w630204 n).det := by
  induction n with
  | zero => simp [w645077, v511997, w630204]
  | succ n ih =>
    rw [w645077, w462797, w584438, w183978, ← Fin.sum_univ_eq_sum_range, Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : (w630204 (n + 1)).submatrix i.succAbove Fin.succ = (rename (w597540 i)).mapMatrix (w630204 n) := by
      ext i' j'
      simp [w630204, w597540, w363045]
    rw [w254328 hC, w168284, w281930 hC, ih, hsub, ← AlgHom.map_det, v633047]
    simp [w630204]

end Laws

section Computable

variable {γ : Type} [Primcodable γ]

@[fun_prop] theorem w149688 {f g : γ → v107705} (hf : Computable f) (hg : Computable g) :
    Computable fun a => v107705.v121055 (f a) (g a) := w730653.to_comp.comp hf hg

@[fun_prop] theorem w914910 {f g : γ → v107705} (hf : Computable f) (hg : Computable g) :
    Computable fun a => v107705.mul (f a) (g a) := w526946.to_comp.comp hf hg

@[fun_prop] theorem w457888 {f : γ → ℕ} (hf : Computable f) : Computable fun a => Nat.bodd (f a) :=
  Primrec.nat_bodd.to_comp.comp hf

theorem w980051 : Computable v107705.v450230 := w911337.to_comp

theorem w769044 : Computable₂ v107705.v187407 := w096108.to_comp

@[fun_prop] theorem w658753 {f : γ → ℕ → ℕ} (hf : Computable fun x : γ × ℕ => f x.1 x.2)
    {c : γ → v107705} (hc : Computable c) : Computable fun a => w422109 (f a) (c a) := by
  unfold w422109
  fun_prop

@[fun_prop] theorem w731319 {L : γ → List ℕ} (hL : Computable L) {d : γ → ℕ → v107705}
    (hd : Computable fun x : γ × ℕ => d x.1 x.2) : Computable fun a => w566154 (L a) (d a) := by
  unfold w566154 v122109
  fun_prop

@[fun_prop] theorem w749499 {c : γ → v107705} (hc : Computable c) {d : γ → ℕ → v107705}
    (hd : Computable fun x : γ × ℕ => d x.1 x.2) : Computable fun a => w392222 (c a) (d a) := by
  unfold w392222
  fun_prop

theorem w564718 : Computable fun x : ℕ × ℕ => w597540 x.1 x.2 := by
  have hu1 : Computable fun x : ℕ × ℕ => (Nat.unpair x.2).1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hu2 : Computable fun x : ℕ × ℕ => (Nat.unpair x.2).2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  exact w823596.w686899.v756711 (w823596.w686899.add hu1 (w823596.w686899.min (w823596.w686899.v121055 (w823596.w686899.add hu1 (Computable.const 1))
    Computable.fst) (Computable.const 1))) (w823596.w686899.add hu2 (Computable.const 1))

theorem w625361 : Computable fun q : ℕ × v107705 => w462797 q.1 q.2 := by
  have hs := w564718
  refine (w823596.w686899.v622743 (f := fun q : ℕ × v107705 => List.range (q.1 + 1)) (by fun_prop)
    (h := fun q i => v107705.mul [(Nat.bodd i, [Nat.pair i 0])] (w422109 (w597540 i) q.2)) ?_).of_eq
    fun q => rfl
  fun_prop

theorem w513941 (n : ℕ) :
    (fun q : ℕ × v107705 => (q.1 + 1, w462797 q.1 q.2))^[n] (0, v122109) = (n, w645077 n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, w645077]

theorem w979231 : Computable w645077 := by
  have h := w625361
  have h2 : Computable fun n : ℕ => ((fun q : ℕ × v107705 => (q.1 + 1, w462797 q.1 q.2))^[n] (0, v122109)).2 := by
    fun_prop
  exact h2.of_eq fun n => by rw [w513941]

@[fun_prop] theorem w224039 {f : γ → ℕ} (hf : Computable f) : Computable fun a => w645077 (f a) :=
  w979231.comp hf

end Computable

end w439130.w824234.w906534
