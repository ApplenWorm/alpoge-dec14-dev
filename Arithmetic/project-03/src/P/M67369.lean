import P.M75304
import P.M37901

namespace w439130.v447140.v204334

open w439130.v447140.v804606

def w500623 (k B : ℕ) : ℕ := w230892 k.factorial (B + 1)

def w489083 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (k B : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    A n k d (2 * w500623 k B * (B + 1))

def w143882 (C : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.range (k * (k + 2) + 1)).sup fun N => (Finset.range (k.factorial + 1)).sup fun d => C N d

def w204996 (k B : ℕ) : ℕ :=
  k * ((k + 1) * (B + 1)) ^ (k.factorial + 1) * (4 * w500623 k B) ^ (k * (k.factorial + 1)) *
    (k * (k.factorial + 1)).factorial

def w905259 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k B : ℕ) : ℕ :=
  w489083 A k B * (1 + (k + 1) * (B + 1) + w143882 C k * (B + 2)) +
    4 * w500623 k B * w204996 k B + B + 4

section Computable

variable {α : Type*} [Primcodable α]

private theorem w783949 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem w438686 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem w251005 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem w759711 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem w950895 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  w783949.to_comp.comp hf hg

private theorem w463338 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  w438686.to_comp.comp hf

private theorem w918056 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => (Finset.range (N a)).sup (F a) := by
  refine (Computable.nat_rec (h := fun a p => max (F a p.1) p.2) hN (.const 0)
    (Primrec.nat_max.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ← ih]

private theorem w790168 {k B : α → ℕ} (hk : Computable k) (hB : Computable B) :
    Computable fun a => w500623 (k a) (B a) := by
  unfold w500623 w230892
  exact w759711 (.const 2) (w950895 (.const 3)
    (w759711 (w463338 hk) (w251005
      (w759711 (.const 4) (w251005 hB (.const 1))) (.const 1))))

end Computable

theorem w688035 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) (hB : Computable₂ B) :
    Computable₂ fun k H => w905259 A C k (B k H) := by
  have hk : Computable fun p : ℕ × ℕ => p.1 := .fst
  have hB' : Computable fun p : ℕ × ℕ => B p.1 p.2 := hB
  have hG := w790168 hk hB'
  have w817546 : Computable fun p : ℕ × ℕ => w489083 A p.1 (B p.1 p.2) := by
    unfold w489083
    refine w918056 (w251005 hk (.const 1)) ?_
    refine w918056 (w251005 (w463338 (hk.comp .fst)) (.const 1)) ?_
    exact hA.comp ((Computable.snd.comp .fst).pair ((hk.comp (Computable.fst.comp .fst)).pair
      (Computable.snd.pair (w759711 (w759711 (.const 2)
        (hG.comp (Computable.fst.comp .fst))) (w251005 (hB'.comp
          (Computable.fst.comp .fst)) (.const 1))))))
  have w742565 : Computable fun p : ℕ × ℕ => w143882 C p.1 := by
    unfold w143882
    refine w918056 (w251005 (w759711 hk (w251005 hk (.const 2)))
      (.const 1)) ?_
    refine w918056 (w251005 (w463338 (hk.comp .fst)) (.const 1)) ?_
    exact hC.comp ((Computable.snd.comp .fst).pair .snd)
  have hE : Computable fun p : ℕ × ℕ => p.1 * (p.1.factorial + 1) :=
    w759711 hk (w251005 (w463338 hk) (.const 1))
  have hP : Computable fun p : ℕ × ℕ => w204996 p.1 (B p.1 p.2) := by
    unfold w204996
    exact w759711 (w759711 (w759711 hk (w950895
      (w759711 (w251005 hk (.const 1)) (w251005 hB' (.const 1)))
      (w251005 (w463338 hk) (.const 1))))
      (w950895 (w759711 (.const 4) hG) hE)) (w463338 hE)
  unfold w905259
  exact w251005 (w251005 (w251005 (w759711 w817546
    (w251005 (w251005 (.const 1) (w759711 (w251005 hk (.const 1))
      (w251005 hB' (.const 1)))) (w759711 w742565 (w251005 hB' (.const 2)))))
    (w759711 (w759711 (.const 4) hG) hP)) hB') (.const 4)

end w439130.v447140.v204334
