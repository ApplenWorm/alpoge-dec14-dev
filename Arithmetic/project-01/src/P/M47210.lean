module
public import P.M57040
public import P.M35354
public import Mathlib.Computability.Partrec

@[expose] public section

namespace w439130.w611278.v281166

variable {α : Type} [Primcodable α] {g M r k H E C δ : α → ℕ}

private theorem w043436 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem w801120 : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem w954564 : Primrec w600253 := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (w043436.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (w043436.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (w043436.comp .id (.const 2))) (w043436.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (w043436.comp h2 .id) (.const 1))

private theorem w950470 {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun a n => ∑ i ∈ Finset.range n, f a i := by
  have hg : Primrec₂ fun (a : α) (p : ℕ × ℕ) => p.2 + f a p.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp .snd) (hf.comp .fst (Primrec.fst.comp .snd))
  refine (Primrec.nat_rec (.const 0) hg).of_eq fun a n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem w493587 (hg : Primrec g) : Primrec fun a => w957111 (g a) :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp hg (Primrec.nat_add.comp hg (.const 1))) (.const 2)

private theorem w862154 (hM : Primrec M) : Primrec fun a => 8 * M a ^ 2 :=
  Primrec.nat_mul.comp (.const 8) (w043436.comp hM (.const 2))

private theorem w834577 (hg : Primrec g) (hM : Primrec M) :
    Primrec fun a => w948146 (g a) (M a) := by
  have hp : Primrec fun a => M a ^ (2 * g a) := w043436.comp hM (Primrec.nat_mul.comp (.const 2) hg)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (w801120.comp hp)
    (w043436.comp (w862154 hM) hp)) (w043436.comp (w862154 hM) (.const 2))

private theorem w217332 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hC : Primrec C) : Primrec fun a => w394733 (g a) (M a) (r a) (k a) (C a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) (w834577 hg hM))
    (w862154 hM)) (w043436.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 3) hC) hk) hr) (w493587 hg))

private theorem w565465 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hC : Primrec C) : Primrec fun a => w196472 (g a) (M a) (r a) (k a) (C a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp hr hk)
    (Primrec.nat_sub.comp (w217332 hg hM hr hk hC) (.const 1))

private theorem w714412 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hH : Primrec H) (hE : Primrec E) (hC : Primrec C) :
    Primrec fun a => w901838 (g a) (M a) (r a) (k a) (H a) (E a) (C a) := by
  have hD := w493587 hg
  have hW := w565465 hg hM hr hk hC
  have h1 : Primrec fun a => 2 ^ (w957111 (g a) * r a) :=
    w043436.comp (.const 2) (Primrec.nat_mul.comp hD hr)
  have h2 : Primrec fun a => (2 ^ w957111 (g a) * H a) ^ w196472 (g a) (M a) (r a) (k a) (C a) :=
    w043436.comp (Primrec.nat_mul.comp (w043436.comp (.const 2) hD) hH) hW
  have h3 : Primrec fun a => (C a * (w196472 (g a) (M a) (r a) (k a) (C a) + 1) + 1) ^
      ((E a + w957111 (g a)) * w196472 (g a) (M a) (r a) (k a) (C a) + w957111 (g a) * r a) :=
    w043436.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hC (Primrec.nat_add.comp hW (.const 1)))
      (.const 1)) (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp hE hD) hW)
        (Primrec.nat_mul.comp hD hr))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h2) h3

private theorem w613166 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hH : Primrec H) (hE : Primrec E) (hC : Primrec C) :
    Primrec fun a => w709602 (g a) (M a) (r a) (k a) (H a) (E a) (C a) := by
  have hS : Primrec fun a => w394733 (g a) (M a) (r a) (k a) (C a) ^ (r a - 1) :=
    w043436.comp (w217332 hg hM hr hk hC) (Primrec.nat_sub.comp hr (.const 1))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp hS hS)
    (Primrec.nat_add.comp (w714412 hg hM hr hk hH hE hC) (.const 1))

private theorem w866042 (hg : Primrec g) (hM : Primrec M) (hk : Primrec k) (hH : Primrec H)
    (hE : Primrec E) (hC : Primrec C) (hδ : Primrec δ) :
    Primrec fun a => w131092 (g a) (M a) (k a) (H a) (E a) (C a) (δ a) := by
  have hr : Primrec fun a => w957111 (g a) + 2 := Primrec.nat_add.comp (w493587 hg) (.const 2)
  have hW := w565465 hg hM hr hk hC
  exact Primrec.nat_add.comp hW
    (Primrec.nat_mul.comp (w613166 hg hM hr hk hH hE hC) (w043436.comp hδ hW))

private theorem w902699 : Primrec w111681 :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (w493587 .id) (.const 1))
    (Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp .id (.const 1)))

private theorem w791549 : Primrec w316664 :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (w493587 .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) w902699)
      (Primrec.nat_mul.comp (.const 2) (w493587 .id))) (.const 4))

private theorem w454741 : Primrec w448245 :=
  Primrec.nat_mul.comp (w801120.comp (Primrec.nat_add.comp (w493587 .id) (.const 1)))
    (w043436.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (w493587 .id) .id) (.const 1))
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) w902699)
        (Primrec.nat_mul.comp (.const 2) (w493587 .id))) (.const 4))))

private theorem w851918 : Primrec w632552 :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (w493587 .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 4))

private theorem w199339 : Primrec w511739 :=
  Primrec.nat_mul.comp w801120 (w043436.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (w493587 .id) .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 4))))

private theorem w816892 : Primrec₂ w355307 := by
  have hD : Primrec fun p : ℕ × ℕ => w600253 p.1 ^ 2 :=
    w043436.comp (w954564.comp .fst) (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 2 * p.2 ^ (2 * p.1) * (2 + 2 * w600253 p.1 ^ 2) ^ p.1 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (w043436.comp .snd (Primrec.nat_mul.comp (.const 2) .fst)))
      (w043436.comp (Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp (.const 2) hD)) .fst))
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp h1
    (w043436.comp .snd (.const 2))) hD) (.const 1)

private theorem w182330 : Primrec₂ (w442725 w355307) := by
  have hg : Primrec fun p : ℕ × ℕ => p.1 := .fst
  have hM : Primrec fun p : ℕ × ℕ => p.2 := .snd
  have hC : Primrec fun p : ℕ × ℕ => max 1 (w355307 p.1 p.2) :=
    Primrec.nat_max.comp (.const 1) w816892
  have hg' : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp hg (.const 1)
  have hC' : Primrec fun p : ℕ × ℕ => max 1 (w355307 (p.1 + 1) p.2) :=
    Primrec.nat_max.comp (.const 1) (w816892.comp hg' hM)
  have hD := w493587 hg
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (w866042 hg hM (.const 1) (w043436.comp (.const 2) hg) (.const 0) hC (.const 1))
    (w866042 hg hM (w902699.comp hg) (w454741.comp hg) (w791549.comp hg) hC
      (w043436.comp hM (Primrec.nat_mul.comp (.const 2) hD))))
    (w866042 hg hM (Primrec.nat_add.comp hg (.const 2)) (w199339.comp hg) (w851918.comp hg)
      hC (w043436.comp hM hg)))
    (w866042 hg' hM (.const 1) (w043436.comp (.const 2) hg') (.const 0) hC' (.const 1))

theorem w524597 : Computable (w575119 w355307) := by
  have h : Primrec₂ fun t g : ℕ => ∑ M ∈ Finset.range (t + 1), w442725 w355307 g M :=
    (w950470 w182330).comp .snd (Primrec.nat_add.comp .fst (.const 1))
  exact ((w950470 h).comp .id (Primrec.nat_add.comp .id (.const 2))).to_comp

end w439130.w611278.v281166
