module
public import P.M66118

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

private theorem w697744 {σ : Type*} [Primcodable σ] {step : σ → σ} {a : σ → ℕ} {b : σ → ℕ → ℕ}
    {F : ℕ → σ → ℕ} (h0 : ∀ s, F 0 s = a s) (hs : ∀ k s, F (k + 1) s = b s (F k (step s)))
    (w424931 : Primrec step) (ha : Primrec a) (hb : Primrec₂ b) : Primrec₂ F := by
  have w571671 : Primrec fun p : ℕ × σ => step^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (w424931.comp₂ Primrec₂.right)
  have hg : Primrec₂ fun (p : ℕ × σ) (q : ℕ × ℕ) => b (step^[p.1 - (q.1 + 1)] p.2) q.2 :=
    hb.comp₂ (w571671.comp₂ ((Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.fst)).to₂)
      (Primrec.snd.comp Primrec.snd).to₂
  have hG := Primrec.nat_rec (ha.comp w571671) hg
  have key : ∀ (k : ℕ) (s : σ) (i : ℕ), i ≤ k →
      i.rec (motive := fun _ => ℕ) (a (step^[k] s)) (fun j acc => b (step^[k - (j + 1)] s) acc) =
        F i (step^[k - i] s) := by
    intro k s i
    induction i with
    | zero => intro _; simp [h0]
    | succ i ih =>
      intro hi
      have hki : k - i = (k - (i + 1)) + 1 := by omega
      simp only [ih (by omega), hs, hki, Function.iterate_succ_apply']
  refine (hG.comp (Primrec.fst.pair Primrec.snd) Primrec.fst).of_eq fun p => ?_
  rw [key p.1 p.2 p.1 le_rfl, Nat.sub_self, Function.iterate_zero, id]

attribute [local irreducible] w293370 w717333 w394946 w580644 w630223 w124985

private theorem w700433 : Primrec w497665 :=
  (w757213.comp Primrec.fst).pair ((w380444.comp Primrec.fst
    (Primrec.fst.comp Primrec.snd)).pair (Primrec.nat_mul.comp Primrec.fst
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))))

private theorem w996861 : Primrec₂ w378798 :=
  w697744 (fun _ => rfl) (fun _ _ => rfl) w700433 w427458
    (Primrec.nat_max.comp₂ (w427458.comp₂ Primrec₂.left) Primrec₂.right)

private theorem w248792 : Primrec₂ w199487 := by
  have hc : Primrec fun s : ℕ × ℕ × ℕ => w630223 (w394946 s.1) (w580644 s.1 s.2.1) +
      w124985 (w394946 s.1) (w580644 s.1 s.2.1 + s.2.1) := by
    have hd := w757213.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ))
    have hC := w380444.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ)) (Primrec.fst.comp Primrec.snd)
    exact Primrec.nat_add.comp (w257736.comp hd hC)
      (w332605.comp hd (Primrec.nat_add.comp hC (Primrec.fst.comp Primrec.snd)))
  refine w697744 (b := fun s x => max (w717333 s.1 s.2.1 s.2.2) (x +
      (w630223 (w394946 s.1) (w580644 s.1 s.2.1) +
        w124985 (w394946 s.1) (w580644 s.1 s.2.1 + s.2.1))))
    (fun _ => rfl) (fun _ _ => by simp only [w199487, Nat.add_assoc]) w700433 w385175
    (Primrec.nat_max.comp₂ (w385175.comp₂ Primrec₂.left)
      (Primrec.nat_add.comp₂ Primrec₂.right (hc.comp₂ Primrec₂.left)))

private theorem w982598 : Primrec fun t : ℕ × ℕ × ℕ => (t.1, t.2.1 + 1, t.2.2) :=
  Primrec.fst.pair ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))

theorem w754392 : Primrec (fun t : ℕ × ℕ × ℕ => w365714 t.1 t.2.1 t.2.2) :=
  w996861.comp Primrec.fst w982598

theorem w724805 : Primrec (fun t : ℕ × ℕ × ℕ => w602439 t.1 t.2.1 t.2.2) :=
  w248792.comp Primrec.fst w982598

end w387988
