module

public import P.M82179

@[expose] public section

namespace w439130.v447140.v804606

variable {α : Type} [Primcodable α]

private theorem w252459 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem w801120 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [id_eq] at ih ⊢
    rw [Nat.factorial_succ, ← ih]

private theorem w598181 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem w914910 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem w889276 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  w252459.to_comp.comp hf hg

private theorem w661826 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  w801120.to_comp.comp hf

private theorem w062183 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => w776621 (f a) (g a) := by
  unfold w776621
  exact w914910 (w661826 hf)
    (w889276 (w598181 hg (Computable.const 1)) hf)

private theorem w147545 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => w806717 (f a) (g a) := by
  unfold w806717
  exact w914910 (w914910 (w598181 hf (Computable.const 1))
    (w062183 hf hg)) (w598181 hg (Computable.const 1))

private theorem w015761 {A : ℕ → ℕ} (hA : Computable A) {f : α → ℕ}
    (hf : Computable f) : Computable fun a => w124475 A (f a) := by
  have hrec : Computable fun s : ℕ =>
      Nat.rec (motive := fun _ => ℕ) (A 0) (fun y sum => sum + A (y + 1)) s :=
    Computable.nat_rec Computable.id (Computable.const (A 0))
      (w598181 (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine (hrec.comp hf).of_eq fun a => ?_
  unfold w124475
  induction f a with
  | zero => simp
  | succ n ih => simp only at ih ⊢; rw [Finset.sum_range_succ, ← ih]

private theorem w746259 {A : ℕ → ℕ} (hA : Computable A) {s G P : α → ℕ}
    (hs : Computable s) (hG : Computable G) (hP : Computable P) :
    Computable fun a => w150389 A (s a) (G a) (P a) := by
  unfold w150389
  have hs1 := w598181 hs (Computable.const 1)
  exact w914910 (w889276 (w914910 (w914910 (Computable.const 2)
    (w889276 hG hs1)) (w889276 hP hs1)) (w015761 hA hs)) hG

private theorem w077406 {A : ℕ → ℕ} (hA : Computable A) {s L H : α → ℕ}
    (hs : Computable s) (hL : Computable L) (hH : Computable H) :
    Computable fun a => w942959 A (s a) (L a) (H a) := by
  unfold w942959
  have hF := w062183 hL hH
  exact w598181 (w598181 hF (w661826 hF))
    (w914910 (w598181 hs (Computable.const 2))
      (w746259 hA hs (w147545 hL hH)
        (w598181 hH (Computable.const 1))))

private theorem w426348 {A : ℕ → ℕ} (hA : Computable A) {s L H : α → ℕ}
    (hs : Computable s) (hL : Computable L) (hH : Computable H) :
    Computable fun a => w577844 A (s a) (L a) (H a) := by
  unfold w577844
  have w119855 := w598181 hH (Computable.const 1)
  exact w598181 w119855 (w914910 (w914910 hs w119855)
    (w889276 w119855 (w077406 hA hs hL hH)))

theorem w266903 : w790522 := by
  intro A hA
  have hs : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hL : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hD : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hH : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  unfold w451601
  have hF := w062183 hL hH
  exact w598181 (w598181 (w077406 hA hs hL hH) hF)
    (w914910 (w914910 hL hF) (w598181 (w426348 hA hs hL hH)
      (w914910 (w914910 hD (w598181 hH (Computable.const 1))) hF)))

end w439130.v447140.v804606
