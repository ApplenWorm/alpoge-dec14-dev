module
public import P.M54080
public import P.M52345
public import P.M50662

@[expose] public section

namespace w387988

variable {α : Type} [Primcodable α]

private theorem w252459 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem w598181 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem w914910 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem w889276 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  w252459.to_comp.comp hf hg

private theorem w101003 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem w149688 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem w937214 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

private theorem w778678 {f : α → ℕ} (hf : Computable f) (a b : ℕ) :
    Computable fun x => a * f x + b :=
  w598181 (w914910 (Computable.const a) hf) (Computable.const b)

private theorem w708139 {f : α → ℕ} (hf : Computable f) :
    Computable fun x => 2 ^ (f x * (f x - 1) / 2) :=
  w889276 (Computable.const 2)
    (w937214 (w914910 hf (w149688 hf (Computable.const 1)))
      (Computable.const 2))

private theorem w329049 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (w235752 K) :=
  show Computable fun m : ℕ => 3888 * max (K (3 * m + 7)) 1 ^ 2 from
    w914910 (Computable.const 3888)
      (w889276 (w101003 (hK.comp (w778678 Computable.id 3 7))
        (Computable.const 1)) (Computable.const 2))

private theorem w434041 (d s : ℕ) : Computable (w290991 d s) :=
  show Computable fun k : ℕ => 2 ^ (k * (k - 1) / 2) * (d * s) ^ k from
    w914910 (w708139 Computable.id)
      (w889276 (Computable.const _) Computable.id)

private theorem w646725 {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) (hR : Computable R) (t : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ => w801238 C P R t p.1 p.2.1 p.2.2 := by
  have hm : Computable fun p : ℕ × ℕ × ℕ => 2 * p.2.2 + 1 :=
    w778678 (Computable.snd.comp Computable.snd) 2 1
  exact w914910 (w914910 (w914910 (hC.comp Computable.fst hm)
    (Computable.const _)) (hP.comp hm)) (hR.comp (Computable.fst.comp Computable.snd))

private theorem w330249 (m l : ℕ) {C : ℕ → ℕ → ℕ} {P : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) : Computable (w047993 m l C P) := by
  have hm : Computable fun n : ℕ => 4 * n + 3 := w778678 Computable.id 4 3
  exact w914910 (w914910 (w914910 (Computable.const _)
    (w889276 (w598181 Computable.id (Computable.const 1)) (Computable.const 2)))
    (hC.comp (Computable.const 0) hm)) (hP.comp hm)

private theorem w341937 {S : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) (d : ℕ) :
    Computable₂ (w423620 S d) := by
  have hS' : Computable fun p : ℕ × ℕ => S p.1 0 p.2 :=
    hS.comp (Computable.pair Computable.fst (Computable.pair (Computable.const 0) Computable.snd))
  exact w914910 (w914910 (w708139 Computable.fst) hS')
    (w889276 (Computable.const _) (w149688 Computable.fst (Computable.const 1)))

private theorem w470428 (d : ℕ) :
    Computable (w064432 d) :=
  w914910 (w708139 Computable.id)
    (w889276 (Computable.const _) (w149688 Computable.id (Computable.const 1)))

private theorem w507197 (m l : ℕ) {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) (hR : Computable R) (t : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ => w869483 m l C P R t p.1 p.2.1 p.2.2 :=
  w598181 (w598181 (Computable.const 1) (w646725 hC hP hR t))
    ((w330249 m l hC hP).comp (Computable.snd.comp Computable.snd))

private theorem w374953 {D : ℕ → ℕ} (hD : Computable D) :
    Computable (w753915 D) :=
  w914910 hD (Computable.const _)

private theorem w954385 {S : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ => w969248 S p.1 p.2.1 p.2.2 :=
  w914910 hS (Computable.const _)

theorem w996204 : w661954 := by
  intro K hK
  have hC : Computable₂ w890315 := w679277.2.1
  have hP := w329049 hK
  have hR : Computable (w188810 K) := w434041 _ _
  have hS : Computable fun p : ℕ × ℕ × ℕ => w104436 K p.1 p.2.1 p.2.2 :=
    w646725 hC hP hR _
  exact ⟨hS, w330249 _ _ hC hP, w341937 hS _, hR,
    w470428 _, w507197 _ _ hC hP hR _,
    w374953 (w060737.2.2.2 K hK),
    w954385 hS⟩

end w387988
