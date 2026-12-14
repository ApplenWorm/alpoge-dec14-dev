module
public import P.M03602
public import P.M57606

@[expose] public section

namespace w439130.w611278

variable {α β : Type} [Primcodable α] [Primcodable β]

@[fun_prop] private theorem w884754 {f : α → List β} {n : α → ℕ} (hf : Computable f)
    (hn : Computable n) : Computable fun a => (f a).take (n a) :=
  Primrec.list_take.to_comp.comp hn hf

@[fun_prop] private theorem w085227 [BEq β] [LawfulBEq β] {f g : α → β}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a == g a := by
  classical
  exact (w557926.v947633 (w557926.w432057 hf hg) (Computable.const true) (Computable.const false)).of_eq
    fun a => by
    by_cases h : f a = g a <;> simp [h]

@[fun_prop] private theorem w324587 {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a && g a :=
  Primrec.and.to_comp.comp hf hg

@[fun_prop] private theorem w149972 {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a || g a :=
  Primrec.or.to_comp.comp hf hg

@[fun_prop] private theorem w525583 {f : α → Bool} (hf : Computable f) :
    Computable fun a => !f a :=
  Primrec.not.to_comp.comp hf

@[fun_prop] private theorem w346466 {f : α → List β} {h : α → β → Bool}
    (hf : Computable f) (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).all (h a) :=
  (w557926.foldr hf (h := fun a b r => h a b && r) (s := fun _ => true) (by fun_prop)
    (by fun_prop)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] private theorem w243823 {f : α → List ℕ} {x : α → ℕ}
    (hf : Computable f) (hx : Computable x) : Computable fun a => (f a).contains (x a) :=
  (w557926.foldr hf (h := fun a b r => (x a == b) || r) (s := fun _ => false) (by fun_prop)
    (by fun_prop)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; simp [Bool.beq_eq_decide_eq]

@[fun_prop] private theorem w085207 {i j : α → ℕ} {f g : α → β} (hi : Computable i)
    (hj : Computable j) (hf : Computable f) (hg : Computable g) :
    Computable fun a => if i a = j a then f a else g a :=
  w557926.v947633 (w557926.w432057 hi hj) hf hg

@[fun_prop] private theorem w598181 {f g : α → w310290} (hf : Computable f)
    (hg : Computable g) : Computable fun a => w310290.add (f a) (g a) :=
  Computable.list_append.comp hf hg

@[fun_prop] private theorem w616880 {f : α → w310290} (hf : Computable f) :
    Computable fun a => w310290.v480196 (f a) := by
  unfold w310290.v480196; fun_prop

@[fun_prop] private theorem w065742 {f g : α → List ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => w310290.w411129 (f a) (g a) := by
  unfold w310290.w411129; fun_prop

@[fun_prop] private theorem w914910 {f g : α → w310290} (hf : Computable f)
    (hg : Computable g) : Computable fun a => w310290.mul (f a) (g a) := by
  unfold w310290.mul; fun_prop

@[fun_prop] private theorem w392953 {f : α → ℤ} (hf : Computable f) :
    Computable fun a => w310290.const (f a) := by
  unfold w310290.const; fun_prop

private theorem w695230 (p : w310290) (k : ℕ) :
    w310290.pow p k = (w310290.mul p)^[k] (w310290.const 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

@[fun_prop] private theorem w889276 {f : α → w310290} {k : α → ℕ} (hf : Computable f)
    (hk : Computable k) : Computable fun a => w310290.pow (f a) (k a) :=
  (w557926.iterate (h := fun a => w310290.mul (f a)) (by fun_prop) hk
    (w392953 (Computable.const 1))).of_eq fun a => (w695230 _ _).symm

@[fun_prop] private theorem w641483 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => w310290.v910903 (f a) := by
  unfold w310290.v910903; fun_prop

@[fun_prop] private theorem w853398 {i : α → ℕ} {f : α → w310290} (hi : Computable i)
    (hf : Computable f) : Computable fun a => w310290.v282541 (i a) (f a) := by
  unfold w310290.v282541; fun_prop

@[fun_prop] private theorem w822282 {n : α → ℕ} {f : α → w310290} (hn : Computable n)
    (hf : Computable f) : Computable fun a => w310290.trunc (n a) (f a) := by
  unfold w310290.trunc; fun_prop

@[fun_prop] private theorem w395088 {f : α → List (w310290 × w310290)}
    (hf : Computable f) : Computable fun a => w310290.w004896 (f a) := by
  unfold w310290.w004896; fun_prop

@[fun_prop] private theorem w132715 {f : α → List ℤ} (hf : Computable f) :
    Computable fun a => w310290.v423472 (f a) := by
  unfold w310290.v423472; fun_prop

@[fun_prop] private theorem w259377 {n : α → ℕ} {l : α → List ℤ}
    {f : α → w310290} (hn : Computable n) (hl : Computable l) (hf : Computable f) :
    Computable fun a => w310290.w352812 (n a) (l a) (f a) := by
  unfold w310290.w352812; fun_prop

@[fun_prop] private theorem w429191 {n : α → ℕ} {f : α → w310290} {e : α → List ℕ}
    (hn : Computable n) (hf : Computable f) (he : Computable e) :
    Computable fun a => w310290.w112503 (n a) (f a) (e a) := by
  unfold w310290.w112503; fun_prop

@[fun_prop] private theorem w628438 {n : α → ℕ} {f g : α → w310290} (hn : Computable n)
    (hf : Computable f) (hg : Computable g) :
    Computable fun a => w310290.w437927 (n a) (f a) (g a) := by
  unfold w310290.w437927; fun_prop

@[fun_prop] private theorem w780734 {n : α → ℕ} {ok : α → ℕ → Bool}
    {f : α → w310290} (hn : Computable n) (w112801 : Computable fun x : α × ℕ => ok x.1 x.2)
    (hf : Computable f) : Computable fun a => w310290.w045376 (n a) (ok a) (f a) := by
  unfold w310290.w045376; fun_prop

@[fun_prop] private theorem w497613 {n : α → ℕ} {f : α → w310290} (hn : Computable n)
    (hf : Computable f) : Computable fun a => w310290.size (n a) (f a) := by
  unfold w310290.size; fun_prop

theorem w661263 : w669227 :=
  ⟨w598181 Computable.fst Computable.snd, w616880 Computable.id,
    w914910 Computable.fst Computable.snd, w889276 Computable.fst Computable.snd,
    w392953 Computable.id, w641483 Computable.id,
    w853398 Computable.fst Computable.snd, w822282 Computable.fst Computable.snd,
    w395088 Computable.id, by fun_prop, by fun_prop, by fun_prop,
    w497613 Computable.fst Computable.snd⟩

end w439130.w611278

