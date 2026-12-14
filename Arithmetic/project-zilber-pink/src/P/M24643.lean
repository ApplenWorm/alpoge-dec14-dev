import P.M43175
import P.M67296
import P.M40992

set_option autoImplicit false
noncomputable section
namespace w581521.w441269
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : w719592 r} {s : Finset (w719592 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {n : ℕ} {g : Fin n → Fin r} {a b k : Fin (n + 1)} {p q : s}

variable (g) in
def w614456 (k : Fin (n + 1)) : w719592 r := ∑ i with i.1 < k.1, Pi.single (g i) 1
variable (A ϖ g) in
def v157470 (m : w719592 r) : Finset (Fin (n + 1)) := {k | ∃ l, w614456 g k ⬝ᵥ wt A ϖ m < w614456 g l ⬝ᵥ wt A ϖ m}
variable (s g) in
def w219439 (a b : Fin (n + 1)) : w892880 s := of fun p q => if q.1 = p.1 + (w614456 g b - w614456 g a) then 1 else 0
variable (s g) in
def w139207 (m : w719592 r) : Matrix s (Fin (n + 1)) ℂ := of fun p k => if p.1 = m + w614456 g k then 1 else 0
variable (A ϖ s g) in
def v071449 {R : Type} [CommRing R] (x : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix s s R := of fun p q =>
  if ∀ j ∉ univ.image g, p.1 j = q.1 j then w544947 x (v157470 A ϖ g p) (v157470 A ϖ g q) else 0
theorem w947562 : w614456 g 0 = 0 := by simp [w614456]
theorem w254176 (i : Fin n) : w614456 g i.succ - w614456 g i.castSucc = Pi.single (g i) 1 := by
  rw [w614456, w614456, show univ.filter (fun j : Fin n => j.1 < i.succ.1) = insert i (univ.filter fun j => j.1 < i.castSucc.1) from
    Finset.ext fun j => by simp [Fin.ext_iff]; omega, sum_insert (by simp), add_sub_cancel_right]
theorem w770147 : ∀ j ∉ univ.image g, (w614456 g b - w614456 g a) j = 0 := fun j h => by
  simp [w614456, Pi.single_eq_of_ne fun e : j = g _ => h (e ▸ mem_image_of_mem g (mem_univ _))]
theorem w849160 {m m' : w719592 r} (h : ∀ i, wt A ϖ m (g i) = wt A ϖ m' (g i)) : v157470 A ϖ g m = v157470 A ϖ g m' := by
  simp only [v157470, w614456, sum_dotProduct, single_dotProduct, h]
theorem w170330 : (w219439 s g a b)ᵀ = w219439 s g b a := Matrix.ext fun p q => if_congr (by grind) rfl rfl
theorem w835834 {d d' : s → ℂ} (h : ∀ p q : s, q.1 = p.1 + (w614456 g b - w614456 g a) → d q = d' p) :
    w219439 s g a b * diagonal d = diagonal d' * w219439 s g a b := w337623 fun p q n => h p q (ite_ne_right_iff.1 n).1

variable (w : w977970 A ϖ s col) (c : A.submatrix g g = CartanMatrix.A n)
include w
theorem w139498 (i : Fin n) : w248530 A ϖ s col (Pi.single (g i) 1) = w219439 s g i.castSucc i.succ := Matrix.ext fun p q => by
  rw [w.w101976, w219439, w254176]; rfl
theorem w890721 (h : v393366 a b) : w219439 s g a b ∈ v817012 A ϖ s col (univ.image g) ∧ w219439 s g a b * w219439 s g a b = 0 := by
  have e := fun i => w.w093693 (mem_image_of_mem g (mem_univ i))
  rcases h with h | h
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = a ∧ i.succ = b := ⟨⟨a, by omega⟩, rfl, Fin.ext h⟩
    exact w139498 w i ▸ ⟨w598701 (e i), (w.w695273 (e i)).2.2⟩
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = b ∧ i.succ = a := ⟨⟨b, by omega⟩, rfl, Fin.ext h⟩
    rw [← w170330, ← transpose_mul, ← w139498 w i, (w.w695273 (e i)).2.2]
    exact ⟨w.w764670 (e i), rfl⟩
theorem w071588 {C : w892880 s} (h : ∀ a b, a ≠ b → C * w219439 s g a b = w219439 s g a b * C) : w145145 (v817012 A ϖ s col (univ.image g)) C := fun _ m =>
  sub_eq_zero.1 (mem_lowerBounds.1 w.v540313.2 (w504903 C ⊥) ⟨fun _ u _ v => have := And.intro (sub_eq_zero.1 u) (sub_eq_zero.1 v)
    sub_eq_zero.2 (Commute.sub_right (.mul_right this.1 this.2) (.mul_right this.2 this.1)), forall_mem_image.2 fun i _ => by
      rw [w139498 w, w170330]
      exact ⟨sub_eq_zero.2 (h _ _ i.castSucc_lt_succ.ne), sub_eq_zero.2 (h _ _ i.castSucc_lt_succ.ne')⟩⟩ m)
include c
theorem w861405 (k l : Fin (n + 1)) : w614456 g k ⬝ᵥ A *ᵥ w614456 g l =
    1 - (if k = 0 then 1 else 0) - (if l = 0 then 1 else 0) + if k = l then 1 else 0 := by
  induction k using Fin.induction with
  | zero => simp [w947562, eq_comm]
  | succ i ih =>
    rw [eq_add_of_sub_eq (w254176 i), add_dotProduct, ih, w.w685942]
    clear ih
    induction l using Fin.induction with
    | zero => simp [w947562]
    | succ j ih =>
      rw [eq_add_of_sub_eq (w254176 j), add_dotProduct, show Pi.single (g j) 1 ⬝ᵥ A *ᵥ Pi.single (g i) 1 = CartanMatrix.A n j i by
        simp [← c]]
      simp only [CartanMatrix.A, of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_zero] at ih ⊢
      grind
theorem w633947 (h : a ≠ b) : w816339 A (univ.image g) (w614456 g b - w614456 g a) :=
  ⟨by simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, w861405 w c]; grind, w770147⟩
theorem w580768 (h : m ∈ s) (a b : Fin (n + 1)) : w614456 g b ⬝ᵥ wt A ϖ m - w614456 g a ⬝ᵥ wt A ϖ m =
    (if a ∈ v157470 A ϖ g m then 1 else 0) - if b ∈ v157470 A ϖ g m then 1 else 0 := by
  have k : ∀ a b, w614456 g b ⬝ᵥ wt A ϖ m - w614456 g a ⬝ᵥ wt A ϖ m ≤ 1 := fun a b => (eq_or_ne a b).elim (by simp [·])
    fun e => (sub_dotProduct _ _ _).symm.trans_le (w.up (w633947 w c e) h).2.2
  simp only [v157470, mem_filter, mem_univ, true_and]
  split_ifs with u v v
  · obtain ⟨⟨x, u⟩, y, v⟩ := And.intro u v
    linarith [k a y, k b x]
  · obtain ⟨x, u⟩ := u
    linarith [k a b, not_lt.1 (not_exists.1 v x)]
  · obtain ⟨x, v⟩ := v
    linarith [k b a, not_lt.1 (not_exists.1 u x)]
  · linarith [not_lt.1 (not_exists.1 u b), not_lt.1 (not_exists.1 v a)]
theorem w236289 (h : m ∈ s) (i : Fin n) : wt A ϖ m (g i) =
    (if i.castSucc ∈ v157470 A ϖ g m then 1 else 0) - if i.succ ∈ v157470 A ϖ g m then 1 else 0 := by
  rw [← w580768 w c h, ← sub_dotProduct, w254176, single_dotProduct, one_mul]
theorem w898987 (h : m ∈ s) (e : a ≠ b) : m + (w614456 g b - w614456 g a) ∈ s ↔ a ∈ v157470 A ϖ g m ∧ b ∉ v157470 A ϖ g m := by
  rw [(w.up (w633947 w c e) h).1, sub_dotProduct, w580768 w c h]
  grind
theorem w566976 (h : m ∈ s) (e : a ≠ b) (h' : m + (w614456 g b - w614456 g a) ∈ s) :
    v157470 A ϖ g (m + (w614456 g b - w614456 g a)) = insert b ((v157470 A ϖ g m).erase a) := Finset.ext fun k => by
  have a1 := (w898987 w c h e).1 h'
  have a2 := (w898987 w c h' e.symm).1 (by simpa [add_assoc] using h)
  have a3 := w580768 w c h' k a
  have w560602 := w580768 w c h k a
  simp only [w.w354588, mulVec_sub, dotProduct_sub, w861405 w c] at a3
  grind
theorem w323197 (h : m ∈ s) (e : v157470 A ϖ g m = {a}) (b : Fin (n + 1)) :
    m + (w614456 g b - w614456 g a) ∈ s ∧ v157470 A ϖ g (m + (w614456 g b - w614456 g a)) = {b} := by
  by_cases q : a = b
  · simpa [← q] using ⟨h, e⟩
  have := (w898987 w c h q).2 (by simp [e, Ne.symm q])
  exact ⟨this, by simp [w566976 w c h q this, e]⟩
theorem w990885 : v071449 A ϖ s g (1 : Matrix _ _ ℂ) = 1 := Matrix.ext fun p q => by
  rw [v071449, of_apply, w952067, ← ite_and, one_apply]
  refine if_congr ⟨fun h => Subtype.ext (sub_eq_zero.1 (w.w999366 (fun j u => sub_eq_zero.2 (h.1 j u)) (forall_mem_image.2 fun i _ => ?_))),
    fun h => h ▸ ⟨fun _ _ => rfl, rfl⟩⟩ rfl rfl
  simpa [w236289 w c p.2, w236289 w c q.2, h.2] using (w.v489123 (v := Pi.single (g i) 1) q p).symm
theorem w384479 (h : v393366 a b) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℂ) :
    v071449 A ϖ s g (x * transvection a b t) = v071449 A ϖ s g x * (1 + t • w219439 s g a b) := Matrix.ext fun p q => by
  have e : b ≠ a := by rintro rfl; simp [v393366] at h
  rw [mul_add, mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, ← w170330, mul_apply]
  simp only [v071449, of_apply, w204711 h, ← w898987 w c q.2 e, transpose_apply, w219439]
  by_cases u : q.1 + (w614456 g a - w614456 g b) ∈ s
  · rw [sum_eq_single ⟨_, u⟩ (fun k _ n => by rw [if_neg (mt Subtype.ext n), mul_zero]) (by simp), w566976 w c q.2 e u]
    simp +contextual only [u, Pi.add_apply, w770147, if_true, add_zero, not_false_eq_true]
    split_ifs <;> simp
  · rw [sum_eq_zero fun k _ => by rw [if_neg (ne_of_mem_of_not_mem k.2 u), mul_zero]]
    simp [u]
variable (h : m ∈ s) (e : v157470 A ϖ g m = {0})
include h e
theorem v381367 (k : Fin (n + 1)) : m + w614456 g k ∈ s ∧ v157470 A ϖ g (m + w614456 g k) = {k} := by simpa [w947562] using w323197 w c h e k
theorem w734432 {κ : Type} (M : Matrix κ s ℂ) (i : κ) (k : Fin (n + 1)) : (M * w139207 s g m) i k = M i ⟨_, (v381367 w c h e k).1⟩ := by
  rw [mul_apply, sum_eq_single ⟨_, (v381367 w c h e k).1⟩ (fun k _ n => by simp [w139207, mt Subtype.ext n]) (by simp)]
  simp [w139207]
theorem w469781 : (w139207 s g m)ᵀ * w139207 s g m = 1 := Matrix.ext fun k l => (w734432 w c h e _ k l).trans (if_congr ⟨fun u => singleton_injective
  ((v381367 w c h e k).2.symm.trans ((congrArg _ u.symm).trans (v381367 w c h e l).2)), fun u => u ▸ rfl⟩ rfl rfl)
theorem w375998 (u : a ≠ b) : w219439 s g a b * w139207 s g m = w139207 s g m * single a b (1 : ℂ) := Matrix.ext fun p l => by
  rw [w734432 w c h e, w219439, of_apply]
  by_cases v : l = b
  · rw [v, mul_single_apply_same, mul_one]
    exact if_congr (by grind) rfl rfl
  · rw [mul_single_apply_of_ne _ _ _ _ _ v]
    refine if_neg fun z => v (mem_singleton.1 ((v381367 w c h e l).2 ▸ ((w898987 w c (v381367 w c h e l).1 u.symm).1 ?_).1)).symm
    simp [show m + w614456 g l = _ from z, add_assoc]

end w581521.w441269
