module

public import P.M22454
public import P.M89775

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace w151658
open v747052.Sub w322504 w042289
variable {K : Type} [Field K] {M : w322504.{0} K}

section Directed
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Nonempty J]

theorem w582019 (t : Matrix κ ι K) {A : J → M.Sub κ} (h : Directed (· ≤ ·) A) :
    v663963 t (⨆ j, A j : M.Sub κ) = (⨆ j, (A j).v663963 t : M.Sub ι) := by
  refine w694147.w285800 (L := M.Sub κ) (L' := M.Sub ι) (f := v663963 t) (fun _ _ => v698166 t)
    (C := 1) (fun x y hxy => ?_) h
  rw [one_mul, w230914, w230914, w230914, w230914, ← w462199 hxy,
    ← w462199 (v698166 t hxy)]
  exact ENNReal.toReal_mono (w306537 _ _) (M.w623030 t x y)

theorem w566828 {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, w553964 (A j) ≤ c) :
    w553964 (⨆ j, A j : M.Sub ι) ≤ c :=
  (w694147.w377091 (L := M.Sub ι) h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive w250793 : K[X] → ℕ → Prop
  | one : w250793 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : w250793 q m → w250793 ((C α * X + C β) * q) (m + 1)

theorem w250793.v951357 {q : K[X]} {m : ℕ} (h : w250793 q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | cons _ _ ih => exact natDegree_mul_le.trans ((add_le_add (w949625 _ _) ih).trans_eq (add_comm _ _))

theorem w250793.mul {q q' : K[X]} {m m' : ℕ} (h : w250793 q m) (h' : w250793 q' m') : w250793 (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => exact mul_assoc _ _ q' ▸ ih.cons h₀

theorem w632414 {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    w250793 (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using w250793.one
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    exact (ih _ fun i => hl i.succ).cons (hl 0)

theorem w250793.w137291 {q : K[X]} {m : ℕ} (h : w250793 q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ _ _ _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, Fin.cases h₀ hl, by simp [Fin.prod_univ_succ]⟩

section w326995
variable {a : w889322 M}

abbrev w846294 (K : Type) [Field K] := {x : K[X] × ℕ // w250793 x.1 x.2}

instance : Nonempty (w846294 K) := ⟨⟨(1, 0), .one⟩⟩

def w688782 (a : w889322 M) (e : ℕ) (x : w846294 K) : M.Sub (Fin e) := (a (e + x.1.2)).v663963 (w165934 x.1.1 e (e + x.1.2))

theorem w540107 (a : w889322 M) (e : ℕ) : a.w002886 e = ⨆ x, w688782 a e x := by
  refine le_antisymm (iSup_le fun m => iSup₂_le fun l hl => le_iSup (w688782 a e) ⟨(_, m), w632414 l hl⟩)
    (iSup_le fun x => ?_)
  obtain ⟨l, hl, hx⟩ := x.2.w137291
  exact le_iSup_of_le x.1.2 (le_iSup₂_of_le l hl (by rw [w688782, hx]))

theorem w750876 {q : K[X]} {m e e' : ℕ} (h : w250793 q m) (he : e' = e + m) :
    (a e').v663963 (w165934 q e e') ≤ a.w002886 e := by
  subst he
  exact w540107 a e ▸ le_iSup (w688782 a e) ⟨(q, m), h⟩

theorem w999519 (a : w889322 M) (e : ℕ) : a e ≤ a.w002886 e := by
  simpa [w672041] using w750876 (a := a) (e := e) (e' := e) w250793.one rfl

theorem w805633 (h : a.v813164) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').v663963 (w165934 q e e') ≤ (a e'').v663963 (w165934 (q' * q) e e'') := by
  rw [← w250377 q' hq, ← v915491]
  exact v698166 _ (w122697.1 (w487153 h fun j hj => by omega))

theorem w797653 (h : a.v813164) (e : ℕ) : Directed (· ≤ ·) (w688782 a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have d := hq.v951357
  have d' := hq'.v951357
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, w805633 h ?_ ?_, ?_⟩
  · simp only at *
    omega
  · simp only at *
    omega
  · simp only [w688782, mul_comm q' q] at *
    exact w805633 h (by omega) (by omega)

theorem w091628 (h : a.v813164) : a.w002886.v795985 := fun α β e h₀ => by
  have hl : (C α * X + C β).natDegree + e ≤ e + 1 := by
    have := w949625 α β
    omega
  have lin : w250793 (C α * X + C β) 1 := by simpa using w250793.one.cons h₀
  rw [w540107 a (e + 1), w582019 _ (w797653 h _)]
  simp only [w688782, v915491, w132857, w250377 _ hl]
  refine le_antisymm (iSup_le fun x => w750876 (x.2.mul lin) (add_assoc _ _ _)) ?_
  rw [w540107]
  refine iSup_mono fun x => ?_
  have d := x.2.v951357
  have := w949625 α β
  rw [mul_comm x.1.1]
  exact w805633 h (by omega) (by omega)

end w326995

theorem w389757 {J : Type} [Fintype J] (S : M.Sub Unit) : (w264436 fun _ : J => S) = S.pow J :=
  w998530 fun x => (w380618 _ x).trans v998217.symm

theorem w878201 (S : M.Sub Unit) : w889322.v795985 fun e => w264436 fun _ : Fin e => S := fun α β e h₀ => by
  simp only [w389757]
  refine le_antisymm ?_ (w122697.1 (w458927 _ S))
  obtain ⟨s, hs⟩ := w915827
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h₀)) e
  calc v663963 (w271316 α β e) (S.pow _) ≤ v663963 (w271316 α β e) (v663963 s (S.pow _)) :=
        v698166 _ (w122697.1 (w458927 s S))
    _ = S.pow _ := by rw [v915491, hs, v747052.Sub.w814341]

theorem w972376 (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    w741098 g (e + 1) * w271316 α β e =
      w271316 (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * w741098 g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * w881701 g 0 + C β * w881701 g 1 := by
    simp only [w881701, map_add, map_mul]
    ring
  rw [w132857 (α * g 0 0 + β * g 1 0), hl]
  refine Eq.trans ?_ (w884667 _ (w710165 g) (e + 1)).symm
  ext i j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [w267981, w741098, w270753, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem w833791 (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (w741098 (γ : Matrix (Fin 2) (Fin 2) K) e) = A.v663963 (w741098 (γ⁻¹ : GL (Fin 2) K) e) :=
  w922803 (by rw [← w582074, Units.inv_mul, w593872])
    (by rw [← w582074, Units.mul_inv, w593872]) A

theorem w156454 (γ : GL (Fin 2) K) {a : w889322 M} (h : a.v795985) :
    w889322.v795985 fun e => (a e).v663963 (w741098 (γ : Matrix (Fin 2) (Fin 2) K) e) := fun α β e h₀ => by
  rw [v915491, w972376, ← v915491, h]
  intro h₁
  have h₂ : Matrix.vecMul ![α, β] (γ : Matrix (Fin 2) (Fin 2) K) = 0 := by
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h₁
    ext i
    fin_cases i <;> simpa [Matrix.vecMul, dotProduct]
  have h₃ := Matrix.eq_zero_of_vecMul_eq_zero γ.det_ne_zero h₂
  exact h₀ (Prod.ext (congrFun h₃ 0) (congrFun h₃ 1))

theorem w696362 (γ : GL (Fin 2) K) {a : w889322 M} (h : a.v795985) :
    w889322.v795985 fun e => (a e).map (w741098 (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [w833791] using w156454 γ⁻¹ h

end w151658
end w904492
end w357961
