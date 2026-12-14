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
  refine w694147.w285800 (f := fun B : M.Sub κ => (B.v663963 t : M.Sub ι))
    (fun _ _ hxy => v747052.Sub.v698166 t hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ENNReal.toReal_mono (w322504.w306537 x y) (M.w623030 t x y)
  rw [w322504.w377411, w322504.w377411] at h₁
  simp only [w919496.rel, inf_eq_right.2 hxy, inf_eq_right.2 (v747052.Sub.v698166 t hxy)] at h₁
  linarith

theorem w566828 {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, w553964 (A j) ≤ c) :
    w553964 (⨆ j, A j : M.Sub ι) ≤ c :=
  (w694147.w377091 h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive w250793 : K[X] → ℕ → Prop
  | one : w250793 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : w250793 q m → w250793 ((C α * X + C β) * q) (m + 1)

theorem w250793.v951357 {q : K[X]} {m : ℕ} (h : w250793 q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | @cons α β _ q m _ ih => exact natDegree_mul_le.trans (by have := w949625 α β; omega)

theorem w250793.mul {q q' : K[X]} {m m' : ℕ} (h : w250793 q m) (h' : w250793 q' m') : w250793 (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => rw [mul_assoc, ← Nat.add_assoc]; exact ih.cons h₀

theorem w632414 {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    w250793 (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using (w250793.one : w250793 (1 : K[X]) 0)
  | succ m ih => rw [Fin.prod_univ_succ]; exact w250793.cons (hl 0) (ih _ fun i => hl i.succ)

theorem w250793.w137291 {q : K[X]} {m : ℕ} (h : w250793 q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ q m _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, fun i => Fin.cases h₀ hl i, by simp [Fin.prod_univ_succ]⟩

section w326995
variable {a : w889322 M}

abbrev w846294 (K : Type) [Field K] := {x : K[X] × ℕ // w250793 x.1 x.2}

instance : Nonempty (w846294 K) := ⟨⟨(1, 0), w250793.one⟩⟩

def w688782 (a : w889322 M) (e : ℕ) (x : w846294 K) : M.Sub (Fin e) := (a (e + x.1.2)).v663963 (w165934 x.1.1 e (e + x.1.2))

theorem w540107 (a : w889322 M) (e : ℕ) : a.w002886 e = ⨆ x, w688782 a e x := by
  dsimp only [w889322.w002886]
  refine le_antisymm (iSup_le fun m => iSup_le fun l => iSup_le fun hl => ?_) (iSup_le ?_)
  · exact le_iSup (w688782 a e) ⟨(_, m), w632414 l hl⟩
  · rintro ⟨⟨q, m⟩, hq⟩
    obtain ⟨l, hl, rfl⟩ := w250793.w137291 (q := q) (m := m) hq
    exact le_iSup_of_le m (le_iSup_of_le l (le_iSup_of_le hl le_rfl))

theorem w750876 {q : K[X]} {m e e' : ℕ} (h : w250793 q m) (he : e' = e + m) :
    (a e').v663963 (w165934 q e e') ≤ a.w002886 e := by
  subst he
  rw [w540107]
  exact le_iSup (w688782 a e) ⟨(q, m), h⟩

theorem w999519 (a : w889322 M) (e : ℕ) : a e ≤ a.w002886 e := by
  have h := w750876 (a := a) (w250793.one (K := K)) (Nat.add_zero e).symm
  rwa [w672041, v747052.Sub.w814341] at h

theorem w805633 (h : a.v813164) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').v663963 (w165934 q e e') ≤ (a e'').v663963 (w165934 (q' * q) e e'') := by
  rw [← w250377 q' hq e'', ← v747052.Sub.v915491]
  exact v747052.Sub.v698166 _ (v747052.Sub.w122697.1 (w487153 h fun j hj => by omega))

theorem w797653 (h : a.v813164) (e : ℕ) : Directed (· ≤ ·) (w688782 a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have : q.natDegree ≤ m := hq.v951357
  have : q'.natDegree ≤ m' := hq'.v951357
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, ?_, ?_⟩ <;> dsimp only [w688782]
  · exact w805633 h (by omega) (by omega)
  · simp only [mul_comm q' q]
    exact w805633 h (by omega) (by omega)

theorem w091628 (h : a.v813164) : a.w002886.v795985 := by
  intro α β e h₀
  have hle : (C α * X + C β).natDegree + e ≤ e + 1 := by have := w949625 α β; omega
  refine le_antisymm ?_ ?_
  · rw [w540107 a (e + 1), w582019 _ (w797653 h (e + 1))]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    dsimp only [w688782]
    rw [v747052.Sub.v915491, w132857, w250377 (e := e) (e' := e + 1) q hle (e + 1 + m), mul_comm q]
    exact w750876 (hq.cons h₀) (by omega)
  · rw [w540107 a e]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    have := hq.v951357
    dsimp only [w688782] at *
    refine le_trans ?_ (v747052.Sub.v698166 (w271316 α β e) (w750876 (e := e + 1) hq rfl))
    rw [v747052.Sub.v915491, w132857, w250377 (e := e) (e' := e + 1) q hle (e + 1 + m), mul_comm q]
    exact w805633 h (e' := e + m) (by omega) (by omega)

end w326995

theorem w389757 {J : Type} [Fintype J] (S : M.Sub Unit) : (w264436 fun _ : J => S) = S.pow J :=
  v747052.Sub.ext fun x => (w380618 _ x).trans v747052.Sub.v998217.symm

private theorem v532218 {α β : K} (h : (α, β) ≠ 0) : IsCoprime α β := by
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := fun hβ => h (by rw [hα, hβ]; rfl)
    exact ⟨0, β⁻¹, by simp [hβ]⟩
  · exact ⟨α⁻¹, 0, by simp [hα]⟩

theorem w878201 (S : M.Sub Unit) : w889322.v795985 fun e => w264436 fun _ : Fin e => S := by
  intro α β e h₀
  show (w264436 fun _ : Fin (e + 1) => S).v663963 (w271316 α β e) = w264436 fun _ : Fin e => S
  rw [w389757, w389757]
  obtain ⟨s, hs⟩ := w915827 (v532218 h₀) e
  refine le_antisymm ?_ (v747052.Sub.w122697.1 (v747052.Sub.w458927 _ S))
  calc _ = ((S.pow (Fin (e + 1))).v663963 (w271316 α β e)).map (s * w271316 α β e) := by
        rw [hs, v747052.Sub.v117787]
    _ ≤ (S.pow (Fin (e + 1))).map s := by
        rw [← v747052.Sub.v708928]; exact v747052.Sub.v146988 s (v747052.Sub.w122697.2 le_rfl)
    _ = S.pow (Fin e) := v747052.Sub.v836588 hs S

theorem w972376 (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    w741098 g (e + 1) * w271316 α β e =
      w271316 (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * w741098 g e := by
  ext r i
  rw [w267981, w132857,
    show w741098 g e = w270753 (fun j : Fin e => w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j)) e from rfl,
    w884667 _ (w710165 g) (e + 1)]
  simp only [w741098, w270753, Fin.val_succ, Fin.val_castSucc]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add]
  congr 2
  have hi := i.isLt
  obtain ⟨k, hk⟩ : ∃ k, e - 1 - (i : ℕ) = k := ⟨_, rfl⟩
  rw [show e + 1 - 1 - ((i : ℕ) + 1) = k by omega, show e + 1 - 1 - (i : ℕ) = k + 1 by omega, hk]
  simp only [w881701, C_add, C_mul]
  ring

theorem w833791 (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (w741098 (γ : Matrix (Fin 2) (Fin 2) K) e) = A.v663963 (w741098 (γ⁻¹ : GL (Fin 2) K) e) :=
  v747052.Sub.w922803 (by rw [← w582074, Units.inv_mul, w593872])
    (by rw [← w582074, Units.mul_inv, w593872]) A

private theorem w793619 {g : Matrix (Fin 2) (Fin 2) K} (hd : g.det ≠ 0) {α β : K} (h : (α, β) ≠ 0) :
    (α * g 0 0 + β * g 1 0, α * g 0 1 + β * g 1 1) ≠ 0 := by
  rw [Matrix.det_fin_two] at hd
  rw [Ne, Prod.mk_eq_zero] at h ⊢
  rintro ⟨h₁, h₂⟩
  refine h ⟨(mul_eq_zero.1 ?_).resolve_right hd, (mul_eq_zero.1 ?_).resolve_right hd⟩
  · linear_combination g 1 1 * h₁ - g 1 0 * h₂
  · linear_combination g 0 0 * h₂ - g 0 1 * h₁

theorem w156454 (γ : GL (Fin 2) K) {a : w889322 M} (h : a.v795985) :
    w889322.v795985 fun e => (a e).v663963 (w741098 (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  intro α β e h₀
  dsimp only
  rw [v747052.Sub.v915491, w972376, ← v747052.Sub.v915491,
    h _ _ _ (w793619 (Matrix.isUnits_det_units γ).ne_zero h₀)]

theorem w696362 (γ : GL (Fin 2) K) {a : w889322 M} (h : a.v795985) :
    w889322.v795985 fun e => (a e).map (w741098 (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [w833791] using w156454 γ⁻¹ h

end w151658
end w904492
end w357961
