module

public import P.M01257
public import P.M58930

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701.w086414

section w206673
variable {k : Type} [Field k] [DecidableEq k]

theorem w827918 (γ : GL (Fin 2) k) {N : Finset (OnePoint k)} (hN : ∀ v ∈ N, γ • v ∈ N)
    (hγ : ∀ v ∈ N, γ • γ • v = v) {a : ℕ} (ha : Even a) {f g : k[X]} (h : IsCoprime f g)
    (hpos : 0 < w203314 (fun _ => a) N f g) (s : OnePoint k) : γ • w689577 f g (γ • s) = w689577 f g s := by
  obtain ⟨h₁, e₁, v₁⟩ := w106976 γ (fun _ => a) N id (fun v => γ • v) h
  obtain ⟨h₂, e₂, v₂⟩ := w429592 γ (fun _ => a) N id (fun v => γ • v) h₁
  set f₁ := w458668 γ (w555703 f g) f
  set g₁ := w458668 γ (w555703 f g) g
  set f₂ := C (γ 1 0) * g₁ + C (γ 1 1) * f₁
  set g₂ := C (γ 0 0) * g₁ + C (γ 0 1) * f₁
  have e₃ : w203314 (fun _ => a) N f₂ g₂ = w057002 (fun _ => a) N id (fun v => γ • γ • v) f₂ g₂ := by
    simp only [w203314, w057002, id]
    congr 1
    exact Finset.sum_congr rfl fun v w573381 => by rw [hγ v w573381]
  have e₄ : w057002 (fun _ => a) N (fun v => γ • id v) (fun v => γ • v) f g = w203314 (fun _ => a) N f g := by
    simp only [w203314, w057002, id]
    congr 1
    exact Finset.sum_nbij' (fun v => γ • v) (fun v => γ • v) hN hN hγ hγ fun _ _ => rfl
  have e : w203314 (fun _ => a) N f₂ g₂ = w203314 (fun _ => a) N f g := by rw [e₃, e₂, e₁, e₄]
  have w789555 := w556195 h₂ h (w402231 (fun _ => ha) h₂ h (e ▸ hpos) hpos)
  rw [← v₁, ← v₂, w789555]

def v754757 (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of, show (4 : k) * -4 - -12 * 1 = -(2 * 2) by ring]
    exact neg_ne_zero.2 (mul_ne_zero h2 h2))

theorem w643522 (h2 : (2 : k) ≠ 0) {s t : k} (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    v754757 h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := fun e => hs (by linear_combination e)
  rw [OnePoint.smul_some_eq_ite]
  simp only [v754757, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, hs', ite_false]
  rw [OnePoint.coe_eq_coe, div_eq_iff hs']
  linear_combination e

theorem w456197 (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : v754757 h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite] at hs
    simp [v754757] at hs
  | coe s =>
    rw [OnePoint.smul_some_eq_ite] at hs
    simp only [v754757, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hs
    split_ifs at hs with h0
    · exact absurd hs (OnePoint.infty_ne_coe s)
    rw [OnePoint.coe_eq_coe, div_eq_iff h0] at hs
    have : (s - 6) * (s - 2) = 0 := by linear_combination -hs
    rcases mul_eq_zero.1 this with e | e
    · exact Or.inl (by rw [sub_eq_zero.1 e])
    · exact Or.inr (by rw [sub_eq_zero.1 e])

theorem w947725 (h2 : (2 : k) ≠ 0) : v754757 h2 • ((0 : k) : OnePoint k) = (3 : k) :=
  w643522 h2 (fun e => mul_ne_zero h2 h2 (by linear_combination -e)) (by ring)

theorem w737301 (h2 : (2 : k) ≠ 0) : v754757 h2 • ((3 : k) : OnePoint k) = (0 : k) :=
  w643522 h2 (fun e => one_ne_zero (α := k) (by linear_combination -e)) (by ring)

theorem w363872 (h2 : (2 : k) ≠ 0) : v754757 h2 • ((2 : k) : OnePoint k) = (2 : k) :=
  w643522 h2 (fun e => h2 (by linear_combination -e)) (by ring)

theorem w031266 (h2 : (2 : k) ≠ 0) : v754757 h2 • ((6 : k) : OnePoint k) = (6 : k) :=
  w643522 h2 (fun e => h2 (by linear_combination e)) (by ring)
end w206673

variable {p : ℕ} [Fact p.Prime]

theorem w350660 {v : OnePoint (ZMod p)} :
    v ∈ w070878 p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  simp only [w070878, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl) <;> simp

theorem w918267 (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro e
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e))
  omega

theorem w777147 (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < w203314 (fun _ => a) (w070878 p) f g) :
    w689577 f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      w689577 f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 := w918267 hp
  have hN : ∀ v ∈ w070878 p, v754757 h2 • v ∈ w070878 p ∧ v754757 h2 • v754757 h2 • v = v := by
    intro v w573381
    rcases w350660.1 w573381 with rfl | rfl | rfl <;> simp [w350660, w947725, w363872, w737301]
  have := w827918 (v754757 h2) (fun v w573381 => (hN v w573381).1) (fun v w573381 => (hN v w573381).2) ha h hpos (6 : ZMod p)
  rw [w031266] at this
  exact w456197 h2 this

end w357961.w080701.w086414
