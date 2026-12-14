import P.M89270
import P.M97843
import P.M73985
import P.M35370
import P.M02019

set_option autoImplicit false
noncomputable section
namespace w399838.w930260
open w581521 Polynomial
variable {R : ℕ}
theorem w718058 {q : ℚ} (h : (w943200 q).p R) : w123946 R q := by
  have d : 1 ≤ R := q.den_pos.trans_le h.2
  refine ⟨C (q.den : ℤ) * X - C q.num, fun e => ?_, ?_, fun i => ?_, ?_⟩
  · have := congrArg (coeff · 1) e
    simp only [coeff_sub, coeff_C_mul, coeff_X_one, coeff_C_ne_zero one_ne_zero, mul_one, sub_zero, coeff_zero] at this
    exact q.den_ne_zero (by exact_mod_cast this)
  · exact le_trans (by compute_degree) d
  · have a : (q.num.natAbs : ℤ) ≤ R := Nat.cast_le.2 h.1
    have b : (q.den : ℤ) ≤ R := Nat.cast_le.2 h.2
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> simp_all
  · simp [Rat.den_mul_eq_num]
theorem w448817 {q : ℚ} (h : w123946 R q) : (w943200 q).p R := ⟨by have := (w581521.w011635.w911302 h).1; show q.num.natAbs ≤ R; omega, (w581521.w011635.w911302 h).2⟩
theorem w448644 {σ τ : Type} {A : Matrix σ τ ℚ} : (w943200 A).p R ↔ w599178 R A := ⟨fun h i j => w718058 (h i j), fun h i j => w448817 (h i j)⟩
theorem w428210 {D : w063846} : (w943200 D).p R ↔ w224615 D R := ⟨fun ⟨_, l, a, b, c⟩ => ⟨a.trans l, ⟨b.1.trans l, fun i j k => (b.2 i j k).trans (by exact_mod_cast l)⟩,
  (w920358 _).mono c l⟩, fun h => ⟨R, le_rfl, h⟩⟩
theorem w822039 {n : ℕ} {y : w295602 n ℝ} : (w920358 y).p R ↔ w436018 ℝ R y := ⟨fun h j => h j.1, fun h i => h (i, ())⟩
theorem w758391 {K : Type} [CommRing K] {x : K} {R' : ℕ} (h : w123946 R x) (l : R ≤ R') : w123946 R' x := (w920358 fun _ : Unit => x).mono (fun _ => h) l ()
theorem w904076 {D : w063846} : (w417379 D).p R ↔ w424436.w472791 R D := ⟨fun ⟨s, _, l, J, m, E, r, A, P, a, b, c, d, e, f⟩ => ⟨w428210.1 s, J, m, E, r, A, P, a, b, c, d,
  e.trans (IntermediateField.adjoin.mono _ _ _ fun _ h => ⟨h.1, w758391 h.2 l⟩), fun i => ⟨(w920358 _).mono (f i).1 l, (w920358 _).mono (f i).2 l⟩⟩,
  fun h => ⟨w428210.2 h.1, R, le_rfl, h.2⟩⟩
theorem w826103 {D : w063846} {y t} (h : w424436.w989857 R D y t) : (w065886 D y t).p R := ⟨w904076.2 h.2.1, h.2.2.1, fun i => w448644.2 (h.2.2.2 i)⟩
theorem w248576 {D H : w063846} {t φ c} (h : w424436.w538744 R D t H φ c) : (w381933 H φ c).p R := ⟨w428210.2 h.2.1, w448644.2 h.2.2.1, h.2.2.2⟩
section
variable {D : w063846} {m k : ℕ} {ρ : Fin D.n → w427199 m ℚ} {ψ a e : w427199 m ℚ} {y : w295602 D.n ℝ} {φ : Matrix (Fin D.n) (Fin k) ℚ}
theorem w882453 (h : w424436.w938946 R ρ ψ a y φ e) : (w678417 ρ ψ a φ e).p R := ⟨w448644.2 h.2.1, R, le_rfl, h.2.2⟩
theorem w213868 (u : w926680.w055914 ρ ψ a y φ e) (h : (w678417 ρ ψ a φ e).p R) : w424436.w938946 R ρ ψ a y φ e := let ⟨s, _, l, Ψ, p, q⟩ := h
  ⟨u, w448644.1 s, Ψ, fun i j => ⟨(p i j).1.trans l, fun μ => w758391 ((p i j).2 μ) l⟩, q⟩
end
theorem w787921 {D : w063846} {y t} (h : w424436.w230289 R D y t) : w926680.w230289 D y t ∧ (w430761 D y t).p R := let ⟨m, ρ, ψ, a, z, e, d, s, u⟩ := h
  ⟨⟨m, ρ, ψ, a, z, e, d.1⟩, w826103 d.2, R, le_rfl, m, ρ, ψ, a, z, e, d.1, ⟨w826103 d.2, s.1, fun i => w448644.2 (s.2.1 i), w448644.2 s.2.2.1,
    w448644.2 s.2.2.2.1, fun p => s.2.2.2.2.1 p.1 p.2, fun i => w448644.2 (s.2.2.2.2.2 i)⟩, fun i => let ⟨H, φ, c, y', t', h1, h2, v⟩ := u i
      ⟨H, φ, c, y', t', h1.1, h2.1, ⟨w826103 h2, w248576 h1⟩, fun j => let ⟨H', φ', c', e', g1, g2, w731638, w969539⟩ := v j
        ⟨H', φ', c', e', g1.1, g2, w731638, w969539.1, w248576 g1, w882453 w969539⟩⟩⟩
theorem w298617 {D : w063846} (h : (w943200 D).p R) : w059462.w812906 R D := ⟨(w428210.1 h).2.1.1, fun i j k => by
  simpa [ad, Pi.single_apply] using (w428210.1 h).2.1.2 i j k⟩
abbrev v081207 {F : ℕ → ℕ} (g : w265480 F) : Sc := ⟨F, g.mono, fun R => (w693945.w743159 (j := 1) (by decide)).trans (g.le R)⟩
theorem w433148 (F : ℕ → ℕ) (i : ℕ) : w733626^[i] F = F^[99 ^ i] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply', h, pow_succ, Function.iterate_mul]; rfl
theorem w110858 {F : ℕ → ℕ} (g : w265480 F) {h i : ℕ} (l : 7 * h ≤ i) (R : ℕ) : @w779882 (v081207 g) (v836415 h) R ≤ w733626^[i] F R := by
  rw [w433148]
  exact @w894628 (v081207 g) _ _ _ _ ((Nat.pow_le_pow_left (show 10 ^ 12 ≤ 99 ^ 7 by norm_num) h).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by decide) l))) le_rfl
variable [Sc]
theorem w722080 : w265480 (w779882 9) := ⟨fun _ _ => w894628 le_rfl, w349825 9⟩
theorem w860781 (R : ℕ) : w733626 (w779882 9) R = w779882 891 R := (congrFun (Function.iterate_mul Sc.F 9 99) R).symm
end w399838.w930260
