module
public import P.M83414
public import P.M77087
public import P.M46695
public import P.M99365
public import P.M09124
public import P.M26220
public import P.M08896
public import P.M29175
public import P.M92068
public import P.M92491
public import P.M49789

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

namespace w588881

def w436603 (v : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(v : ℤ); 0, 1]

theorem w391953 :
    (∀ v : Fin 3, (w436603 (w074350 v)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 => w436603 (w074350 v) 0 0 * w436603 (w074350 v') 0 1 -
        w436603 (w074350 v) 0 1 * w436603 (w074350 v') 0 0 ≠ 0) ∧
      (∀ v : Fin 3, v232916 (w436603 (w074350 v)) ≤ 6) ∧ IsCoprime ((6, 1) : ℤ × ℤ).1 ((6, 1) : ℤ × ℤ).2 ∧
      (∀ v : Fin 3, w436603 (w074350 v) 0 0 * ((6, 1) : ℤ × ℤ).1 + w436603 (w074350 v) 0 1 * ((6, 1) : ℤ × ℤ).2 ≠ 0) ∧
      ht ((6, 1) : ℤ × ℤ) ≤ Real.log ((6 : ℕ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> simp [w436603, w074350, Matrix.det_fin_two]
  · intro v v' w920957
    fin_cases v <;> fin_cases v' <;> simp_all [w436603, w074350]
  · intro v
    unfold v232916
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [w436603, w074350]
  · exact isCoprime_one_right
  · intro v
    fin_cases v <;> simp [w436603, w074350]
  · unfold ht
    norm_num

theorem w624495 {R : Type} [CommRing R] [Fintype R] {A B : w131897 → R} (h : w369767 (v908891 A B))
    (c : R) : w369767 fun ω => A ω + c * B ω := by
  let e : R × R ≃ R × R :=
    { toFun := fun x => (x.1 + c * x.2, x.2)
      invFun := fun x => (x.1 - c * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h2 : w369767 fun ω => e (v908891 A B ω) := h.comp (w546029 e)
  exact w369767.v206528 (E' := B) (by simpa [e, v908891] using h2)

open Classical in
theorem w558245 {A : v746865} (P : Nat.Primes) (y : Fin 3 → (A.res P).M.F)
    (z : OnePoint (w637941 P) → (A.res P).M.F)
    (hz : ∀ v, z ((((w074350 v : ℕ) : ℤ) : w637941 P) : OnePoint (w637941 P)) = y v) :
    w926984 (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((w074350 v : ℕ) : ℤ) : w637941 P) : OnePoint (w637941 P))) z
        (((6 : ℤ) : w637941 P) : OnePoint (w637941 P)) =
      w512847 (P : ℕ) (fun i => ((w074350 i : ℕ) : ℤ)) y 6 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [w502244.w024930 (w := fun x => z (v343061 (P : ℕ) x)) (fun i => by rw [w502244.w607395]; exact hz i) 6,
    ← w357961.w560388.v819237.w106677, w502244.w607395]
  congr 1
  ext x
  simp [w502244.v259673, w502244.w607395]

end w588881

end w883580
