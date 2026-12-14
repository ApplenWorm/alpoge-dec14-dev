module
public import P.M93082
public import P.M32063

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field.w569962.w842134
open w357961 Polynomial
open w883580.w668045 (w683045 w829652 w583652 w215816)

section Vec
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L}

def w040808 (e : ℕ) (Q : L[X]) (y : h.W.M.W) : Fin e → h.W.M.W := fun r => Q.coeff r • y

theorem w500227 (p : L × L) {Q : L[X]} {e : ℕ} (hQ : Q.natDegree < e) (y : h.W.M.W) :
    w040808 (e + 1) (w206463 p * Q) y = v089970 h.W.M.W (w904492.w271316 p.1 p.2 e) (w040808 e Q y) := by
  funext ⟨r, hr⟩
  rw [w684675]
  rcases r with _ | r
  · have he : 0 < e := by omega
    simp [w040808, mul_smul, w206463, he]
  · by_cases hr1 : r + 1 < e
    · simp [w040808, w829652, add_smul, mul_smul, hr1]
    · simp [w040808, w829652, mul_smul, hr1,
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < r + 1)]

theorem w315324 (y : h.W.M.W) : w040808 1 (1 : L[X]) y = fun _ => y := by
  funext r
  fin_cases r
  simp [w040808]

variable {k : ℕ} (E : h.w555175 k) (w : Fin k)

theorem w417294 {e₁ e₂ : ℕ} (hee : e₁ = e₂) {Q : L[X]} {y : h.W.M.W} {b : ℤ} :
    w040808 e₁ Q y ∈ (w211527 E w b e₁).1 ↔ w040808 e₂ Q y ∈ (w211527 E w b e₂).1 := by
  subst hee
  rfl

theorem w128898 {y : h.W.M.W} {a : ℤ} (hy : (fun _ : Unit => y) ∈ ((E.z w).step (a : ℝ)).1) :
    w040808 1 (1 : L[X]) y ∈ (w211527 E w a 1).1 := by
  rw [w315324, w211527, w035559, v747052.Sub.v117787, w904492.w380618]
  intro j
  fin_cases j
  simpa using hy

theorem w119081 {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : w040808 e Q y ∈ (w211527 E w b e).1) (p : L × L) :
    w040808 (e + 1) (w206463 p * Q) y ∈ (w211527 E w b (e + 1)).1 := by
  rw [w500227 p hQ]
  exact v747052.Sub.v186788.1 (w284241 E w b e p.1 p.2) (v747052.Sub.v501117.2 ⟨_, hx, rfl⟩)

theorem w742576 {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : w040808 e Q y ∈ (w211527 E w b e).1) :
    w040808 (e + 1) (w206463 (E.g w 0 0, E.g w 0 1) * Q) y ∈ (w211527 E w (b + 1) (e + 1)).1 := by
  rw [w500227 _ hQ]
  rw [← w230930 E w b e] at hx
  exact v747052.Sub.v205885.1 hx

theorem w892607 {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : w040808 e Q y ∈ (w211527 E w b e).1) (p : L × L) (j : ℕ) :
    w040808 (e + j) (w206463 p ^ j * Q) y ∈ (w211527 E w b (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (w206463 p ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (w583652 p j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (w206463 p ^ j) (w206463 p), mul_assoc, ← Nat.add_assoc]
    exact w119081 E w hd ih p

theorem w589841 {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : w040808 e Q y ∈ (w211527 E w b e).1) (j : ℕ) :
    w040808 (e + j) (w206463 (E.g w 0 0, E.g w 0 1) ^ j * Q) y ∈ (w211527 E w (b + j) (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (w206463 (E.g w 0 0, E.g w 0 1) ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (w583652 _ j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (w206463 _ ^ j) (w206463 _), mul_assoc, ← Nat.add_assoc]
    have := w742576 E w hd ih
    push_cast
    rwa [← add_assoc]

theorem w378864 {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : w040808 e Q y ∈ (w211527 E w b e).1) (S : Finset (Fin k)) (q : Fin k → L × L) (f : Fin k → ℕ) :
    w040808 (e + ∑ u ∈ S, f u) ((∏ u ∈ S, w206463 (q u) ^ f u) * Q) y ∈ (w211527 E w b (e + ∑ u ∈ S, f u)).1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul]
    exact (w417294 E w (by simp)).2 hx
  | insert a S ha ih =>
    have hd : ((∏ u ∈ S, w206463 (q u) ^ f u) * Q).natDegree < e + ∑ u ∈ S, f u :=
      (natDegree_mul_le.trans (Nat.add_le_add (w215816 S q f) le_rfl)).trans_lt (by omega)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc]
    exact (w417294 E w (by omega)).1 (w892607 E w hd ih (q a) (f a))

end Vec

end w883580.Field.w569962.w842134
