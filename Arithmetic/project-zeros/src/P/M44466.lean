module

public import P.M79036
public import P.M55779
public import P.M45787
public import P.M50673

@[expose] public section

noncomputable section

namespace w920300.w403676.w618940

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

variable {A : v746865} {k : ℕ} (F : w831772 A k)

namespace w537411

theorem w377553 {R : Type} [CommRing R] {M : v747052.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (r : Matrix κ ι R) (x : ι → M.W) :
    x ∈ (v747052.Sub.v663963 r (⊥ : M.Sub κ)).1 ↔ v089970 M.W r x = 0 := by
  rw [v747052.Sub.v205885, v747052.Sub.v254729, Submodule.mem_bot]

theorem w002546 (m : ℕ) : w587591 F m + w155258 F m = 1 := by
  ext p q
  simp only [w587591, w155258, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> omega

theorem w566615 {R : Type} [CommRing R] {M : v747052.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (x : ι → M.W) (q : ι) : v089970 M.W (Matrix.diagonal d) x q = d q • x q := by
  rw [w830422]
  simp [Matrix.diagonal_apply, ite_smul]

theorem w891100 {R : Type} [CommRing R] {M : v747052.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] (x : ι → M.W) (q : ι) :
    v089970 M.W (Matrix.diagonal fun p => if P p then (1 : R) else 0) x q = if P q then x q else 0 := by
  rw [w566615]
  split_ifs <;> simp

theorem w581174 {R : Type} [CommRing R] {M : v747052.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → ι) (x : ι → M.W) : x ∈ (v747052.Sub.v663963 (w996693 R f) (⊥ : M.Sub κ)).1 ↔ x ∘ f = 0 := by
  rw [w377553, w491894]

theorem w179381 {R : Type} [CommRing R] {M : v747052.{0} R} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (l h : Matrix ι ι R) (hlh : l + h = 1) (r : Matrix κ ι R) (x : ι → M.W)
    (hl : v089970 M.W l x = 0) : v089970 M.W (r * h) x = v089970 M.W r x := by
  rw [w963817]
  congr 1
  have := w228837 l h x
  rw [hlh, v834731, hl, zero_add] at this
  exact this.symm

def w683382 (b m : ℕ) : Matrix (Fin b × Fin k) (Fin b × Fin k) ℤ :=
  Matrix.of fun w957165 w112507 => if w957165.2 = w112507.2 then
    (((F.w313477 w957165.2).comp (Polynomial.X + Polynomial.C (F.node w957165.2))) ^ (2 * F.w669257 - m) *
      (Polynomial.X : ℤ[X]) ^ (w112507.1 : ℕ)).coeff w957165.1 else 0

theorem w964414 (b m : ℕ) : (w683382 F b m).det ≠ 0 := by
  rw [← Matrix.det_reindex_self (toLex : Fin b × Fin k ≃ Lex (Fin b × Fin k)),
    Matrix.det_of_lowerTriangular]
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, w683382, Matrix.of_apply, if_true,
      Polynomial.coeff_mul_X_pow', le_refl, Nat.sub_self]
    rw [w321584.w925258 F]
    exact pow_ne_zero _ (w321584.w176771 F _)
  · intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    have h := Prod.Lex.lt_iff.1 hij
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, w683382, Matrix.of_apply,
      Polynomial.coeff_mul_X_pow']
    split_ifs with h1 h2
    · exfalso
      rcases h with h | ⟨_, h'⟩
      · exact absurd h2 (not_le.2 (Fin.lt_def.1 h))
      · have w860464 : (ofLex i).2 = (ofLex j).2 := h1
        rw [w860464] at h'
        exact lt_irrefl _ h'
    · rfl
    · rfl

def w137891 (b m : ℕ) (h : m + b ≤ 2 * F.w669257) (w957165 : Fin b × Fin k) : Fin (2 * F.w669257) × Fin k :=
  (⟨m + w957165.1, by have := w957165.1.isLt; omega⟩, w957165.2)

theorem w411924 {b m : ℕ} (h : m + b ≤ 2 * F.w669257) : Function.Injective (w137891 F b m h) := by
  intro c c' he
  simp only [w137891, Prod.mk.injEq, Fin.mk.injEq] at he
  exact Prod.ext (Fin.ext (by omega)) he.2

theorem w116806 {b m : ℕ} (h : m + b ≤ 2 * F.w669257) :
    w447979 F b m = w683382 F b m * w996693 ℤ (w137891 F b m h) := by
  classical
  ext w957165 q
  rw [Matrix.mul_apply]
  by_cases hq : ∃ w112507, w137891 F b m h w112507 = q
  · obtain ⟨w112507, rfl⟩ := hq
    rw [Finset.sum_eq_single w112507]
    · simp [w447979, w683382, w996693, w137891]
    · intro c _ hc
      simp only [w996693]
      rw [if_neg, mul_zero]
      intro he
      exact hc (w411924 F h he.symm)
    · simp
  · rw [Finset.sum_eq_zero]
    · simp only [w447979, Matrix.of_apply]
      split_ifs with h1
      · rw [Polynomial.coeff_mul_X_pow', if_neg]
        intro hle
        have hj := w957165.1.isLt
        apply hq
        refine ⟨(⟨(q.1 : ℕ) - m, by omega⟩, q.2), ?_⟩
        exact Prod.ext (Fin.ext (by simp only [w137891]; omega)) rfl
      · rfl
    · intro c _
      simp only [w996693]
      rw [if_neg, mul_zero]
      intro he
      exact hq ⟨c, he.symm⟩

end w537411

open w537411 in
theorem w911610 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * F.w669257)
    {B : ℕ → w657597 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).w015542) {t : ℕ} (ht : t < 2 * F.w669257 / b) :
    w808617.v113546 (A.pl ℓ).T ((A.w199037 ℓ (F.w255194 b B)).map F.v139598) (fun s => w808617.w544013 F b (s * b)) t ≤
      (A.w199037 ℓ (F.w255194 b B) ⊓ v747052.Sub.v663963 (w587591 F (t * b)) ⊥).map F.v139598 := by
  classical
  have hX : A.w199037 ℓ (F.w255194 b B) ∈ (A.pl ℓ).T.C _ := (A.w087250 ℓ _).1.1
  induction t with
  | zero =>
    have h0 : w587591 F (0 * b) = 0 := by
      ext p q
      simp [w587591, Matrix.diagonal_apply]
    rw [h0, v747052.Sub.v306500, inf_top_eq]
    exact le_rfl
  | succ t ih =>
    have ht' : t < 2 * F.w669257 / b := by omega
    have hle : t * b + b ≤ 2 * F.w669257 :=
      calc t * b + b = (t + 1) * b := (add_one_mul t b).symm
        _ ≤ 2 * F.w669257 / b * b := Nat.mul_le_mul_right _ ht.le
        _ ≤ 2 * F.w669257 := Nat.div_mul_le_self _ _
    rw [w808617.v113546]
    refine (inf_le_inf_right _ (ih ht')).trans ?_
    rw [← v747052.Sub.w394889, v747052.Sub.v915491]
    refine v747052.Sub.v146988 _ ?_
    have hZC : A.w199037 ℓ (F.w255194 b B) ⊓ v747052.Sub.v663963 (w587591 F (t * b)) ⊥ ⊓
        v747052.Sub.v663963 (w808617.w544013 F b (t * b) * F.v139598) ⊥ ∈ (A.pl ℓ).T.C _ :=
      (A.pl ℓ).T.w088030 _ _ ((A.pl ℓ).T.w088030 _ _ hX _ ((A.pl ℓ).T.bot_mem' _)) _
        ((A.pl ℓ).T.bot_mem' _)
    have ha : A.w199037 ℓ (F.w255194 b B) ⊓ v747052.Sub.v663963 (w587591 F (t * b)) ⊥ ⊓
        v747052.Sub.v663963 (w808617.w544013 F b (t * b) * F.v139598) ⊥ ≤
        v747052.Sub.v663963 (w683382 F b (t * b) * w996693 ℤ (w137891 F b (t * b) hle)) ⊥ := by
      rw [v747052.Sub.v186788]
      intro x hx
      rw [v747052.Sub.v105341, v747052.Sub.v105341] at hx
      have hx1 := (w377553 _ _).1 hx.1.2
      have hx2 := (w377553 _ _).1 hx.2
      rw [w377553, ← w116806, ← w023329 F hle,
        w179381 _ _ (w002546 F (t * b)) _ x hx1]
      exact hx2
    have w055743 : (A.w199037 ℓ (F.w255194 b B) ⊓ v747052.Sub.v663963 (w587591 F (t * b)) ⊥ ⊓
        v747052.Sub.v663963 (w808617.w544013 F b (t * b) * F.v139598) ⊥).map (w996693 ℤ (w137891 F b (t * b) hle)) = ⊥ := by
      have hY := (A.pl ℓ).T.w944867 (w996693 ℤ (w137891 F b (t * b) hle)) _ hZC
      have hk := w357961.w257410.w603125 A ℓ (w357961.w257410.w758931 (w964414 F b (t * b))) hY
      rwa [inf_eq_left.2 (v747052.Sub.w122697.2 (by rw [v747052.Sub.v915491]; exact ha))] at hk
    have hc := v747052.Sub.w122697.1 w055743.le
    refine le_inf (inf_le_left.trans inf_le_left) ?_
    rw [v747052.Sub.v186788]
    intro x hx
    have hx' := hx
    rw [v747052.Sub.v105341, v747052.Sub.v105341] at hx'
    have hx1 := (w377553 _ _).1 hx'.1.2
    have hx3 := (w581174 _ x).1 (v747052.Sub.v186788.1 hc hx)
    rw [w377553]
    funext q
    unfold w587591
    simp only [w891100, Pi.zero_apply]
    split_ifs with hq
    · by_cases hq' : (q.1 : ℕ) < t * b
      · have := congrFun hx1 q
        unfold w587591 at this
        simp only [w891100, if_pos hq', Pi.zero_apply] at this
        exact this
      · have w423175 : (q.1 : ℕ) < t * b + b := by rwa [add_one_mul] at hq
        have e : w137891 F b (t * b) hle (⟨(q.1     : ℕ) - t * b, by omega⟩, q.2) = q :=
          Prod.ext (Fin.ext (by simp only [w137891]; omega)) rfl
        have := congrFun hx3 (⟨(q.1 : ℕ) - t * b,   by omega⟩, q.2)
        rw [Function.comp_apply, e] at this
        exact this
    · rfl

end w920300.w403676.w618940
