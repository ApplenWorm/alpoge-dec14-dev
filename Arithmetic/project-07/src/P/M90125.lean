module

public import P.M26028
public import P.M56262
import P.M46227

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace v522024
variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ}

theorem w910303 (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  ext n
  rcases n with _ | n
  · simp [hasseDeriv_coeff]
  · rw [coeff_add, coeff_X_mul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, ← add_assoc, coeff_X_mul,
      Nat.choose_succ_succ' (n + 1 + j) j, show n + (j + 1) = n + 1 + j by ring, Nat.cast_add]
    ring

theorem w250120 (α β : K) (j : ℕ) (f : K[X]) : hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, w910303,
    smul_eq_C_mul, smul_eq_C_mul]
  ring

theorem w754810 (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    rw [pow_succ' _ i, mul_assoc, w250120, mul_add]
    refine dvd_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_dvd_mul_left _ (ih (j + 1))
    · rw [pow_succ' _ j, mul_assoc, mul_left_comm _ (C α)]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (ih j) _)

def w715349 (D : v999155 M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, w881701 (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem w733138 (D : v999155 M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    w715349 D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, w881701 (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem w253562 (D : v999155 M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    (w715349 D v₀ j f).degree < (e + j * (k - 2) : ℕ) := w091689 fun w713276 => by
  have h₀ : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul w713276
  have h₁ : j ≤ f.natDegree := not_lt.1 fun h => h₀ (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h₂ : f.natDegree < e := (natDegree_lt_iff_degree_lt (by rintro rfl; simp at h₀)).2 hf
  have h₃ : (∏ v ∈ Finset.univ.erase v₀, w881701 (D.g v) 0).natDegree ≤ k - 2 + 1 := by
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun v _ => w429412 _ 0).trans ?_)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have h₄ := natDegree_pow_le_of_le j h₃
  have h₅ := natDegree_hasseDeriv_le f j
  refine natDegree_mul_le.trans_lt ?_
  rw [mul_add] at h₄
  omega

section Normal
variable (D : v999155 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem w831792 (j e : ℕ) :
    (D.w915440 e).map (w083684 (w715349 D v₀ j) e (e + j * (k - 2))) ≤ D.w915440 (e + j * (k - 2)) := by
  rw [w518509, w518509]
  refine le_iInf fun v => (v747052.Sub.v146988 _ (iInf_le _ v)).trans (w589120 _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_)
  rcases eq_or_ne v v₀ with rfl | w573381
  · refine ⟨w715349 D v j (w881701 (D.g v) 1 ^ (e - 1 - i)),
      (w253562 D hk v j (w371739 _ hi)).trans_le (Nat.cast_le.2 (by simp only [id]; omega)), ?_⟩
    rw [v072991, w881701, h₀, C_0, zero_mul, zero_add, ← C_pow, id, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, C_pow]
  · have ha : D.g v 0 0 ≠ 0 := fun h => D.w560302 w573381 (by rw [h, h₀, zero_mul, mul_zero])
    obtain ⟨f, hf⟩ : w881701 (D.g v) 0 ^ i ∣ w715349 D v₀ j (v072991 (D.g v) e i) :=
      (w754810 _ _ i j _).trans (mul_dvd_mul_right
        (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨w573381, Finset.mem_univ v⟩)) j) _)
    refine ⟨f, w091689 fun w713276 => ?_, hf⟩
    have deg : (w881701 (D.g v) 0).natDegree = 1 := natDegree_linear ha
    have hl : w881701 (D.g v) 0 ^ i ≠ 0 := pow_ne_zero i (by rintro h; simp [h] at deg)
    have := (natDegree_lt_iff_degree_lt (hf ▸ mul_ne_zero hl w713276)).2 (w253562 D hk v₀ j (w186917 (D.g v) hi))
    rw [hf, natDegree_mul hl w713276, natDegree_pow, deg] at this
    simp only [id]
    omega

theorem w479522 (hoff : D.w932892 (0, 1)) (e : ℕ) :
    D.w915440 e ≤ w264436 fun j : Fin e => (D.w915440 (e + j * (k - 2))).map (w781849 (0, 1) _) := by
  intro x hx
  refine (w380618 _ _).2 fun j => ?_
  have hc : (∏ v ∈ Finset.univ.erase v₀, D.g v 0 1) ^ (j : ℕ) ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun v _ => by simpa [v999155.v957874] using hoff.2 v)
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  refine (Submodule.smul_mem_iff _ hc).1 ⟨_, w831792 D hk h₀ j e ⟨x, hx, rfl⟩, funext fun _ => ?_⟩
  rw [w830422, Finset.sum_eq_single ⟨0, hpos⟩ (fun r _ h => ?_) (by simp), w830422,
    Finset.sum_eq_single j (fun i _ h => ?_) (by simp)]
  · rw [w083684, w733138, mul_coeff_zero, hasseDeriv_coeff, coeff_zero_eq_eval_zero]
    simp [w781849, eval_prod, w881701]
  · simp [w083684, w733138, hasseDeriv_coeff, coeff_X_pow, Fin.val_inj, h.symm]
  · have : (r : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    simp [w781849, this]
end Normal

theorem w683938 (D : v999155 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e') (h : D.w915440 e ≤ w264436 fun j : Fin e => A j) :
    D.w643321 e e' ≤ v347674 g A e' := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  refine iSup_le fun i => (v747052.Sub.v146988 _ (h.trans_eq (w560771 A e).symm)).trans ?_
  refine w589120 1 hg (LinearMap.mulLeft K (X ^ (i : ℕ))) id (fun _ _ h => hA h) fun r hr =>
    ⟨((g 0 0)⁻¹ ^ r) • X ^ (i : ℕ), (degree_smul_le _ _).trans_lt (w400986 ?_), ?_⟩
  · have := i.2
    simp only [id]
    omega
  · have : (C (g 0 0) : K[X]) ^ r * C (g 0 0)⁻¹ ^ r = 1 := by rw [← mul_pow, ← C_mul, mul_inv_cancel₀ hc, C_1, one_pow]
    simp only [LinearMap.mulLeft_apply, v072991, w881701, h₁, id, smul_eq_C_mul, C_pow]
    simp only [Matrix.one_apply_eq, C_1, one_mul, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, C_0,
      add_zero, one_ne_zero, zero_mul, zero_add, one_pow, mul_one, mul_pow]
    linear_combination (-X ^ r * X ^ (i : ℕ)) * this

theorem w778882 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {q e : ℕ} (h : q ≤ e) :
    (v347674 g A e).map (w194193 g q e) ≤ w264436 fun j : Fin q => A j := by
  have : w194193 g q e * w741098 g e = trunc K q e :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (w879700 hg e).isUnit
  rw [v347674, v747052.Sub.v708928, this]
  rintro _ ⟨x, hx, rfl⟩
  refine (w380618 _ _).2 fun j => ?_
  rw [w830422, Finset.sum_eq_single (j.castLE h) (fun i _ h => ?_) (by simp)]
  · simpa [trunc] using (w380618 _ _).1 hx (j.castLE h)
  · rw [trunc, ite_eq_right fun h' => h (Fin.ext h'.symm), zero_smul]

theorem w533011 (D : v999155 M k) {β : ℝ} (h : D.v498322 β ≠ 0) (n : ℕ) : D.v498322 (β - n) = D.v498322 β + n := by
  simp only [v999155.v498322, Int.ceil_sub_natCast] at h ⊢
  omega

variable [Infinite K]
theorem w527948 (D : v999155 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0) (hoff : D.w932892 (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) : (D.v565840.step β).w324956 g q ≤
      w264436 fun j : Fin q => (D.v565840.v892529 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  have w325487 : D.w932892 (w110438 g) :=
    ⟨by simp [w110438, hc], fun v => by simpa [v999155.v957874, w110438, h₁, hc] using hoff.2 v⟩
  refine (D.w470286 hg w325487 (D.v498322 β) q q le_rfl).ge.trans ?_
  rcases eq_or_ne (D.v498322 β) 0 with h | h
  · rw [h, v747052.Sub.w122697]
    refine iSup_le fun i => ?_
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  have mono : Monotone fun j : ℕ => (D.w915440 (D.v498322 β + j * (k - 2))).map (w781849 (0, 1) _) := fun i j h =>
    D.w474817 hoff.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  refine (v747052.Sub.v146988 _ (w683938 D hg h₁ mono (Nat.le_add_right _ q) (w479522 D hk h₀ hoff _))).trans
    ((w778882 hg _ (Nat.le_add_left q _)).trans (w096462 fun j => ?_))
  rw [v999155.w567093, D.w203641 _ hoff, ← w533011 D h, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_ofNat]

theorem w854636 (D : v999155 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.w932892 (w110438 g)) (β : ℝ) (q : ℕ) : (D.v565840.step β).w324956 g q ≤
      w264436 fun j : Fin q => (D.v565840.v892529 (w110438 g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  let v₀ : Fin k := ⟨0, by omega⟩
  let γ : Matrix (Fin 2) (Fin 2) K := !![D.g v₀ 0 1, -g 0 1; -D.g v₀ 0 0, g 0 0]
  have row : ∀ (a : Matrix (Fin 2) (Fin 2) K) j, (a * γ) 0 j = a 0 0 * γ 0 j + a 0 1 * γ 1 j := fun a j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hγ : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    simp only [γ, Matrix.det_fin_two_of] at h
    simp only [v999155.v957874, w110438]
    linear_combination h)
  have w560302 : Pairwise fun v w => (D.g v * γ) 0 0 * (D.g w * γ) 0 1 ≠ (D.g v * γ) 0 1 * (D.g w * γ) 0 0 :=
    fun v w h e => D.w560302 h (mul_right_cancel₀ hγ (by
      simp only [row] at e
      rw [Matrix.det_fin_two]
      linear_combination e))
  let E : v999155 M k := ⟨fun v => D.g v * γ, fun v => by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) hγ, w560302,
    D.z, D.R, D.int⟩
  have fib : E.v565840.v892529 (0, 1) = D.v565840.v892529 (w110438 g) := by
    rw [w385312 D E γ hγ (fun _ => rfl) rfl]
    simp [γ, w110438]
  have w324956 : (E.v565840.step β).w324956 (g * γ) q = (D.v565840.step β).w324956 g q := by
    rw [w872631 D E (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) (fun _ => rfl) rfl]
    exact w657597.w847364 _ _ g q
  rw [← fib, ← w324956]
  refine w527948 E hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩
    (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ) ?_ β q
  · simp [E, row, γ, mul_comm]
  · simpa [E, row, γ, v999155.v957874, w110438] using hoff.2 v
  · simp [row, γ, mul_comm]

end v522024
end w904492
end w357961
