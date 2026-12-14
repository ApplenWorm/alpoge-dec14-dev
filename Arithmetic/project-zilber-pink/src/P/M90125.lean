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
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ, Finset.sum_eq_single (0, j)]
  · simp
  · rintro ⟨a, b⟩ h w713276
    have ha : a ≠ 0 := by rintro rfl; simp_all [Finset.HasAntidiagonal.mem_antidiagonal]
    rw [hasseDeriv_X (k := a + 1) (by omega), zero_mul]
  · simp

theorem w250120 (α β : K) (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_add, map_smul, map_smul,
      w910303]
  simp only [smul_eq_C_mul]; ring

theorem w754810 (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    obtain ⟨a, ha⟩ := ih (j + 1)
    obtain ⟨b, hb⟩ := ih j
    rw [show (C α * X + C β) ^ (i + 1) * f = (C α * X + C β) * ((C α * X + C β) ^ i * f) by ring,
      w250120]
    generalize C α * X + C β = l at *
    exact ⟨a + C α * b, by linear_combination l * ha + l * C α * hb⟩

def w715349 (D : v999155 M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, w881701 (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem w733138 (D : v999155 M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    w715349 D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, w881701 (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem w253562 (D : v999155 M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ}
    (hf : f.degree < e) :
    (w715349 D v₀ j f).degree < (e + j * (k - 2) : ℕ) := by
  rw [w733138]
  set P := ∏ v ∈ Finset.univ.erase v₀, w881701 (D.g v) 0
  refine w091689 fun w713276 => ?_
  have h1 : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul w713276
  have h2 : j ≤ f.natDegree := not_lt.1 fun h => h1 (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h3 := (natDegree_lt_iff_degree_lt fun h => h1 (by simp [h])).2 hf
  have h5 : P.natDegree ≤ k - 1 := (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ 1 fun v _ => w429412 _ _).trans
        (by simp [Finset.card_erase_of_mem])
  have := (natDegree_mul_le (p := P ^ j)).trans
    (add_le_add (natDegree_pow_le_of_le j h5) (natDegree_hasseDeriv_le f j))
  have w004267 : j * (k - 1) = j * (k - 2) + j := by rw [← Nat.mul_succ]; congr; omega
  omega

section Normal
variable (D : v999155 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem w831792 (j e : ℕ) :
    (D.w915440 e).map (w083684 (w715349 D v₀ j) e (e + j * (k - 2))) ≤ D.w915440 (e + j * (k - 2)) := by
  rw [w518509, w518509]
  refine le_iInf fun v => (v747052.Sub.v146988 _ (iInf_le _ v)).trans ?_
  refine w589120 _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_
  have hT := w253562 D hk v₀ j (w186917 (D.g v) hi)
  by_cases w573381 : v = v₀
  · subst w573381
    have hc : D.g v 0 1 ≠ 0 := fun h => D.det v (by simp [Matrix.det_fin_two, h₀, h])
    have hl : w881701 (D.g v) 0 = C (D.g v 0 1) := by simp [w881701, h₀]
    refine ⟨C ((D.g v 0 1)⁻¹ ^ i) * w715349 D v j (v072991 (D.g v) e i), ?_, ?_⟩
    · rw [degree_C_mul (pow_ne_zero _ (inv_ne_zero hc))]
      have hb : (v072991 (D.g v) e i).degree < (e - i : ℕ) :=
        w069733 (by rw [hl, ← C_pow, natDegree_C]) (w371739 (D.g v) hi) le_rfl
      simpa [show e - i + j * (k - 2) = e + j * (k - 2) - i by omega] using w253562 D hk v j hb
    · show _ = w881701 (D.g v) 0 ^ i * _
      rw [hl, ← mul_assoc, ← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ hc]
      simp
  · have hα : D.g v 0 0 ≠ 0 := fun h => D.w560302 w573381 (by rw [h, h₀]; ring)
    obtain ⟨w, hw⟩ : w881701 (D.g v) 0 ^ i ∣ w881701 (D.g v) 0 ^ j * hasseDeriv j (v072991 (D.g v) e i) :=
      w754810 _ _ i j _
    set Q := ∏ u ∈ (Finset.univ.erase v₀).erase v, w881701 (D.g u) 0
    have hP : w715349 D v₀ j (v072991 (D.g v) e i) = w881701 (D.g v) 0 ^ i * (Q ^ j * w) := by
      rw [w733138, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨w573381, Finset.mem_univ v⟩)]
      linear_combination Q ^ j * hw
    refine ⟨Q ^ j * w, w091689 fun w713276 => ?_, hP⟩
    rw [hP] at hT
    have hl : w881701 (D.g v) 0 ^ i ≠ 0 :=
        pow_ne_zero _ fun h => hα (by simpa [w881701] using congrArg (coeff · 1) h)
    have := (natDegree_lt_iff_degree_lt (mul_ne_zero hl w713276)).2 hT
    rw [natDegree_mul hl w713276, natDegree_pow, w881701, natDegree_linear hα] at this
    simp only [id]; omega

theorem w479522 (hoff : D.w932892 (0, 1)) (e : ℕ) :
    D.w915440 e ≤ w264436 fun j : Fin e => (D.w915440 (e + j * (k - 2))).map (w781849 (0, 1) _) := by
  intro x hx
  refine (w380618 _ _).2 fun j => ?_
  set c := eval 0 (∏ v ∈ Finset.univ.erase v₀, w881701 (D.g v) 0)
  have hc : c ≠ 0 := by
    simp only [c, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by simpa [w881701, v999155.v957874] using hoff.2 v
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  set y := v089970 M.W (w083684 (w715349 D v₀ j) e (e + j * (k - 2))) x
  have h0 : y ⟨0, hpos⟩ = c ^ (j : ℕ) • x j := by
    simp only [y, w830422, w083684, w733138, mul_coeff_zero, hasseDeriv_coeff, coeff_X_pow]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, coeff_zero_eq_eval_zero, eval_pow]
    rw [Finset.sum_eq_single j (fun i _ hij => by
      rw [ite_eq_right_iff.2 fun h => (hij (Fin.ext h.symm)).elim, mul_zero, zero_smul])
      (by simp)]
    simp [c]
  refine ⟨(c ^ (j : ℕ))⁻¹ • y, Submodule.smul_mem _ _ (w831792 D hk h₀ j e ⟨x, hx, rfl⟩),
      ?_⟩
  funext u
  rw [w830422, Finset.sum_eq_single ⟨0, hpos⟩ (fun i _ hi => by
    simp [w781849, zero_pow fun h : (i : ℕ) = 0 => hi (Fin.ext h)]) (by simp)]
  simp [w781849, h0, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc)]
end Normal

private theorem w866007 {A : ℕ → M.Sub Unit} {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ r j, T r j ≠ 0 → A j ≤ A r) : (w264436 fun j : Fin e => A j).map T ≤ w264436 fun r :
        Fin e' => A r := by
  rintro _ ⟨x, hx, rfl⟩
  refine (w380618 _ _).2 fun r => ?_
  have : (fun _ : Unit => v089970 M.W T x r) = ∑ j, T r j • fun _ : Unit => x j := by
    funext u; simp [w830422, Finset.sum_apply]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases eq_or_ne (T r j) 0 with h | h
  · simp [h]
  · exact Submodule.smul_mem _ _ (hT r j h ((w380618 _ _).1 hx j))

theorem w683938 (D : v999155 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e')
        (h : D.w915440 e ≤ w264436 fun j : Fin e => A j) :
    D.w643321 e e' ≤ v347674 g A e' := by
  have hc : g 0 0 ≠ 0 := fun h => hg (by simp [Matrix.det_fin_two, h, h₁])
  have hX (r : ℕ) : w881701 g 0 ^ r * C ((g 0 0)⁻¹ ^ r) = X ^ r := by
    rw [w881701, h₁, C_0, add_zero, mul_pow, mul_right_comm, ← C_pow, ← C_mul, ← mul_pow,
      mul_inv_cancel₀ hc]
    simp
  have hfl : (w264436 fun r : Fin e' => A r) ≤ v347674 g A e' := by
    intro x hx
    have hx' : x = ∑ r : Fin e', v821038 e' (w881701 g 0 ^ (r : ℕ) * C ((g 0 0)⁻¹ ^ (r : ℕ))) (x r) := by
      funext s
      simp only [hX, v821038, Finset.sum_apply, coeff_X_pow]
      simp [Fin.val_inj]
    rw [hx']
    exact Submodule.sum_mem _ fun r _ => w629689 hg A
        (fun s hs => hA hs ((w380618 _ _).1 hx r))
      (degree_C_le.trans_lt (by norm_cast; omega))
  rw [v999155.w643321]
  refine iSup_le fun i => ((v747052.Sub.v146988 _ h).trans (w866007 fun r j hrj => hA ?_)).trans hfl
  by_contra
  refine hrj ?_
  simp only [w165934, ← pow_add, coeff_X_pow]
  exact if_neg (by omega)

theorem w778882 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {q e : ℕ} (h : q ≤ e) :
    (v347674 g A e).map (w194193 g q e) ≤ w264436 fun j : Fin q => A j := by
  rw [v347674, v747052.Sub.v708928, w194193, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (w879700 hg e).isUnit,
    Matrix.mul_one]
  exact w866007 fun r j hrj => (congrArg A (not_not.1 fun h => hrj (if_neg h))).ge

theorem w533011 (D : v999155 M k) {β : ℝ} (h : D.v498322 β ≠ 0) (n : ℕ) : D.v498322 (β - n) = D.v498322 β + n := by
  simp only [v999155.v498322, Int.ceil_sub_natCast] at *
  omega

variable [Infinite K]
theorem w527948 (D : v999155 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
    (hoff : D.w932892 (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) :
        (D.v565840.step β).w324956 g q ≤
      w264436 fun j : Fin q => (D.v565840.v892529 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h => hg (by simp [Matrix.det_fin_two, h, h₁])
  have hz : D.w932892 (w110438 g) :=
    ⟨by simp [w110438, h₁, hc], fun v => by simpa [v999155.v957874, w110438, h₁, hc] using hoff.2 v⟩
  have w053627 : (0 : ℝ) ≤ k - 2 := by rw [sub_nonneg]; exact_mod_cast hk
  have hA : Monotone fun j : ℕ => (D.v565840.v892529 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) :=
      fun i j hij =>
    (D.v565840.v892529 (0, 1)).anti (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) w053627) β)
  have hE : D.w915440 (D.v498322 β) ≤
      w264436 fun j : Fin (D.v498322 β) => (D.v565840.v892529 (0, 1)).step (β - ((j : ℕ) : ℝ) * (k - 2 : ℝ)) := by
    refine (w479522 D hk h₀ hoff _).trans (w096462 fun j => le_of_eq ?_)
    have e1 : β - ((j : ℕ) : ℝ) * (k - 2 : ℝ) = β - ((j * (k - 2) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hk]; ring
    rw [e1, w569116.v892529, w023178.w120855]
    change _ = (D.w629235 (D.v498322 _)).v892529 (0, 1)
    rw [D.w203641 _ hoff, w533011 D (by have := j.2; omega)]
  rw [show D.v565840.step β = D.w629235 (D.v498322 β) from rfl, ← D.w470286 hg hz _ q q le_rfl]
  exact (v747052.Sub.v146988 _
      (w683938 D hg h₁ hA (by omega) hE)).trans (w778882 hg _ (by omega))

theorem w854636 (D : v999155 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.w932892 (w110438 g)) (β : ℝ) (q : ℕ) : (D.v565840.step β).w324956 g q ≤
      w264436 fun j : Fin q => (D.v565840.v892529 (w110438 g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  obtain ⟨v₀⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨γ, w614099, w704676, w931234, w341140⟩ : ∃ γ : Matrix (Fin 2) (Fin 2) K, γ 0 0 = -D.g v₀ 0 1 ∧ γ 0 1 =
      -g 0 1 ∧
      γ 1 0 = D.g v₀ 0 0 ∧ γ 1 1 = g 0 0 := ⟨!![-D.g v₀ 0 1, -g 0 1; D.g v₀ 0 0, g 0 0], by simp⟩
  have w557112 : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    rw [Matrix.det_fin_two, w614099, w704676, w931234, w341140] at h
    simp only [v999155.v957874, w110438]; linear_combination -h)
  let γ' : GL (Fin 2) K :=
      ⟨γ, γ⁻¹, Matrix.mul_nonsing_inv _ w557112.isUnit, Matrix.nonsing_inv_mul _ w557112.isUnit⟩
  let D' : v999155 M k := { D with
    g := fun v => D.g v * γ
    det := fun v => by simp [D.det v, w557112]
    w560302 := fun v w hvw h => D.w560302 hvw <| sub_eq_zero.1 <| by
      refine (mul_eq_zero.1 ?_).resolve_right w557112
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at h ⊢
      linear_combination h }
  have w423081 : D'.v565840.v892529 (0, 1) = D.v565840.v892529 (w110438 g) := by
    rw [w385312 D D' γ w557112 (fun _ => rfl) rfl (0, 1)]
    simp [w110438, w704676, w341140]
  rw [← w657597.w847364 _ γ' g q, ← w872631 D D' γ' (fun _ => rfl) rfl β, ← w423081]
  refine w527948 D' hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩ ?_ ?_ β q
  · simp only [D', Matrix.mul_apply, Fin.sum_univ_two, w614099, w931234]; ring
  · convert hoff.2 v using 1
    simp only [v999155.v957874, D', w110438, Matrix.mul_apply, Fin.sum_univ_two, w704676, w341140]; ring
  · rw [Matrix.det_mul]; exact mul_ne_zero hg w557112
  · show (g * γ) 0 1 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, w704676, w341140]; ring

end v522024
end w904492
end w357961
