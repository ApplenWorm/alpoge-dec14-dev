module

public import P.M48645

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace v522024
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w570408 {f : K[X]} {e : ℕ} (h : f.natDegree < e) : f.degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem w091689 {f : K[X]} {e : ℕ} (h : f ≠ 0 → f.natDegree < e) : f.degree < e := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact w570408 (h hf)

theorem w069733 {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e)
    (h : e + m ≤ e') :
    (u * f).degree < e' := by
  refine w091689 fun h0 => ?_
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul h0)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem w400986 {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e :=
  w570408 (by rw [natDegree_X_pow]; exact h)

theorem w429412 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (w881701 g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem w628479 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) :
    (w881701 g i ^ n).natDegree ≤ n :=
  by simpa using natDegree_pow_le_of_le n (w429412 g i)

def v072991 (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := w881701 g 0 ^ j * w881701 g 1 ^ (e - 1 - j)

theorem w371739 (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) :
    (w881701 g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  w570408 ((w628479 g 1 _).trans_lt (by omega))

theorem w186917 (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (v072991 g e j).degree < e :=
  w069733 (w628479 g 0 j) (w371739 g h) (by omega)

theorem w265738 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • v072991 g e j := by
  classical
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (w879700 hg e)))
    fun i : Fin e => f.coeff i
  refine ⟨c, ext fun n => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_smul, smul_eq_mul]
  by_cases hn : n < e
  · simp [← congrFun hc ⟨n, hn⟩, Matrix.mulVec, dotProduct, w741098, v072991, mul_comm]
  · have hn : (e : WithBot ℕ) ≤ n := by exact_mod_cast not_lt.1 hn
    simp [coeff_eq_zero_of_degree_lt (hf.trans_le hn),
      fun j : Fin e => coeff_eq_zero_of_degree_lt ((w186917 g j.2).trans_le hn)]

def v821038 (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def w083684 (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K :=
  fun r i => (T (X ^ (i : ℕ))).coeff r

theorem v698431 (e : ℕ) (c : K) (f : K[X]) (w : M.W) : v821038 e (c • f) w = c • v821038 e f w := by
  funext r
  simp [v821038, mul_smul]

theorem w086866 {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    v821038 e (∑ j ∈ s, f j) w = ∑ j ∈ s, v821038 e (f j) w := by
  funext r
  simp [v821038, finsetSum_coeff, Finset.sum_smul]

theorem w756317 (u : K[X]) (e e' : ℕ) : w165934 u e e' = w083684 (LinearMap.mulLeft K u) e e' := rfl

theorem w033844 (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  by_cases h0 : f = 0
  · simp [h0]
  have hn := (natDegree_lt_iff_degree_lt h0).2 hf
  conv_rhs => rw [as_sum_range' f e hn]
  simp [finsetSum_coeff, Finset.sum_range, ← smul_X_eq_monomial, mul_comm]

theorem w130526 (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e)
    (w : M.W) :
    v089970 M.W (w083684 T e e') (v821038 e f w) = v821038 e' (T f) w := by
  funext r
  simp only [w830422, w083684, v821038, smul_smul, ← Finset.sum_smul, w033844 T hf]

theorem w117528 (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e') :
    w083684 S e' e'' * w083684 T e e' = w083684 (S ∘ₗ T) e e'' := by
  ext r i
  simp only [Matrix.mul_apply, w083684, LinearMap.comp_apply]
  exact w033844 S (h i i.2) r

theorem w767228 (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) :
    (A.map (w083684 T e e')).map (w083684 S e' e'') = A.map (w083684 (S ∘ₗ T) e e'') := by
  rw [v747052.Sub.v708928, w117528 S T e'' h]

theorem w015299 (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e')
    (A : M.Sub (Fin e)) :
    (A.map (w165934 u e e')).map (w165934 v e' e'') = A.map (w165934 (v * u) e e'') := by
  simp only [w756317]
  rw [w767228 _ _ e'' fun i hi => w069733 le_rfl (w400986 hi) h]
  congr 2
  exact LinearMap.ext fun p => by simp

theorem w725033 (e : ℕ) : w083684 (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [w083684, Matrix.one_apply, coeff_X_pow, Fin.val_inj]

theorem w584919 {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    w083684 (∑ j ∈ s, T j) e e' = ∑ j ∈ s, w083684 (T j) e e' := by
  ext r i
  simp [w083684, Matrix.sum_apply, LinearMap.sum_apply, finsetSum_coeff]

theorem w234962 {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    v089970 M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, v089970 M.W (t j) x := by
  ext k
  simp only [w830422, Finset.sum_apply, Matrix.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem w210691 (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    v089970 M.W (w741098 g e) x = ∑ i : Fin e, v821038 e (v072991 g e i) (x i) := by
  funext r
  rw [w830422, Finset.sum_apply]
  rfl

def v347674 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (w264436 fun j : Fin e => A j).map (w741098 g e)

theorem w560771 (A : ℕ → M.Sub Unit) (e : ℕ) : v347674 1 A e = w264436 fun j : Fin e => A j := by
  simp only [v347674, w593872, v747052.Sub.v117787]

theorem w308316 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e)
    {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : v821038 e (v072991 g e j) w ∈ (v347674 g A e).1 := by
  classical
  rw [v347674, v747052.Sub.v501117]
  refine ⟨Pi.single (⟨j, hj⟩ : Fin e) w, (w380618 _ _).2 fun i => ?_, ?_⟩
  · rcases eq_or_ne i ⟨j, hj⟩ with rfl | hi
    · simpa using hw
    · convert (A i).1.zero_mem using 1
      exact funext fun _ => by simp [Pi.single_eq_of_ne hi]
  · rw [w210691, Fintype.sum_eq_single (⟨j, hj⟩ : Fin e)]
    · simp
    exact fun i hi => funext fun r => by simp [v821038, Pi.single_eq_of_ne hi]

theorem w629689 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    v821038 e (w881701 g 0 ^ i * f) w ∈ (v347674 g A e).1 := by
  obtain ⟨c, rfl⟩ := w265738 hg hf
  rw [Finset.mul_sum, w086866]
  refine (v347674 g A e).1.sum_mem fun k _ => ?_
  have hk : i + k < e := by have := k.2; omega
  have hb : w881701 g 0 ^ i * (c k • v072991 g (e - i) k) = c k • v072991 g e (i + k) := by
    simp only [mul_smul_comm, v072991, ← mul_assoc, ← pow_add,
      show e - i - 1 - (k : ℕ) = e - 1 - (i + k) by omega]
  rw [hb, v698431]
  exact (v347674 g A e).1.smul_mem _ (w308316 g A hk (hw _ (Nat.le_add_right i k)))

theorem w359665 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X])
    {e e' : ℕ}
    {B : M.Sub (Fin e')}
    (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → v821038 e' (T (v072991 g e i)) w ∈ B.1) :
    (v347674 g A e).map (w083684 T e e') ≤ B := by
  rw [v347674, v747052.Sub.v708928, v747052.Sub.w122697, v747052.Sub.v186788]
  intro x hx
  rw [v747052.Sub.v205885, w963817, w210691, map_sum]
  refine B.1.sum_mem fun i _ => ?_
  rw [w130526 T e' (w186917 g i.2)]
  exact h i i.2 _ ((w380618 _ x).1 hx i)

theorem w589120 (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K}
    (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ)
    (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (v072991 g e i) = w881701 g' 0 ^ σ i * f) :
    (v347674 g A e).map (w083684 T e e') ≤ v347674 g' A' e' := by
  refine w359665 g A T fun i hi w hw => ?_
  obtain ⟨f, hf, hT⟩ := h i hi
  rw [hT]
  exact w629689 hg' A' (fun r hr => v747052.Sub.v186788.1 (hA i r hr) hw) hf

private theorem w798355 (e : ℕ) : w165934 (1 : K[X]) e e = 1 := by
  rw [w756317, LinearMap.mulLeft_one, w725033]

private theorem w343268 {a : w889322 M} {v : K[X]} (w573381 : v.natDegree ≤ 1)
    (h : ∀ n, (a n).map (w165934 v n (n + 1)) ≤ a (n + 1)) (e d : ℕ) :
    (a e).map (w165934 (v ^ d) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero => rw [pow_zero, add_zero, w798355, v747052.Sub.v117787]
  | succ d ih =>
    have := natDegree_pow_le_of_le d w573381
    rw [pow_succ', ← w015299 (e' := e + d) _ _ _ (by omega)]
    exact (v747052.Sub.v146988 _ ih).trans (h _)

theorem w112608 {a : w889322 M} (h : a.v813164) {e e' : ℕ} (he : e ≤ e') :
    (a e).map (w165934 1 e e') ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  simpa using w343268 (v := 1) (by simp) (fun n => by simpa [w132857] using h 0 1 n) e d

theorem w821195 {a : w889322 M} (h : a.v813164) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (w165934 (X ^ i) e e') ≤ a e' := by
  rw [← one_mul (X ^ i : K[X]), ← w015299 (e' := e + i) _ _ _ (by simp)]
  exact (v747052.Sub.v146988 _ (w343268 natDegree_X_le
    (fun n => by simpa [w132857] using h 1 0 n) e i)).trans (w112608 h he)

theorem w386701 {a : w889322 M} (h : a.v813164) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (w165934 u e e') ≤ a e' := by
  have w554030 : w165934 u e e' =
      ∑ k ∈ Finset.range (u.natDegree + 1), u.coeff k • w165934 (X ^ k) e e' := by
    ext r i
    simp only [w165934, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [u.as_sum_range_C_mul_X_pow]
    simp only [Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [v747052.Sub.w122697, v747052.Sub.v186788]
  intro x hx
  rw [v747052.Sub.v205885, w554030, w234962]
  refine (a e').1.sum_mem fun k hk => ?_
  rw [w744018]
  refine (a e').1.smul_mem _
    (v747052.Sub.v186788.1 (w821195 h k ?_) (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩))
  have := Finset.mem_range.1 hk
  omega

end v522024
end w904492
end w357961
