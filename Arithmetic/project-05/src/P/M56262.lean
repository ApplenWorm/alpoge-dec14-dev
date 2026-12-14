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
  · exact WithBot.bot_lt_coe e
  · exact w570408 (h hf)

theorem w069733 {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e) (h : e + m ≤ e') :
    (u * f).degree < e' := w091689 fun w713276 => by
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul w713276)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem w400986 {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e := w570408 (by simpa using h)

theorem w429412 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (w881701 g i).natDegree ≤ 1 := natDegree_linear_le

theorem w628479 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) : (w881701 g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (w429412 g i)

def v072991 (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := w881701 g 0 ^ j * w881701 g 1 ^ (e - 1 - j)

theorem w371739 (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (w881701 g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  w570408 (by have := w628479 g 1 (e - 1 - j); omega)

theorem w186917 (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (v072991 g e j).degree < e :=
  w069733 (w628479 g 0 j) (w371739 g h) (by omega)

theorem w265738 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]} (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • v072991 g e j := by
  have hu : IsUnit (w741098 g e).det := (w879700 hg e).isUnit
  refine ⟨(w741098 g e)⁻¹.mulVec fun i => f.coeff i, ?_⟩
  ext n
  rw [finsetSum_coeff]
  rcases lt_or_ge n e with hn | hn
  · have : (w741098 g e).mulVec ((w741098 g e)⁻¹.mulVec fun i => f.coeff i) ⟨n, hn⟩ = f.coeff n := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [← this, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [w741098, v072991, mul_comm]
  · rw [(degree_lt_iff_coeff_zero f e).1 hf n hn]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [coeff_smul, (degree_lt_iff_coeff_zero _ e).1 (w186917 g j.2) n hn, smul_zero]).symm

def v821038 (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def w083684 (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K := fun r i => (T (X ^ (i : ℕ))).coeff r

theorem v698431 (e : ℕ) (c : K) (f : K[X]) (w : M.W) : v821038 e (c • f) w = c • v821038 e f w := by
  funext r; simp [v821038, mul_smul]
theorem w086866 {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    v821038 e (∑ j ∈ s, f j) w = ∑ j ∈ s, v821038 e (f j) w := by
  funext r; simp [v821038, finsetSum_coeff, Finset.sum_smul]

theorem w756317 (u : K[X]) (e e' : ℕ) : w165934 u e e' = w083684 (LinearMap.mulLeft K u) e e' := rfl

theorem w033844 (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  have : f = ∑ i : Fin e, f.coeff i • X ^ (i : ℕ) := by
    rw [sum_fin (fun i a => a • (X : K[X]) ^ i) (by simp) hf]
    simpa only [smul_eq_C_mul] using (sum_C_mul_X_pow_eq f).symm
  conv_rhs => rw [this]
  simp [finsetSum_coeff, mul_comm]

theorem w130526 (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e) (w : M.W) :
    v089970 M.W (w083684 T e e') (v821038 e f w) = v821038 e' (T f) w := by
  funext r
  simp only [w830422, w083684, v821038, ← mul_smul, ← Finset.sum_smul, w033844 T hf]

theorem w117528 (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e') :
    w083684 S e' e'' * w083684 T e e' = w083684 (S ∘ₗ T) e e'' := by
  ext r i
  exact w033844 S (h i i.2) r

theorem w767228 (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ) (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) : (A.map (w083684 T e e')).map (w083684 S e' e'') = A.map (w083684 (S ∘ₗ T) e e'') := by
  rw [v747052.Sub.v708928, w117528 S T e'' h]

theorem w015299 (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') (A : M.Sub (Fin e)) :
    (A.map (w165934 u e e')).map (w165934 v e' e'') = A.map (w165934 (v * u) e e'') := by
  rw [w756317, w756317, w756317, w767228 _ _ _ fun i hi => w069733 le_rfl (w400986 hi) h,
    LinearMap.mulLeft_mul]

theorem w725033 (e : ℕ) : w083684 (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [w083684, coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem w584919 {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    w083684 (∑ j ∈ s, T j) e e' = ∑ j ∈ s, w083684 (T j) e e' := by
  ext r i
  simp [w083684, finsetSum_coeff, Matrix.sum_apply]

theorem w234962 {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    v089970 M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, v089970 M.W (t j) x := by
  funext r
  simp only [w830422, Matrix.sum_apply, Finset.sum_smul, Finset.sum_apply]
  exact Finset.sum_comm

theorem w210691 (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    v089970 M.W (w741098 g e) x = ∑ i : Fin e, v821038 e (v072991 g e i) (x i) := by
  funext r
  simp only [w830422, Finset.sum_apply]
  rfl

def v347674 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (w264436 fun j : Fin e => A j).map (w741098 g e)

theorem w560771 (A : ℕ → M.Sub Unit) (e : ℕ) : v347674 1 A e = w264436 fun j : Fin e => A j := by
  rw [v347674, w593872, v747052.Sub.v117787]

theorem w308316 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e) {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : v821038 e (v072991 g e j) w ∈ (v347674 g A e).1 := by
  refine ⟨Pi.single ⟨j, hj⟩ w, (w380618 _ _).2 fun i => ?_, ?_⟩
  · by_cases h : i = ⟨j, hj⟩
    · simpa [h] using hw
    · rw [Pi.single_eq_of_ne h]; exact (A i).1.zero_mem
  · rw [w210691, Finset.sum_eq_single ⟨j, hj⟩ (fun i _ h => ?_) (by simp), Pi.single_eq_same]
    funext r; simp [v821038, h]

theorem w629689 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    v821038 e (w881701 g 0 ^ i * f) w ∈ (v347674 g A e).1 := by
  obtain ⟨c, rfl⟩ := w265738 hg hf
  rw [Finset.mul_sum, w086866]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hj := j.2
  have : w881701 g 0 ^ i * v072991 g (e - i) j = v072991 g e (i + j) := by
    rw [v072991, v072991, pow_add, mul_assoc, show e - i - 1 - j = e - 1 - (i + j) by omega]
  rw [mul_smul_comm, v698431, this]
  exact Submodule.smul_mem _ _ (w308316 g A (by omega) (hw _ (by omega)))

theorem w359665 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')} (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → v821038 e' (T (v072991 g e i)) w ∈ B.1) :
    (v347674 g A e).map (w083684 T e e') ≤ B := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [w210691, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [w130526 T e' (w186917 g i.2)]
  exact h i i.2 _ ((w380618 _ _).1 hx i)

theorem w589120 (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ) (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (v072991 g e i) = w881701 g' 0 ^ σ i * f) :
    (v347674 g A e).map (w083684 T e e') ≤ v347674 g' A' e' := by
  refine w359665 g A T fun i hi w hw => ?_
  obtain ⟨f, hf, e⟩ := h i hi
  rw [e]
  exact w629689 hg' A' (fun r hr => hA i r hr hw) hf

theorem w112608 {a : w889322 M} (h : a.v813164) {e e' : ℕ} (he : e ≤ e') : (a e).map (w165934 1 e e') ≤ a e' := by
  induction e', he using Nat.le_induction with
  | base => rw [w756317, LinearMap.mulLeft_one, w725033, v747052.Sub.v117787]
  | succ n hn ih =>
    have := (v747052.Sub.v146988 _ ih).trans (h 0 1 n)
    rw [w132857, w015299 _ _ _ (by simpa using hn)] at this
    simpa using this

theorem w821195 {a : w889322 M} (h : a.v813164) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (w165934 (X ^ i) e e') ≤ a e' := by
  induction i generalizing e with
  | zero => simpa using w112608 h he
  | succ i ih =>
    have := (v747052.Sub.v146988 _ (h 1 0 e)).trans (ih (e := e + 1) (by omega))
    rw [w132857, w015299 _ _ _ (by simp)] at this
    simpa [pow_succ] using this

theorem w386701 {a : w889322 M} (h : a.v813164) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (w165934 u e e') ≤ a e' := by
  have : w165934 u e e' = ∑ i ∈ Finset.range (u.natDegree + 1), u.coeff i • w165934 (X ^ i) e e' := by
    ext r j
    conv_lhs => rw [w165934, u.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp [Matrix.sum_apply, w165934, mul_assoc]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, w234962]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [w744018]
  exact Submodule.smul_mem _ _ (w821195 h i (by have := Finset.mem_range.1 hi; omega) ⟨x, hx, rfl⟩)

end v522024
end w904492
end w357961
