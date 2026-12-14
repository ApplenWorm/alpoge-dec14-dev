import P.M04593
import P.M32220

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def v753664 (y : w877358 k K) (a : K) (c : k) : Prop := y.v494659 0 a ∧ y.val a = c

variable [w030724 k K] (cl : w325526) {y : w877358 k K} {a a' : K} {c c' : k}
include cl

theorem w943420 {X : Frame k K} {w : ℕ} : a ∈ X.R w 0 ↔ ∀ y : w877358 k K, y.v494659 (-(w * X.K y)) a := by
  rw [Frame.R, cl.w335429]
  simp

theorem v753664.const (c : k) : v753664 y (algebraMap k K c) c :=
  ⟨y.w133803 cl.w041664 c, y.w154774 cl.w633397 cl.w252861 cl.w041664 cl.w701526 c⟩

theorem v753664.add (h : v753664 y a c) (h' : v753664 y a' c') : v753664 y (a + a') (c + c') :=
  ⟨cl.w252861 k K y 0 _ _ h.1 h'.1, by rw [y.v854966 cl.w633397 cl.w252861 cl.w041664 cl.w701526 h.1 h'.1, h.2, h'.2]⟩

theorem v753664.mul (h : v753664 y a c) (h' : v753664 y a' c') : v753664 y (a * a') (c * c') :=
  ⟨by simpa using y.w058150 cl.w633397 h.1 h'.1,
    by rw [y.v939105 cl.w633397 cl.w252861 cl.w041664 cl.w701526 h.1 h'.1, h.2, h'.2]⟩

theorem v753664.smul (h : v753664 y a c) (e : k) : v753664 y (e • a) (e * c) := by
  rw [Algebra.smul_def]
  exact (v753664.const cl e).mul cl h

theorem v753664.v480196 (h : v753664 y a c) : v753664 y (-a) (-c) := by simpa using h.smul cl (-1)

theorem v753664.v121055 (h : v753664 y a c) (h' : v753664 y a' c') : v753664 y (a - a') (c - c') := by
  simpa [sub_eq_add_neg] using h.add cl (h'.v480196 cl)

theorem v753664.v078602 {ι : Type} (s : Finset ι) {f : ι → K} {g : ι → k} (h : ∀ i ∈ s, v753664 y (f i) (g i)) :
    v753664 y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using v753664.const cl (y := y) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add cl (ih fun j hj => h j (by simp [hj]))

theorem v753664.v227210 {ι : Type} (s : Finset ι) {f : ι → K} {g : ι → k} (h : ∀ i ∈ s, v753664 y (f i) (g i)) :
    v753664 y (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using v753664.const cl (y := y) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul cl (ih fun j hj => h j (by simp [hj]))

theorem v753664.pow (h : v753664 y a c) (n : ℕ) : v753664 y (a ^ n) (c ^ n) := by
  simpa using v753664.v227210 cl (Finset.range n) fun _ _ => h

theorem v753664.w358285 (h : y.v494659 1 (a - algebraMap k K c)) : v753664 y a c :=
  ⟨by simpa using cl.w252861 k K y 0 _ _ (y.w826404 zero_le_one h) (y.w133803 cl.w041664 c),
    y.v994837 cl.w633397 cl.w252861 cl.w041664 cl.w701526 h⟩

theorem v753664.v494659 (h : v753664 y a c) : y.v494659 1 (a - algebraMap k K c) := h.2 ▸ cl.w701526 k K y a h.1

theorem v753664.v308409 (h : v753664 y a c) (hc : c ≠ 0) : v753664 y a⁻¹ c⁻¹ := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hc (h.2.symm.trans (by simpa using (v753664.const cl (y := y) 0).2))
  have h0 : y.v494659 0 a⁻¹ := by
    rw [y.w428718 (inv_ne_zero ha), y.w926864 cl.w633397 ha]
    by_contra h1
    exact hc (h.2.symm.trans (v753664.w358285 cl (by simpa using (y.w428718 ha).mpr (by omega))).2)
  have h1 := (h.mul cl ⟨h0, rfl⟩).2
  rw [mul_inv_cancel₀ ha, show y.val (1 : K) = 1 by simpa using (v753664.const cl (y := y) 1).2] at h1
  exact ⟨h0, eq_inv_of_mul_eq_one_right h1.symm⟩

theorem v753664.v798554 (h : ¬y.v494659 0 a) : v753664 y a⁻¹ 0 := by
  have ha : a ≠ 0 := fun e => h (.inl e)
  rw [y.w428718 ha] at h
  exact v753664.w358285 cl (by simpa using (y.w428718 (inv_ne_zero ha)).mpr (by rw [y.w926864 cl.w633397 ha]; omega))

theorem w981926 {n : ℤ} (h : y.v494659 n a) (m : ℕ) : y.v494659 (m * n) (a ^ m) := by
  induction m with
  | zero => simpa using y.w133803 cl.w041664 1
  | succ m ih => simpa [pow_succ, add_mul] using y.w058150 cl.w633397 ih h

theorem v753664.v809484 {X : Frame k K} (h : v753664 y X.x c) {s : ℕ} (b : Fin s → k) : v753664 y (v809484 X b) (∏ i, (c - b i)) :=
  v753664.v227210 cl _ fun i _ => h.v121055 cl (.const cl (b i))

theorem w404452 (X : Frame k K) (h : y.v494659 0 a) : y.v494659 (-X.K y) (X.D a) := by
  have hz := y.w768506 cl.w477299
  obtain ⟨h1, h2⟩ := X.w992032 cl.w041664 cl.w348956 cl.w302471 cl.w381394 y hz
  have h3 := (cl.w078483 k K y y.v901826 (((X.D y.v901826)⁻¹ • X.D).restrictScalars ℤ) 0 hz (by simp)).1.mpr
    (by simp [h1]) a ((cl.w130204 k K y a).mpr h)
  have h4 := y.w058150 cl.w633397 ((y.w428718 h1).mpr le_rfl) ((cl.w130204 k K y _).mp h3)
  simpa [h1, h2] using h4

end w439130.w893729.v999155
