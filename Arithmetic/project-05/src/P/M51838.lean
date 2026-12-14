module
public import P.M82343
public import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open NumberField Height Module MvPolynomial w439130.V.w618655

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]

abbrev w349648 (ι : Type) (T : Finset ι) (r : ℕ) : Type :=
  {i : ι // i ∉ T} ⊕ (Fin (r + 1) × Fin (r + 1) × Bool)

def w026227 (T : Finset ι) (r : ℕ) (i : ι) : T ⊕ w349648 ι T r :=
  if h : i ∈ T then .inl ⟨i, h⟩ else .inr (.inl ⟨i, h⟩)

def w291695 (T : Finset ι) {r : ℕ} (b l : Fin (r + 1)) (β : Bool) : T ⊕ w349648 ι T r :=
  .inr (.inr (b, l, β))

open Classical in
def w555361 (T : Finset ι) (w528699 : ι → MvPolynomial ι ℤ) {r : ℕ} (w972207 : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) : w349648 ι T r → MvPolynomial (T ⊕ w349648 ι T r) ℤ
  | .inl i => rename (w026227 T r) (w528699 i)
  | .inr (b, l, false) => if z b = 0 then X (w291695 T b l false) else
      X (w026227 T r (w972207 b)) * X (w291695 T b l false) - X (w026227 T r (w972207 l))
  | .inr (b, l, true) => X (w291695 T b l true) - 1 - X (w291695 T b l false)

def w379634 (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) : T ⊕ w349648 ι T r → F
  | .inl t => x t
  | .inr (.inl i) => x i
  | .inr (.inr (b, l, false)) => z l / z b
  | .inr (.inr (b, l, true)) => 1 + z l / z b

def w794967 (T : Finset ι) {r : ℕ} (v : T → ι → F) (w972207 : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) (s : T) : T ⊕ w349648 ι T r → F
  | .inl t => if s = t then 1 else 0
  | .inr (.inl i) => v s i
  | .inr (.inr (b, l, _)) => (v s (w972207 l) - z l / z b * v s (w972207 b)) / z b

omit [Fintype ι] in
private theorem w356939 (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F)
    (i : ι) : w379634 T x z (w026227 T r i) = x i := by
  unfold w026227; split_ifs <;> rfl

omit [Fintype ι] in
private theorem w166349 (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) :
    w379634 T x z ∘ w026227 T r = x :=
  funext (w356939 T x z)

omit [Fintype ι] in
private theorem w982052 (T : Finset ι) (r : ℕ) : Function.Injective (w026227 T r) := by
  intro i j h
  unfold w026227 at h
  split_ifs at h <;> simp_all

omit [Fintype ι] in
private theorem w409820 (T : Finset ι) (r : ℕ) (i : ι)
    (k : Fin (r + 1) × Fin (r + 1) × Bool) : w026227 T r i ≠ .inr (.inr k) := by
  unfold w026227; split_ifs <;> simp

omit [Fintype ι] in
private theorem w980372 (T : Finset ι) (r : ℕ) (t : T) : w026227 T r (t : ι) = .inl t := by
  simp [w026227, t.2]

omit [Fintype ι] in
private theorem w030744 (T : Finset ι) (r : ℕ) (i : {i : ι // i ∉ T}) :
    w026227 T r (i : ι) = .inr (.inl i) := by
  simp [w026227, i.2]

omit [Fintype ι] in
private theorem w536083 (T : Finset ι) {r : ℕ} (v : T → ι → F) (w972207 : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0) (s : T) (i : ι) :
    w794967 T v w972207 z s (w026227 T r i) = v s i := by
  unfold w026227
  split_ifs with h
  · exact (hv1 s ⟨i, h⟩).symm
  · rfl

private theorem w828257 {σ τ : Type} (f : σ → τ) (k : τ) (hk : ∀ i, f i ≠ k)
    (p : MvPolynomial σ ℤ) : pderiv k (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a h => simp [Derivation.leibniz, h, hk a]

private theorem w499235 {σ : Type} [DecidableEq σ] (y : σ → F) (j k : σ) :
    aeval y (pderiv j (X k : MvPolynomial σ ℤ)) = if k = j then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp

omit [Fintype ι] in
private theorem w912905 (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (P : MvPolynomial ι ℤ) (t : T) :
    aeval (w379634 T x z) (pderiv (.inl t) (rename (w026227 T r) P)) =
      aeval x (pderiv (t : ι) P) := by
  rw [← w980372 T r t, pderiv_rename (w982052 T r), aeval_rename, w166349]

omit [Fintype ι] in
private theorem w830440 (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (P : MvPolynomial ι ℤ) (k : {i : ι // i ∉ T}) :
    aeval (w379634 T x z) (pderiv (.inr (.inl k)) (rename (w026227 T r) P)) =
      aeval x (pderiv (k : ι) P) := by
  rw [← w030744 T r k, pderiv_rename (w982052 T r), aeval_rename,
    w166349]

omit [Fintype ι] in
private theorem w803296 (T : Finset ι) {r : ℕ} (P : MvPolynomial ι ℤ)
    (k : Fin (r + 1) × Fin (r + 1) × Bool) :
    pderiv (.inr (.inr k)) (rename (w026227 T r) P) = 0 :=
  w828257 _ _ (fun i => w409820 T r i k) P

theorem w497423 (T : Finset ι) (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : w991101 T w528699 x) {r : ℕ} (w972207 : Fin (r + 1) → ι) (z : Fin (r + 1) → F)
    (hxc : ∀ l, x (w972207 l) = z l) (v : T → ι → F)
    (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0)
    (w573381 : ∀ s, ∀ i ∉ T, ∑ j, v s j * aeval x (pderiv j (w528699 i)) = 0) :
    w439130.V.w618655.v732650 (w555361 T w528699 w972207 z) (w379634 T x z) (w794967 T v w972207 z) := by
  have hcomp := w166349 T (r := r) x z
  refine ⟨?_, ?_, fun s t => rfl, ?_⟩
  · rintro (i | ⟨b, l, _ | _⟩)
    · simp [w555361, aeval_rename, hcomp, hx.1 i i.2]
    · by_cases hb : z b = 0
      · simp [w555361, hb, w291695, w379634]
      · simp only [w555361, hb, ↓reduceIte, map_sub, map_mul, aeval_X, w356939, hxc,
          w291695]
        change z b * (z l / z b) - z l = 0
        rw [mul_div_cancel₀ _ hb, sub_self]
    · simp [w555361, w291695, w379634]
  · intro w557112
    obtain ⟨u, hu, w344452⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr w557112
    apply hu
    have w908846 : ∀ j,
        ∑ k, aeval (w379634 T x z) (pderiv (.inr k) (w555361 T w528699 w972207 z j)) * u k = 0 :=
      fun j => by simpa [Matrix.mulVec, dotProduct] using congrFun w344452 j
    have w536946 : ∀ i, u (.inl i) = 0 := by
      have hw := hx.2 (fun l => if h : l ∈ T then 0 else u (.inl ⟨l, h⟩))
        (fun l hl => by simp [hl])
        (fun i hi => by
          have h := w908846 (.inl ⟨i, hi⟩)
          rw [Fintype.sum_sum_type] at h
          simp only [w555361, w830440, w803296, map_zero, zero_mul,
            Finset.sum_const_zero, add_zero] at h
          rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
            Finset.sum_eq_zero (fun k _ => by simp [k.2]), zero_add, ← h]
          exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k => by simp [k.2, mul_comm])
      intro i
      simpa [i.2] using congrFun hw i
    have hquot : ∀ b l, u (.inr (b, l, false)) = 0 := by
      intro b l
      have h := w908846 (.inr (b, l, false))
      rw [Fintype.sum_sum_type] at h
      by_cases hb : z b = 0
      · simpa [w555361, hb, w291695, -pderiv_X, w499235, w536946] using h
      · simpa [w555361, hb, w291695, -pderiv_X, w499235, Derivation.leibniz, w536946,
          w409820, w356939, hxc] using h
    have hshift : ∀ b l, u (.inr (b, l, true)) = 0 := by
      intro b l
      have h := w908846 (.inr (b, l, true))
      rw [Fintype.sum_sum_type] at h
      simpa [w555361, w291695, -pderiv_X, w499235, w536946, hquot, Finset.sum_sub_distrib,
        sub_mul] using h
    funext j
    rcases j with i | ⟨b, l, _ | _⟩
    · exact w536946 i
    · exact hquot b l
    · exact hshift b l
  · intro s j
    rcases j with i | ⟨b, l, _ | _⟩
    · simp only [w555361]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [w912905, w830440, w803296, map_zero,
        mul_zero, Finset.sum_const_zero, add_zero]
      have h := w573381 s i i.2
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h
      rw [← h]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun t _ => ?_
        rw [hv1]
        rfl
      · exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k => rfl
    · by_cases hb : z b = 0
      · simp [w555361, hb, w291695, -pderiv_X, w499235, w794967]
      · simp only [w555361, hb, ↓reduceIte, w291695, map_sub, Derivation.leibniz, smul_eq_mul,
          map_add, map_mul, aeval_X, w356939, hxc, w499235, mul_ite, mul_one,
          mul_zero, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, w536083 T v w972207 z hv1]
        change (v s (w972207 l) - z l / z b * v s (w972207 b)) / z b * z b + v s (w972207 b) * (z l / z b) -
          v s (w972207 l) = 0
        field_simp
        ring
    · simp [w555361, w291695, -pderiv_X, w499235, w794967, mul_sub,
        Finset.sum_sub_distrib]

omit [Fintype ι] in
theorem w815262 (T : Finset ι) (w528699 : ι → MvPolynomial ι ℤ) {m : ℕ}
    (hm : ∀ i ∉ T, v992012 m (w528699 i)) {r : ℕ} (w972207 : Fin (r + 1) → ι) (z : Fin (r + 1) → F)
    (j : w349648 ι T r) : v992012 (m + 3) (w555361 T w528699 w972207 z j) := by
  rcases j with i | ⟨b, l, _ | _⟩
  · exact ((hm i i.2).rename _).mono (by omega)
  · by_cases hb : z b = 0
    · simp only [w555361, hb, ↓reduceIte]
      exact (w721313 _).mono (by omega)
    · simp only [w555361, hb, ↓reduceIte]
      exact (((w721313 _).mul (w721313 _)).v121055 ((w721313 _).mono (by norm_num))).mono
        (by omega)
  · exact (((w721313 _).v121055 (w002415 1)).v121055 ((w721313 _).mono (by norm_num))).mono
      (by omega)

theorem w168657 (T : Finset ι) (r : ℕ) :
    Fintype.card (T ⊕ w349648 ι T r) = Fintype.card ι + 2 * (r + 1) ^ 2 := by
  have hT := Finset.card_le_univ T
  have hr : (r + 1) * ((r + 1) * 2) = 2 * (r + 1) ^ 2 := by ring
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_coe, Fintype.card_subtype_compl]
  omega

end w387988.w607049.w782690
