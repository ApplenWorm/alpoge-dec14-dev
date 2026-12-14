import P.M93877
import P.M98433
import P.M31363
import P.M14512
import P.M04683

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w461448
open w581521 w581521.L Matrix
variable {K : Type} [Field K] [CharZero K]
section
variable {n : ℕ} {A E F H H' : w427199 n K} {u v : w295602 n K} {l : ℤ}

def w210908 (H : w427199 n K) (v : w295602 n K) : Prop := H *ᵥ H *ᵥ H *ᵥ H *ᵥ H *ᵥ v = (5 : K) • H *ᵥ H *ᵥ H *ᵥ v - (4 : K) • H *ᵥ v
def v840495 (H : w427199 n K) (c : ℤ) (v w : w295602 n K) : w295602 n K := H *ᵥ w + (c : K) • v
def v424999 (H : w427199 n K) (l : ℤ) (v : w295602 n K) : w295602 n K :=
  (24 : K)⁻¹ • v840495 H (l ^ 4 - 5 * l ^ 2 + 4) v (v840495 H (l ^ 3 - 5 * l) v (v840495 H (l ^ 2 - 5) v (v840495 H l v v)))
theorem w252737 (p : w210908 H v) (b : |l| ≤ 2) : H *ᵥ v424999 H l v = (l : K) • v424999 H l v := by
  simp only [v424999, v840495, mulVec_add, mulVec_smul]
  rw [p]
  obtain ⟨b, c⟩ := abs_le.1 b
  interval_cases l <;> (push_cast; module)
theorem w452784 (H : w427199 n K) {W : Submodule K (w295602 n K)} (h : ∀ l : ℤ, |l| ≤ 2 → v424999 H l v ∈ W) : v ∈ W := by
  have : v = v424999 H (-2) v + (-4 : K) • v424999 H (-1) v + (6 : K) • v424999 H 0 v + (-4 : K) • v424999 H 1 v + v424999 H 2 v := by
    simp only [v424999, v840495, mulVec_add, mulVec_smul]; push_cast; module
  rw [this]
  exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (h _ (by decide)) (W.smul_mem _ (h _ (by decide))))
    (W.smul_mem _ (h _ (by decide)))) (W.smul_mem _ (h _ (by decide)))) (h _ (by decide))
theorem w323856 {μ : K} (c : ∀ v, A *ᵥ H *ᵥ v = H *ᵥ A *ᵥ v) (w : A *ᵥ v = μ • v) : A *ᵥ v424999 H l v = μ • v424999 H l v := by
  simp only [v424999, v840495, mulVec_add, mulVec_smul, c, w]; module
theorem w036326 {μ : K} (c : ∀ v, A *ᵥ H *ᵥ v = H *ᵥ A *ᵥ v - μ • A *ᵥ v) (w : A *ᵥ v = u) (q : H *ᵥ u = (μ - 2) • u) :
    A *ᵥ v424999 H (-2) v = u := by
  simp only [v424999, v840495, mulVec_add, mulVec_sub, mulVec_smul, c, w, q]; push_cast; module
theorem v651521 (p : w210908 H v) (w : H *ᵥ v = (l : K) • v) (b : 2 < |l|) : v = 0 := by
  have z : (((l + 2) * (l + 1) * l * (l - 1) * (l - 2) : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by
    simp only [ne_eq, mul_eq_zero, not_or]; rcases lt_abs.1 b with b | b <;> omega)
  simp only [w210908, w, mulVec_smul] at p
  refine (smul_eq_zero.1 ?_).resolve_left z
  push_cast
  linear_combination (norm := module) p

variable (w694113 : ∀ v, E *ᵥ E *ᵥ E *ᵥ v = 0) (w160708 : ∀ v, E *ᵥ F *ᵥ v = F *ᵥ E *ᵥ v + H *ᵥ v)
  (he : ∀ v, H *ᵥ E *ᵥ v = E *ᵥ H *ᵥ v + (2 : K) • E *ᵥ v)
include w694113 w160708 he
theorem v150566 (v) : E *ᵥ E *ᵥ H *ᵥ v = (-2 : K) • E *ᵥ E *ᵥ v := by
  have := w694113 (F *ᵥ v)
  simp only [w160708, he, mulVec_add, mulVec_smul] at this
  rw [w694113, mulVec_zero] at this
  linear_combination (norm := module) (3 : K)⁻¹ • this
theorem w155372 (z : E *ᵥ E *ᵥ v = 0) : H *ᵥ H *ᵥ E *ᵥ v = (3 : K) • H *ᵥ E *ᵥ v - (2 : K) • E *ᵥ v := by
  have : H *ᵥ E *ᵥ E *ᵥ F *ᵥ v = (2 : K) • E *ᵥ E *ᵥ F *ᵥ v := by
    generalize F *ᵥ v = w
    simp only [he, mulVec_add, mulVec_smul, v150566 w694113 w160708 he]; module
  simp only [w160708, he, mulVec_add, mulVec_smul, z, mulVec_zero] at this ⊢
  linear_combination (norm := module) (2 : K)⁻¹ • this
theorem w951576 (z : E *ᵥ v = 0) : H *ᵥ H *ᵥ H *ᵥ v = (3 : K) • H *ᵥ H *ᵥ v - (2 : K) • H *ᵥ v := by
  have e : E *ᵥ F *ᵥ v = H *ᵥ v := by rw [w160708, z, mulVec_zero, zero_add]
  refine e ▸ w155372 w694113 w160708 he ?_
  simpa only [e, z, mulVec_zero, smul_zero, add_zero] using (he v).symm
theorem w534115 (z : E *ᵥ (H *ᵥ v + (2 : K) • v) = 0) : w210908 H v := by
  have k := w951576 w694113 w160708 he z
  have k' := congrArg (H *ᵥ ·) k
  simp only [w210908, mulVec_add, mulVec_sub, mulVec_smul] at k k' ⊢
  linear_combination (norm := module) k + k'
theorem v799560 (v) : E *ᵥ (H *ᵥ H *ᵥ H *ᵥ v + (3 : K) • H *ᵥ H *ᵥ v + (2 : K) • H *ᵥ v) = 0 := by
  have := w155372 w694113 w160708 he (v := H *ᵥ v + (2 : K) • v) (by simp only [mulVec_add, mulVec_smul, v150566 w694113 w160708 he]; module)
  simp only [he, mulVec_add, mulVec_smul] at this ⊢
  linear_combination (norm := module) this
theorem w734003 (v) : w210908 H (H *ᵥ v) := by
  have k := w951576 w694113 w160708 he (v799560 w694113 w160708 he v)
  simp only [w210908, mulVec_add, mulVec_smul] at k ⊢
  linear_combination (norm := module) k
variable (hf : ∀ v, H *ᵥ F *ᵥ v = F *ᵥ H *ᵥ v - (2 : K) • F *ᵥ v)
include hf
theorem w658416 (z : H *ᵥ H *ᵥ v = 0) : H *ᵥ v = 0 := by
  have h1 : E *ᵥ H *ᵥ v = 0 := by
    have := v799560 w694113 w160708 he v
    simp only [z, mulVec_add, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (2 : K)⁻¹ • this
  have h2 : E *ᵥ E *ᵥ v = 0 := by
    have := v150566 w694113 w160708 he v
    rw [h1, mulVec_zero] at this
    linear_combination (norm := module) (2 : K)⁻¹ • this
  have h3 : F *ᵥ H *ᵥ v = 0 := by
    have := w734003 w694113 w160708 he (F *ᵥ v)
    simp only [w210908, hf, z, mulVec_sub, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (-48 : K)⁻¹ • this
  have h4 : F *ᵥ F *ᵥ v = 0 := by
    have := w734003 w694113 w160708 he (F *ᵥ F *ᵥ v)
    simp only [w210908, hf, h3, mulVec_sub, mulVec_smul, mulVec_zero] at this
    linear_combination (norm := module) (2880 : K)⁻¹ • this
  have h5 : E *ᵥ E *ᵥ F *ᵥ F *ᵥ v = 0 := by rw [h4, mulVec_zero, mulVec_zero]
  simp only [w160708, he, hf, h1, h2, h3, mulVec_add, mulVec_sub, mulVec_smul, mulVec_zero] at h5
  linear_combination (norm := module) (-2 : K)⁻¹ • h5
theorem w682313 (v) : w210908 H v := by
  have k := w734003 w694113 w160708 he v
  have := w658416 w694113 w160708 he hf (v := H *ᵥ H *ᵥ H *ᵥ H *ᵥ v - (5 : K) • H *ᵥ H *ᵥ v + (4 : K) • v) (by
    simp only [w210908, mulVec_add, mulVec_sub, mulVec_smul] at k ⊢; linear_combination (norm := module) k)
  simp only [w210908, mulVec_add, mulVec_sub, mulVec_smul] at this ⊢
  linear_combination (norm := module) this
end

variable {D : w063846}
section
variable {e h f x v : w295602 D.n K} {μ ν : K}
def w561525 (e h f : w295602 D.n K) : Prop := ad D.L K e ^ 3 = 0 ∧ ad D.L K e *ᵥ f = h ∧
  ad D.L K h *ᵥ e = (2 : K) • e ∧ ad D.L K h *ᵥ f = -((2 : K) • f)
omit [CharZero K] in
theorem w915672 (t : ad D.L K e ^ 3 = 0) (v) : ad D.L K e *ᵥ ad D.L K e *ᵥ ad D.L K e *ᵥ v = 0 := by
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', t, zero_mulVec]
omit [CharZero K] in
theorem w246440 (t : ad D.L K e *ᵥ f = h) (v) : ad D.L K e *ᵥ ad D.L K f *ᵥ v = ad D.L K f *ᵥ ad D.L K e *ᵥ v + ad D.L K h *ᵥ v := by
  rw [v511422, t, add_comm]
omit [CharZero K] in
theorem w364621 (t : ad D.L K h *ᵥ e = μ • e) (v) : ad D.L K h *ᵥ ad D.L K e *ᵥ v = ad D.L K e *ᵥ ad D.L K h *ᵥ v + μ • ad D.L K e *ᵥ v := by
  rw [w246440 t, w758509, smul_mulVec]
omit [CharZero K] in
theorem w223599 (t : ad D.L K h *ᵥ e = μ • e) (s : ad D.L K h *ᵥ v = ν • v) :
    ad D.L K h *ᵥ ad D.L K e *ᵥ v = (ν + μ) • ad D.L K e *ᵥ v := by rw [w364621 t, s, mulVec_smul, add_smul]
omit [CharZero K] in
theorem v888293 (t : ad D.L K h *ᵥ e = 0) (v) : ad D.L K h *ᵥ ad D.L K e *ᵥ v = ad D.L K e *ᵥ ad D.L K h *ᵥ v := by
  rw [w246440 t, w611040, zero_mulVec, add_zero]
theorem w965829 (t : w561525 e h f) (v) : w210908 (ad D.L K h) v := w682313 (w915672 t.1) (w246440 t.2.1) (w364621 t.2.2.1) (fun v => by
  rw [w246440 t.2.2.2, w846479, w758509, neg_mulVec, smul_mulVec, sub_eq_add_neg]) v
theorem w168533 (t : ad D.L K e ^ 3 = 0) (s : (ad D.L K e * ad D.L K e) *ᵥ f = (-2 : K) • e) :
    w561525 e (ad D.L K e *ᵥ f) (v424999 (ad D.L K (ad D.L K e *ᵥ f)) (-2) f) := by
  have w : ad D.L K (ad D.L K e *ᵥ f) *ᵥ e = (2 : K) • e := by rw [w605519, mulVec_mulVec, s, neg_smul, neg_neg]
  refine ⟨t, w036326 (fun v => eq_sub_of_add_eq (w364621 w v).symm) rfl (by rw [w567354, sub_self, zero_smul]), w, ?_⟩
  rw [w252737 (w534115 (w915672 t) (w246440 rfl) (w364621 w) (by rw [mulVec_add, mulVec_smul, ← w364621 w, w567354])) (by decide)]
  push_cast; module
theorem w907449 (t : w561525 e h f) (o : ∀ l : ℤ, -1 ≤ l → ∀ w, ad D.L K h *ᵥ w = (l : K) • w → w ⬝ᵥ w825663 D.L K *ᵥ x = 0) :
    ad D.L K h *ᵥ x = (2 : K) • x := by
  refine sub_eq_zero.1 (w476069.w473444.v253188 (w084195 D.mem) fun v => ?_)
  refine w452784 (ad D.L K h) (W := LinearMap.ker ((dotProductBilin K K).flip _)) fun l b => ?_
  have g := w252737 (w965829 t v) b
  show v424999 _ l v ⬝ᵥ _ = 0
  generalize v424999 _ l v = w at g
  have k := w519622 (L := D.L) h w x
  rw [g, smul_dotProduct] at k
  rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← neg_eq_iff_eq_neg.2 k]
  rcases (abs_le.1 b).1.eq_or_lt with rfl | c
  · push_cast; module
  · rw [o l c w g]; module
theorem v202846 {h₁ h₂ : w295602 D.n K} {l₁ l₂ : ℤ} (t : ad D.L K e *ᵥ f = h) (p₁ : ∀ v, w210908 (ad D.L K h₁) v) (p₂ : ∀ v, w210908 (ad D.L K h₂) v)
    (w₁ : ad D.L K h₁ *ᵥ e = (2 : K) • e) (w₂ : ad D.L K h₂ *ᵥ f = (-2 : K) • f) (v₁ : ad D.L K h₁ *ᵥ v = (l₁ : K) • v)
    (v₂ : ad D.L K h₂ *ᵥ v = (l₂ : K) • v) (b₁ : 0 < l₁) (b₂ : l₂ < 0) : ad D.L K h *ᵥ v = 0 := by
  have := w246440 t v
  rw [v651521 (l := l₁ + 2) (p₁ (ad D.L K e *ᵥ v)) (by push_cast; exact w223599 w₁ v₁) (lt_abs.2 (.inl (by omega))),
    v651521 (l := l₂ + -2) (p₂ (ad D.L K f *ᵥ v)) (by push_cast; exact w223599 w₂ v₂) (lt_abs.2 (.inr (by omega))), mulVec_zero, mulVec_zero, zero_add] at this
  exact this.symm
end

open w399838.B w399838.B.w398112 Finset
open w299695 (E)
variable {R Q j k a : ℕ} {e x v w : w295602 D.n ℚ} {q : ℚ}
theorem w911302 (h : w123946 R q) : w384056 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, K.w891315.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := K.w891315.v308409 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ K.w891315.den p1 c' e']
open Polynomial in
theorem w789970 (h : w384056 R q) : w123946 R q := by
  have a0 : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  refine ⟨C (q.den : ℤ) * X + C (-q.num), fun z => a0 ((leadingCoeff_linear a0).symm.trans (leadingCoeff_eq_zero.2 z)),
    natDegree_linear_le.trans (q.den_pos.trans_le h.2), fun i => ?_, by simp⟩
  have := h.1
  have := h.2
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C, Int.abs_eq_natAbs]
  split_ifs <;> omega
theorem v663444 (g : w524132 R) (l : k ≤ 9 * (R * R)) : E k R ≤ A 1 R := by
  have t : ∀ x j, w299695.w731930 j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [w299695.w835149, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  have u : ∀ k, E k R ≤ ack 5 (R + 2 * k) := fun k => by
    induction k with
    | zero => exact (lt_ack_right 5 R).le
    | succ k i =>
      rw [w299695.w781078, show R + 2 * (k + 1) = R + 2 * k + 1 + 1 from rfl, ack_succ_succ 4, ack_succ_succ 4]
      exact (t _ _).trans (ack_mono_right 4 ((show _ ≤ ack 2 (ack 5 (R + 2 * k)) by rw [ack_two]; omega).trans
        (ack_mono_left _ (show 2 ≤ 4 by omega))))
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by unfold w524132 at g; omega⟩
  refine (u k).trans (le_of_le_of_eq (ack_mono_right 5 (le_trans ?_ ((N.v791119 r).trans (N.w641148 r)))) (ack_succ_succ 5 r).symm)
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 3 ≤ r + 3 by omega))
  have : 20 * (r + 3) ^ 2 ≤ (r + 3) * (r + 3) ^ 2 := Nat.mul_le_mul_right _ (by unfold w524132 at g; omega)
  nlinarith
theorem v072991 {n : ℕ} {T : Set (w295602 n ℤ)} (h : ⊤ ≤ Submodule.span ℚ (w684624 '' T)) : ∃ P : w427199 n ℤ, P.det ≠ 0 ∧ ∀ i, Pᵀ i ∈ T := by
  obtain ⟨κ, f, -, s, l⟩ := exists_linearIndependent' ℚ fun w : T => w684624 w.1
  rw [Set.image_eq_range, ← s] at h
  let σ := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk l h)
  refine ⟨(of fun i => (f (σ i)).1)ᵀ, fun z => ?_, fun i => (f (σ i)).2⟩
  have : IsUnit (of fun i => w684624 (f (σ i)).1) := linearIndependent_rows_iff_isUnit.1 (l.comp σ σ.injective)
  rw [det_transpose] at z
  exact ((isUnit_iff_isUnit_det _).1 this).ne_zero ((Int.cast_det (R := ℚ) _).symm.trans ((congrArg _ z).trans Int.cast_zero))

def w734571 (R j : ℕ) (v : w295602 D.n ℚ) : Prop := ∀ i, w384056 (E j R) (v i)
theorem w734571.mono (h : w734571 R j v) (l : j ≤ k) : w734571 R k v := fun i => w942054 (h i) (w299695.w848451 l R)
theorem w734571.v650697 (h : w734571 R j v) (k i) : w276613 k (E j R) (v i) := .v570375 (h i) le_rfl
theorem v246913 {c : ℤ} (b : |c| ≤ 99) : w276613 j Q c := ⟨99, w592996 b (by decide), .v952775⟩
theorem w573381 (g : w524132 Q) (l : D.n ≤ Q) {M : w427199 D.n ℚ} (m : w023567 j Q M) (b : ∀ i, w276613 j Q (v i)) (i) : w276613 (j + 4) Q ((M *ᵥ v) i) :=
  w276613.v078602 g (.v570375 ((Fintype.card_fin _).trans_le l)) fun i' => (m i i').mul (b i')
theorem v674267 (g : w524132 Q) (l : D.n ≤ Q) {M : w427199 D.n ℚ} (m : w023567 4 Q M) (b : ∀ i, w276613 0 Q (v i)) {c : ℤ} (d : |c| ≤ 99)
    (p : ∀ i, w276613 j Q (w i)) (i) : w276613 (j + 10) Q (v840495 M c v w i) :=
  (w573381 (j := j + 4) g l m.mono (fun i => (p i).mono) i).add ((v246913 d).mul (b i)).mono
variable (g : w524132 R) (s : v721114 D.L R)
include g
theorem w293828 (h : w734571 R j v) : ∃ (d : ℚ) (w : w295602 D.n ℤ), d ≠ 0 ∧ w684624 w = d • v ∧ ∀ i, |w i| ≤ E (j + 1) R := by
  have p := (E j R).factorial_pos
  refine ⟨(E j R).factorial, fun i => (((E j R).factorial : ℚ) * v i).num, Nat.cast_ne_zero.2 p.ne', funext fun i => ?_, fun i => ?_⟩
  · obtain ⟨c, e⟩ := Nat.dvd_factorial (v i).den_pos (h i).2
    refine Rat.coe_int_num_of_den_eq_one ?_
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  · rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.2 ((w276613.mul ⟨_, ⟨by simp, p⟩, (w299695.Le.v570375 (j := 0) le_rfl).v576702⟩ (h.v650697 2 i)).v791119 g).1
include s
theorem w555660 (h : w734571 R j x) : w023567 4 (E j R) (ad D.L ℚ x) := w657036 s (w299695.w524132.E g j) (w299695.w633640 j R) (h.v650697 0)
theorem w475068 (h : w734571 R j x) (b : w734571 R j v) : w734571 R (j + 1) (ad D.L ℚ x *ᵥ v) := fun i =>
  (w573381 (w299695.w524132.E g j) (w299695.w718892 j s.1) (w555660 g s h) (b.v650697 4) i).v791119 g
theorem w546939 (h : w734571 R j x) (b : w734571 R j v) {l : ℤ} (c : |l| ≤ 2) : w734571 R (j + 1) (v424999 (ad D.L ℚ x) l v) := fun i => by
  have t := fun j' w => @v674267 D _ j' v w (w299695.w524132.E g j) (w299695.w718892 j s.1) _ (w555660 g s h) (b.v650697 0)
  obtain ⟨c, d⟩ := abs_le.1 c
  refine (w276613.mul ((v246913 (c := 24) (by decide)).imp fun _ a => ⟨w212495 a.1, a.2⟩)
    (t _ _ ?_ (t _ _ ?_ (t _ _ ?_ (t _ _ ?_ (b.v650697 0)))) i)).v791119 g <;> interval_cases l <;> decide
theorem w989783 (h : w734571 R j e) (c : ad D.L ℚ e ^ 3 = 0) : ∃ z, w734571 R (j + 3) z ∧ (ad D.L ℚ e * ad D.L ℚ e) *ᵥ z = (-2 : ℚ) • e := by
  obtain ⟨z, hz'⟩ := w476069.w473444.w933909 (w084195 D.mem) ⟨3, c⟩
  have n := fun j => (Fintype.card_fin _).trans_le (w299695.w718892 j s.1)
  obtain ⟨G, p, b⟩ := v957874 _ _ _ _ (w299695.w524132.E g (j + 1)) (n _) (n _) fun x y =>
    (w023567.mul (w299695.w524132.E g j) (n j) (w555660 g s h) (w555660 g s h) x y).v791119 g
  refine ⟨G *ᵥ ((-2 : ℚ) • e), fun i => (w573381 (j := 1) (w299695.w524132.E g (j + 2)) (w299695.w718892 _ s.1) (fun x y => .v570375 (b x y) le_rfl)
    (fun i => (v246913 (c := -2) (by decide)).mul ((h.mono (by omega)).v650697 0 i)) i).v791119 g, ?_⟩
  generalize ad D.L ℚ e * ad D.L ℚ e = M at *
  rw [← hz', mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, p]
theorem w454723 {h : Fin a → w295602 D.n ℚ} (b : w734571 R j e) (c : ad D.L ℚ e ^ 3 = 0) (t : Finset (Fin a))
    (H : ∀ l ∈ t, w734571 R j (h l) ∧ (∀ v, w210908 (ad D.L ℚ (h l)) v) ∧ ad D.L ℚ (h l) *ᵥ e = (2 : ℚ) • e ∧ ∀ k ∈ t, ad D.L ℚ (h k) *ᵥ h l = 0) :
    ∃ z, w734571 R (j + 3 + #t) z ∧ (ad D.L ℚ e * ad D.L ℚ e) *ᵥ z = (-2 : ℚ) • e ∧ ∀ l ∈ t, ad D.L ℚ (h l) *ᵥ z = (-2 : ℚ) • z := by
  induction t using Finset.cons_induction with
  | empty => exact (w989783 g s b c).imp fun z a => ⟨a.1, a.2, by simp⟩
  | cons k t m ih =>
    obtain ⟨z, w617143, w020316, w209388⟩ := ih fun l p => let ⟨a, b, c, d⟩ := H l (mem_cons_of_mem p); ⟨a, b, c, fun k q => d k (mem_cons_of_mem q)⟩
    obtain ⟨w456038, w475049, w303567, w824431⟩ := H k (mem_cons_self _ _)
    refine ⟨v424999 (ad D.L ℚ (h k)) (-2) z, card_cons m ▸ w546939 g s (w456038.mono (by omega)) w617143 (by decide), w036326 (μ := 4) (fun v => ?_) w020316 ?_,
      (forall_mem_cons _ _).2 ⟨w252737 (w475049 z) (by decide), fun l p => w323856 (v888293 (w824431 l (mem_cons_of_mem p))) (w209388 l p)⟩⟩
    · simp only [← mulVec_mulVec, w364621 w303567, mulVec_add, mulVec_smul]; module
    · rw [mulVec_smul, w303567]; module
theorem w477868 {e : Fin a → w295602 D.n ℚ} (b : ∀ k, w734571 R 1 (e k)) (c : ∀ k, ad D.L ℚ (e k) ^ 3 = 0)
    (key : ∀ k h f, w561525 (e k) h f → ∀ j ≤ k, ad D.L ℚ h *ᵥ e j = (2 : ℚ) • e j) (t : Finset (Fin a)) :
    ∃ p : Fin a → w295602 D.n ℚ × w295602 D.n ℚ, ∀ k ∈ t, w734571 R (#t * (a + 5) + 1) (p k).1 ∧ w734571 R (#t * (a + 5) + 1) (p k).2 ∧
      w561525 (e k) (p k).1 (p k).2 ∧ ∀ l ∈ t, (k ≤ l → ad D.L ℚ (p l).1 *ᵥ (p k).2 = (-2 : ℚ) • (p k).2) ∧ ad D.L ℚ (p l).1 *ᵥ (p k).1 = 0 := by
  induction t using Finset.induction_on_min with
  | empty => exact ⟨0, by simp⟩
  | insert k t m ih =>
    obtain ⟨p, H⟩ := ih
    have w := fun l o => key l _ _ (H l o).2.2.1 k (m l o).le
    obtain ⟨z, w617143, w020316, w209388⟩ := w454723 g s ((b k).mono le_add_self) (c k) t fun l o =>
      ⟨(H l o).1, w965829 (H l o).2.2.1, w l o, fun i r => ((H l o).2.2.2 i r).2⟩
    have T := w168533 (c k) w020316
    have h0 : ∀ l ∈ t, ad D.L ℚ (p l).1 *ᵥ ad D.L ℚ (e k) *ᵥ z = 0 := fun l o => by rw [w223599 (w l o) (w209388 l o)]; module
    have h1 := w475068 g s ((b k).mono (by omega)) w617143
    have h2 := w546939 g s h1 (w617143.mono (by omega)) (l := -2) (by decide)
    have w032096 : #t ≤ a := (card_le_univ t).trans_eq (Fintype.card_fin a)
    have u : ∀ x, ∀ l ∈ t, Function.update p k x l = p l := fun x l o => Function.update_of_ne (m l o).ne' _ _
    rw [card_insert_of_notMem fun o => (m k o).false, add_one_mul]
    generalize ad D.L ℚ (e k) *ᵥ z = y at *
    use Function.update p k (y, v424999 (ad D.L ℚ y) (-2) z)
    refine (forall_mem_insert _ _ _).2 ⟨?_, fun l o => ?_⟩
    · rw [Function.update_self]
      refine ⟨h1.mono (by omega), h2.mono (by omega), T, (forall_mem_insert _ _ _).2 ⟨?_, fun l o => ?_⟩⟩
      · rw [Function.update_self]; exact ⟨fun _ => T.2.2.2.trans (neg_smul _ _).symm, w567354 _⟩
      · rw [u _ l o]; exact ⟨fun _ => w323856 (v888293 (h0 l o)) (w209388 l o), h0 l o⟩
    obtain ⟨l1, w079641, w166225, w285968⟩ := H l o
    rw [u _ l o]
    refine ⟨l1.mono (by omega), w079641.mono (by omega), w166225, (forall_mem_insert _ _ _).2 ⟨?_, fun i r => ?_⟩⟩
    · rw [Function.update_self]; exact ⟨fun x => absurd (m l o) x.not_gt, by rw [w605519, h0 l o, neg_zero]⟩
    · rw [u _ i r]; exact w285968 i r
theorem w648953 {h : Fin a → w295602 D.n ℚ} (b : ∀ k, w734571 R j (h k)) (p : ∀ k v, w210908 (ad D.L ℚ (h k)) v) (c : ∀ k l, ad D.L ℚ (h k) *ᵥ h l = 0)
    (t : Finset (Fin a)) : ⊤ ≤ Submodule.span ℚ {v | w734571 R (j + 1 + #t) v ∧ ∀ k ∈ t, ∃ l : ℤ, ad D.L ℚ (h k) *ᵥ v = (l : ℚ) • v} := by
  induction t using Finset.cons_induction with
  | empty =>
    refine (Pi.basisFun ℚ _).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨fun x => ?_, by simp⟩))
    rw [Pi.basisFun_apply, Pi.single_apply]
    exact (w276613.v947633 _ (w276613.v122109 (j := 0))).v791119 g
  | cons k t m ih =>
    exact ih.trans (Submodule.span_le.2 fun v ⟨v1, v2⟩ => w452784 (ad D.L ℚ (h k)) fun l d => Submodule.subset_span
      ⟨card_cons m ▸ w546939 g s ((b k).mono (by omega)) v1 d, (forall_mem_cons _ _).2 ⟨⟨l, w252737 (p k v) d⟩,
        fun i r => (v2 i r).imp fun _ => w323856 (v888293 (c i k))⟩⟩)
theorem v784864 (la : a ≤ R) {e : Fin a → w295602 D.n ℚ} (b : ∀ k, w734571 R 1 (e k)) (c : ∀ k, ad D.L ℚ (e k) ^ 3 = 0)
    (key : ∀ k h f, w561525 (e k) h f → ∀ j ≤ k, ad D.L ℚ h *ᵥ e j = (2 : ℚ) • e j) :
    ∃ (h f : Fin a → w295602 D.n ℚ) (P : w427199 D.n ℤ) (l : Fin a → Fin D.n → ℤ), (∀ k i, w123946 (A 1 R) (h k i)) ∧ (∀ k i, w123946 (A 1 R) (f k i)) ∧
      P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ A 1 R) ∧ ∀ k, w561525 (e k) (h k) (f k) ∧ (∀ j, ad D.L ℚ (h k) *ᵥ h j = 0) ∧
        ∀ i, ad D.L ℚ (h k) *ᵥ w684624 (Pᵀ i) = (l k i : ℚ) • w684624 (Pᵀ i) ∧ ∀ j, 0 < l k i → 0 ≤ l j i := by
  obtain ⟨p, H⟩ := w477868 g s b c key univ
  simp only [mem_univ, forall_true_left, card_fin] at H
  choose H1 H2 w478572 w836303 w678560 using H
  have e1 := w648953 g s H1 (fun k => w965829 (w478572 k)) (fun k l => w678560 l k) univ
  simp only [mem_univ, forall_true_left, card_fin] at e1
  have y : E (a * (a + 5) + 1 + 1 + a + 1) R ≤ A 1 R := v663444 g (by unfold w524132 at g; nlinarith)
  obtain ⟨P, d, o⟩ := v072991 (T := {w | (∀ i, |w i| ≤ A 1 R) ∧ ∀ k, ∃ l : ℤ, ad D.L ℚ (p k).1 *ᵥ w684624 w = (l : ℚ) • w684624 w})
    (e1.trans (Submodule.span_le.2 fun v ⟨v1, v2⟩ => by
      obtain ⟨d, w, d0, d1, d2⟩ := w293828 g v1
      exact (Submodule.smul_mem_iff _ d0).1 (Submodule.subset_span ⟨w, ⟨fun i => (d2 i).trans (Int.ofNat_le.2 y), fun k =>
        (v2 k).imp fun l z => by rw [d1, mulVec_smul, z, smul_comm]⟩, d1⟩)))
  choose w802905 l w538570 using o
  refine ⟨_, _, P, fun k i => l i k, fun k i => w789970 (w942054 ((H1 k).mono (by omega) i) y), fun k i =>
    w789970 (w942054 ((H2 k).mono (by omega) i) y), d, fun i j => w802905 j i, fun k => ⟨w478572 k, fun j => w678560 j k, fun i => ⟨w538570 i k, fun j (z : 0 < l i k) => ?_⟩⟩⟩
  by_contra! z'
  have := v202846 (w478572 (min j k)).2.1 (w965829 (w478572 k)) (w965829 (w478572 j)) (key k _ _ (w478572 k) _ (min_le_right _ _)) (w836303 _ j (min_le_left _ _))
    (w538570 i k) (w538570 i j) z z'
  rw [w538570, smul_eq_zero, Int.cast_eq_zero] at this
  rcases this with t | t
  · rcases min_choice j k with r | r <;> rw [r] at t <;> omega
  · exact d (det_eq_zero_of_column_eq_zero i fun x => Int.cast_eq_zero.1 (congrFun t x))

end w399838.v999912.w461448
