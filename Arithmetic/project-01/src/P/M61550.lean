import P.M16838
import P.M82480
import P.M87631
import P.M37925
import P.M57774
import P.M90715
import P.M65050
import P.M35996

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial Complex
open scoped Nat

def w542445 (g n : ℕ) : ℕ :=
  4 * (w077684.w060991 g ((g + g) * n) + w077684.w892680 (g + g) n + n + 1)

open w439130.V.w618655 in
theorem w826526 {G : ℕ → ℕ} (h : w767388 G) (g n : ℕ) : w542445 g n ≤ G^[50] (g + n) := by
  set b := g + n
  have hg : ∀ i, g ≤ G^[i] b := fun i => (Nat.le_add_right g n).trans (h.w016201 i b)
  have hn : ∀ i, n ≤ G^[i] b := fun i => (Nat.le_add_left n g).trans (h.w016201 i b)
  have hc : ∀ i c, c ≤ 1000 → c ≤ G^[i + 2] b := fun i c hc =>
    hc.trans ((h.w397981 b).trans (h.w324033 (by omega) le_rfl))
  have h1 : g + g ≤ G^[3] b := h.v707039 (hg 2) (hg 2)
  have h2 : (g + g) * n ≤ G^[4] b := h.v904578 (h.up h1 le_rfl) (hn 3)
  have h3 : g + (g + g) * n ≤ G^[5] b := h.v707039 (hg 4) h2
  have h4 : g + (g + g) * n + 4 ≤ G^[6] b := h.v707039 h3 (hc 3 4 (by norm_num))
  have h5 : 4 * (g + (g + g) * n + 4) ≤ G^[7] b := h.v904578 (hc 4 4 (by norm_num)) h4
  have w911673 : 2 ^ (4 * (g + (g + g) * n + 4)) ≤ G^[8] b := h.w089393 h5
  have h7 : (g + 1)! ≤ G^[4] b := h.v435866 (h.v707039 (hg 2) (hc 0 1 (by norm_num)))
  have w376869 : w077684.w060991 g ((g + g) * n) ≤ G^[9] b := by
    unfold w077684.w060991
    exact h.v904578 w911673 (h.up h7 (by omega))
  have w004267 : n + 1 ≤ G^[3] b := h.v707039 (hn 2) (hc 0 1 (by norm_num))
  have w754179 : (n + 1) * (g + g) ≤ G^[4] b := h.v904578 w004267 h1
  have w206190 : w077684.w892680 (g + g) n ≤ G^[5] b := by
    unfold w077684.w892680
    exact h.v049081 (h.up w004267 (by omega)) w754179
  have h12 := h.v707039 w376869 (h.up w206190 (by omega))
  have h13 := h.v707039 h12 (hn 10)
  have w428469 := h.v707039 h13 (hc 9 1 (by norm_num))
  have w147580 := h.v904578 (hc 10 4 (by norm_num)) w428469
  unfold w542445
  exact h.up w147580 (by norm_num)

namespace w077684

variable {g : ℕ}

def w948751 (n M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 →
  P.totalDegree ≤ n → ∃ c : w935068 g M × w935068 g M, v259780 τ c P ≠ 0

theorem w302445 {σ ι : Type} (f : σ → MvPolynomial ι ℂ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial σ ℂ) : (aeval f P).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (d i) (hf i)

theorem w363425 {σ ι : Type} (f : σ → MvPolynomial ι ℂ) (x : ι → ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

theorem w922060 {σ ι κ : Type} (f : σ → MvPolynomial ι ℂ) (h : ι → MvPolynomial κ ℂ) (P : MvPolynomial σ ℂ) :
    aeval h (aeval f P) = aeval (fun i => aeval h (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, AlgHom.commutes, aeval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

def w434912 (A : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  aeval (fun j => ∑ i, X i * C (A i j)) P

theorem w674510 (A B : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) :
    w434912 B (w434912 A P) = w434912 (B * A) P := by
  rw [w434912, w434912, w434912, w922060]
  refine congrArg (fun f => aeval f P) (funext fun j => ?_)
  simp only [map_sum, map_mul, aeval_X, aeval_C, algebraMap_eq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

theorem w826917 (P : MvPolynomial (Fin g) ℂ) : w434912 1 P = P := by
  rw [w434912]
  convert aeval_X_left_apply P
  simp [Matrix.one_apply]

theorem w190821 (A : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) :
    (w434912 A P).totalDegree ≤ P.totalDegree := by
  refine w302445 _ (fun j => ?_) P
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp

theorem w178775 (hL : w502200) {n M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M)
    {Ω W : Matrix (Fin g) (Fin g) ℂ} (w976298 : w137641 Ω) (st : w595962.v155653 Ω W) (hW : w948751 n M W) :
    w948751 n M Ω := by
  obtain ⟨T, f, rfl, hf⟩ := st.w862070
  obtain ⟨w161774, -, κ, hκ⟩ := hf Ω w976298
  obtain ⟨s, -, -, hs⟩ := hL g M hM h4 T
  obtain ⟨A, hA⟩ := hs Ω (f Ω) κ w976298 w161774 hκ
  have w336326 : κ ≠ 0 := hκ.1
  have w671926 : A.det ≠ 0 := by
    intro h
    have h' := hA.det
    rw [h, zero_pow (by norm_num)] at h'
    exact w336326 (pow_eq_zero_iff (by norm_num) |>.mp h'.symm)
  intro P hP w795580
  have hP' : w434912 A P ≠ 0 := by
    intro h0
    apply hP
    have := congrArg (w434912 A⁻¹) h0
    rwa [w674510, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr w671926), w826917,
      w434912, map_zero] at this
  obtain ⟨c', hc'⟩ := hW _ hP' ((w190821 A P).trans w795580)
  obtain ⟨c₁, e₁⟩ := s.surjective c'.1
  obtain ⟨c₂, e₂⟩ := s.surjective c'.2
  have hph : ∀ b, s.phase b ≠ 0 := fun b h0 => by
    have := s.w033751 b
    rw [h0, zero_pow (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))] at this
    exact zero_ne_one this
  refine ⟨(c₁, c₂), ?_⟩
  rw [hA.harmonic]
  show κ ^ 2 * s.phase c₁ * s.phase c₂ * v259780 (f Ω) (s.map c₁, s.map c₂) (w434912 A P) ≠ 0
  have hc : (s.map c₁, s.map c₂) = c' := by rw [e₁, e₂]
  rw [hc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ w336326) (hph _)) (hph _)) hc'

theorem w769493 (hI : w784049) (hG : w713571) (hT : w204584) {n M : ℕ} (hM : 0 < M)
    (w378092 : w542445 g n ≤ M) {W : Matrix (Fin g) (Fin g) ℂ} (hWs : w137641 W) (hW : w595962.v354052 W) :
    w948751 n M W := by
  intro P hP w795580
  by_contra w264725
  push_neg at w264725
  have w646646 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have w406952 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have w684102 : w077684.w060991 g ((g + g) * n) + w077684.w892680 (g + g) n + n + 1 ≤ M := by
    unfold w542445 at w378092
    omega
  set Q : MvPolynomial (Fin g ⊕ Fin g) ℂ :=
    aeval (fun j : Fin g => C ((M : ℂ)⁻¹) * (X (Sum.inl j) + C I * X (Sum.inr j))) P with hQ
  have w685778 : ∀ y : Fin g ⊕ Fin g → ℝ, eval (fun i => (y i : ℂ)) Q =
      w052169 P (fun j => y (Sum.inl j) / M) (fun j => y (Sum.inr j) / M) := fun y => by
    rw [hQ, w363425, w052169]
    refine congrArg (fun x => eval x P) (funext fun j => ?_)
    simp only [map_mul, map_add, eval_C, eval_X, ofReal_div, ofReal_natCast]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have w382668 : Q.totalDegree ≤ n := by
    refine (w302445 _ (fun j => ?_) P).trans w795580
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · exact (totalDegree_mul _ _).trans (by simp)
  obtain ⟨j, hj⟩ := Finite.exists_max fun j : Fin g ⊕ Fin g → Fin (n + 1) =>
    ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖
  set m := ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖ with hm
  set gb : ℝ := (w077684.w892680 (g + g) n : ℝ) with w372204
  have hbound := hG (Fin g ⊕ Fin g) n Q m w382668 hj
  simp only [Fintype.card_sum, Fintype.card_fin] at hbound
  have hF : ∀ x x' : Fin g → ℝ, ‖w052169 P x x'‖ ≤ m * gb * (1 + M * (∑ i, |x i| + ∑ i, |x' i|)) ^ ((g + g) * n) :=
    fun x x' => by
      have h := hbound (Sum.elim (fun i => M * x i) fun i => M * x' i)
      rw [w685778] at h
      simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, abs_mul, Nat.abs_cast] at h
      have e1 : (fun i => (M : ℝ) * x i / M) = x := funext fun i => by field_simp
      have e2 : (fun i => (M : ℝ) * x' i / M) = x' := funext fun i => by field_simp
      rw [e1, e2, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add] at h
      exact h
  have w493926 : ∀ i, (j i : ℕ) < M := fun i => by have := (j i).isLt; omega
  set a : Fin g → Fin M := fun i => ⟨j (Sum.inl i), w493926 _⟩
  set a' : Fin g → Fin M := fun i => ⟨j (Sum.inr i), w493926 _⟩
  set v : Fin g → ℝ := fun i => ((a i : ℕ) : ℝ) / M
  set v' : Fin g → ℝ := fun i => ((a' i : ℕ) : ℝ) / M
  have w740289 : ∀ b : Fin g → Fin M, (∀ i, (b i : ℕ) ≤ n) → ∀ i, |((b i : ℕ) : ℝ) / M| ≤ 1 := fun b hb i => by
    rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast hM)]
    have := hb i
    exact_mod_cast (by omega : (b i : ℕ) ≤ M)
  have w573381 := w740289 a fun i => Nat.lt_succ_iff.mp (j (Sum.inl i)).isLt
  have hv' := w740289 a' fun i => Nat.lt_succ_iff.mp (j (Sum.inr i)).isLt
  obtain ⟨hsum, htail⟩ := hT g ((g + g) * n) M W (w052169 P) (m * gb) v v' hW (by omega) w573381 hv' hF
  have h0 : w600798 M W (w052169 P) v v' = 0 := hI g M W P hM hWs w264725 a a'
  rw [w600798, hsum.tsum_eq_add_tsum_ite 0] at h0
  have hlead : w059773 M W (w052169 P) v v' 0 =
      eval (fun i => ((j i : ℕ) : ℂ)) Q * (w745677 W 0 v * w745677 W 0 v') := by
    have := w685778 fun i => ((j i : ℕ) : ℝ)
    simp only [ofReal_natCast] at this
    simp [w059773, v, v', a, a', this, mul_assoc]
  rw [hlead, add_eq_zero_iff_eq_neg] at h0
  have hθ : 0 < ‖w745677 W 0 v * w745677 W 0 v'‖ := by
    rw [norm_pos_iff, w745677, w745677]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hle : m * ‖w745677 W 0 v * w745677 W 0 v'‖ ≤ m * gb * Real.exp (-M) * ‖w745677 W 0 v * w745677 W 0 v'‖ := by
    have := congrArg norm h0
    rw [norm_mul, norm_neg] at this
    rw [hm, this]
    exact htail
  have hgb : gb * Real.exp (-M) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have h1 : (gb : ℝ) + 1 ≤ M := by
      have : w077684.w892680 (g + g) n + 1 ≤ M := by omega
      rw [w372204]
      exact_mod_cast this
    linarith [Real.add_one_le_exp (M : ℝ)]
  have hm0 : m = 0 := by
    have hmn : 0 ≤ m := norm_nonneg _
    by_contra w713276
    have w155656 : 0 < m := lt_of_le_of_ne hmn (Ne.symm w713276)
    have h2 : m ≤ m * gb * Real.exp (-M) := le_of_mul_le_mul_right hle hθ
    have h3 := mul_lt_mul_of_pos_left hgb w155656
    linarith
  apply hP
  refine MvPolynomial.funext fun z => ?_
  have h := hbound (Sum.elim (fun i => M * (z i).re) fun i => M * (z i).im)
  rw [hm0, zero_mul, zero_mul, norm_le_zero_iff, w685778] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [map_zero, ← h, w052169]
  refine congrArg (fun x => eval x P) (funext fun i => ?_)
  have e1 : (M : ℝ) * (z i).re / M = (z i).re := by field_simp
  have e2 : (M : ℝ) * (z i).im / M = (z i).im := by field_simp
  rw [e1, e2, mul_comm I, Complex.re_add_im]

theorem w532981 (hL : w502200) (hI : w784049) (hG : w713571) (hT : w204584) :
    w077684 w542445 := by
  intro g n _
  refine ⟨by unfold w542445; positivity, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
  have hle : w542445 g n ≤ M := Nat.le_of_dvd hM hdvd
  have h4 : 4 ∣ M := (dvd_mul_right 4 _).trans hdvd
  obtain ⟨W, hWr, hchain⟩ := w595962.w453894 hτ
  clear hy
  revert hτ
  induction hchain using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hWs => w769493 hI hG hT hM hle hWs hWr
  | head st _ ih => exact fun w976298 => w178775 hL hM h4 w976298 st (ih (st.w499241 w976298))

end w077684

open w077684 in
theorem w059049 (hL : w502200) : w077684 w542445 :=
  w532981 hL w716135 w010771 w630781

end w439130.w611278.w960669
