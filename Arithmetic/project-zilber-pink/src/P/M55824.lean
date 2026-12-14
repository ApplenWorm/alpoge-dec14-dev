import P.M64675
import P.M98433
import P.M24435
import P.M44305
import P.M02356

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.w675311.N
open Matrix Complex w581521 w581521.L w175273.S AddSubgroup Kronecker
open w810138 (w613553 w238469 v460876 w040329 v886128 w467740)
open w228282 (v602622 w601501 w683382 w694113 w772616 w599178 v918804 v708981 w419489 v879467)
open w299695 (w524132 E Le)
open w399838 (w384056)
open w399838.B (w276613 w023567)

class w688233 (Ω : ℕ) (a : Type) [Fintype a] : Prop where
  le : Fintype.card a ≤ Ω
def w117227 {a b : Type} (ν Ω : ℕ) (A : Matrix a b ℚ) : Prop := ∀ x y, w384056 (E ν Ω) (A x y)
def w433119 (ν Ω : ℕ) (P : ℕ → Prop) : Prop := ∀ M, 0 < M → (E ν Ω).factorial ∣ M → P M
variable {Ω ν ν' : ℕ} [w774495 : Fact (w524132 Ω)]
section
variable {a b c d : Type} {P Q : ℕ → Prop}
theorem w433119.mono (h : w433119 ν Ω P) (l : ν ≤ ν' := by omega) : w433119 ν' Ω P := fun M o e =>
  h M o ((Nat.factorial_dvd_factorial (w299695.w848451 l Ω)).trans e)
theorem w433119.ex (h : w433119 ν Ω P) : ∃ M, 0 < M ∧ M ≤ E (ν + 1) Ω ∧ P M :=
  ⟨_, Nat.factorial_pos _, w299695.v791119 w774495.1 (Le.v576702 (.v570375 le_rfl)), h _ (Nat.factorial_pos _) dvd_rfl⟩
theorem w467406 (h : w433119 ν Ω P) (h' : w433119 ν Ω Q) : w433119 ν Ω fun M => P M ∧ Q M := fun M o e => ⟨h M o e, h' M o e⟩
theorem w582036 (h : w433119 ν Ω P) (i : ∀ M, 0 < M → P M → Q M) : w433119 ν Ω Q := fun M o e => i M o (h M o e)
theorem w389507 {P : a → ℕ → Prop} (h : ∀ i, w433119 ν Ω (P i)) : w433119 ν Ω fun M => ∀ i, P i M := fun M o e i => h i M o e
theorem v847862 : 2 ≤ E ν Ω := le_trans (by norm_num) (w774495.1.E ν)
namespace w117227
variable {A A' : Matrix a b ℚ} {q : ℚ}
theorem v080706 (h : w117227 ν Ω A) : w023567 0 (E ν Ω) A := fun x y => .v570375 (h x y) le_rfl
theorem mono (h : w117227 ν Ω A) (l : ν ≤ ν' := by omega) : w117227 ν' Ω A := fun x y => w399838.B.w942054 (h x y) (w299695.w848451 l Ω)
theorem v159054 (h : w117227 ν Ω A) : w117227 ν Ω Aᵀ := fun x y => h y x
theorem v480196 (h : w117227 ν Ω A) : w117227 ν Ω (-A) := fun x y => (h.v080706 x y).v480196.v651521 (w774495.1.E ν)
theorem v665726 : w117227 ν Ω (0 : Matrix a b ℚ) := fun _ _ => ⟨by simp, one_le_two.trans v847862⟩
theorem v122109 [DecidableEq a] : w117227 ν Ω (1 : Matrix a a ℚ) := fun x y => (w023567.v122109 (j := 0) x y).v651521 (w774495.1.E ν)
theorem add (h : w117227 ν Ω A) (h' : w117227 ν Ω A') : w117227 (ν + 1) Ω (A + A') := fun x y => (h.v080706.add h'.v080706 x y).v791119 w774495.1
theorem v121055 (h : w117227 ν Ω A) (h' : w117227 ν Ω A') : w117227 (ν + 1) Ω (A - A') := fun x y => (h.v080706.v121055 h'.v080706 x y).v791119 w774495.1
theorem smul (h : w384056 (E ν Ω) q) (h' : w117227 ν Ω A) : w117227 (ν + 1) Ω (q • A) := fun x y => (w023567.smul (.v570375 h le_rfl) h'.v080706 x y).v791119 w774495.1
theorem w595371 {C : Matrix c d ℚ} (h : w117227 ν Ω A) (h' : w117227 ν Ω C) : w117227 (ν + 1) Ω (A ⊗ₖ C) := fun x y =>
  ((h.v080706 x.1 y.1).mul (h'.v080706 x.2 y.2)).v791119 w774495.1
theorem w683382 {B : Matrix a d ℚ} {C : Matrix c b ℚ} {Y : Matrix c d ℚ} (h : w117227 ν Ω A) (h' : w117227 ν Ω B) (k : w117227 ν Ω C) (k' : w117227 ν Ω Y) :
    w117227 ν Ω (fromBlocks A B C Y) := by
  rintro (i | i) (j | j)
  exacts [h i j, h' i j, k i j, k' i j]
theorem w581994 {C : Matrix c b ℚ} (h : w117227 ν Ω A) (k : w117227 ν Ω C) : w117227 ν Ω (fromRows A C) := by
  rintro (i | i)
  exacts [h i, k i]
theorem w771071 {g : ℕ} : w117227 ν Ω (-J (Fin g) ℚ) := v480196 (w683382 v665726 v122109.v480196 v122109 v665726)
variable [Fintype b] [w688233 Ω b]
theorem v345744 [DecidableEq b] (h : ∀ k i, w384056 (E ν Ω) ((A *ᵥ Pi.single k 1) i)) : w117227 ν Ω A := fun i k => by
  have := h k i
  rwa [mulVec_single_one] at this
theorem mul {C : Matrix b c ℚ} (h : w117227 ν Ω A) (h' : w117227 ν Ω C) : w117227 (ν + 1) Ω (A * C) := fun x y =>
  (w023567.mul (w774495.1.E ν) (w299695.w718892 ν w688233.le) h.v080706 h'.v080706 x y).v791119 w774495.1
theorem v078602 {f : b → Matrix a c ℚ} (h : ∀ i, w117227 ν Ω (f i)) : w117227 (ν + 1) Ω (∑ i, f i) := fun x y =>
  (w023567.v078602 (w774495.1.E ν) (w299695.w718892 ν w688233.le) (fun i => (h i).v080706) x y).v791119 w774495.1
theorem w033404 {C : Matrix b b ℚ} (h : w117227 ν Ω C) : w384056 (E (ν + 1) Ω) C.trace :=
  (w276613.v078602 (w774495.1.E ν) (.v570375 (w299695.w718892 ν w688233.le)) fun i => h.v080706 i i).v791119 w774495.1
theorem v308409 [DecidableEq b] {C : Matrix b b ℚ} (h : w117227 ν Ω C) : w117227 (ν + 1) Ω C⁻¹ := fun x y =>
  (w399838.B.w398112.w004314 (w774495.1.E ν) (w299695.w718892 ν w688233.le) h.v080706 x y).v791119 w774495.1
theorem v562041 [Fintype a] [w688233 Ω a] (h : w117227 ν Ω A) : ∃ C : Matrix b a ℚ, A * C * A = A ∧ w117227 (ν + 1) Ω C :=
  w399838.B.w398112.v957874 a b _ A (w774495.1.E ν) (w299695.w718892 ν w688233.le) (w299695.w718892 ν w688233.le) h
end w117227
variable [Fintype a] [Fintype b] [Fintype c] [Fintype d]
theorem w099618 {f : Matrix a b ℚ → Matrix c d ℚ} (l : IsLinearMap ℚ f) {N : ℕ} (hN : 0 < N) (n : N ≤ E ν Ω)
    (s : ∀ X, (∀ ν, w117227 ν Ω X) → w117227 ν Ω (f X)) : w433119 (ν + 1) Ω fun M => ∀ X, w231743 M X → w231743 N (f X) := by
  classical
  refine w582036 (w389507 (P := fun (p : (a × b) × c × d) M => (M : ℚ) * f (single p.1.1 p.1.2 1) p.2.1 p.2.2 ∈ zmultiples (N : ℚ)) fun p M _ o => ?_)
    fun M _ h X x i j => ?_
  · have u := (s (single p.1.1 p.1.2 1) (fun ν x y => (w276613.v947633 (j := 0) _ w276613.v122109).v651521 (w774495.1.E ν)) p.2.1 p.2.2).2
    generalize f (single p.1.1 p.1.2 1) p.2.1 p.2.2 = t at u
    obtain ⟨k, rfl⟩ := (Nat.dvd_factorial (Nat.mul_pos t.den_pos hN) (w299695.v791119 w774495.1 (.mul (.v570375 u) (.v570375 n)))).trans o
    exact ⟨k * t.num, by simp only [zsmul_eq_mul]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  · rw [show f X = ∑ p, ∑ p', X p p' • f (single p p' 1) by
      conv_lhs => rw [matrix_eq_sum_single X, ← l.mk'_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun p' _ => ?_)
      rw [l.mk'_apply, ← l.map_smul, smul_single, smul_eq_mul, mul_one]]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine sum_mem fun p _ => sum_mem fun p' _ => ?_
    obtain ⟨k, e⟩ := x p p'
    rw [← e, smul_mul_assoc]
    exact zsmul_mem (h ((p, p'), i, j)) k
variable [DecidableEq a] [DecidableEq b] [w688233 Ω a]
theorem w246534 {K e : Matrix a a ℚ} (w821985 : w117227 ν Ω K) (w302158 : w117227 ν Ω e) : w433119 (ν + 9) Ω fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ), g * g' = 1 → w231743 M (g - 1) → w231743 1 g' →
    gᵀ * K * g = K → (w246276 ℝ K * θ').PosDef → w246276 ℝ e * θ = θ * w246276 ℝ e → w246276 ℝ e * θ' = θ' * w246276 ℝ e → w246276 ℝ g * θ = θ' * w246276 ℝ g →
      g * e = e * g := by
  obtain ⟨k, hk, kl⟩ : ∃ k : ℕ, 4 * (K⁻¹ * eᵀ * K * e).trace < k ∧ k + 1 ≤ E (ν + 6) Ω := ⟨4 * E (ν + 5) Ω + 1, by
    have := (le_abs_self _).trans (w399838.B.w062816 (w117227.w033404 (ν := ν + 4) (((w821985.v308409.mul w302158.v159054.mono).mul w821985.mono).mul w302158.mono)))
    push_cast; linarith, w299695.v791119 w774495.1 (.add (.add (.mul .v952775 (.v570375 le_rfl)) .v952775) .v952775)⟩
  obtain ⟨N, hN, w685173, l⟩ := w433119.ex (w099618 (f := fun X => K⁻¹ * Xᵀ * K) ⟨by simp [mul_add, add_mul], by simp⟩ k.succ_pos kl
    fun X x => (w821985.v308409.mono.mul (x _).v159054).mul w821985.mono)
  refine w582036 (w099618 (f := fun X => X * e - e * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ hN w685173
    fun X x => ((x _).mul w302158.mono).v121055 (w302158.mono.mul (x _)))
    fun M _ h g g' θ θ' i m m' s p c c' t => ?_
  have i' := mul_eq_one_comm.1 i
  have d : w231743 N (g * e * g' - e) := by
    convert (h _ m).w093127 m' using 1
    linear_combination (norm := noncomm_ring) e * i
  have iR : w246276 ℝ g * w246276 ℝ g' = 1 := by rw [← w675402, i, w568596]
  have x : w246276 ℝ (g * e * g') * θ' = θ' * w246276 ℝ (g * e * g') := by
    have := mul_eq_one_comm.1 iR
    rw [w675402, w675402, ← mul_assoc, ← mul_assoc, ← t, mul_assoc _ θ, ← c, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [← mul_one θ', ← iR, ← mul_assoc θ', ← t, ← mul_assoc (w246276 ℝ g'), ← mul_assoc (w246276 ℝ g'), this, one_mul]
  have w219224 : g' * K⁻¹ * g'ᵀ = K⁻¹ := (inv_eq_left_inv (by
    conv_lhs => enter [2]; rw [← s]
    rw [mul_assoc, ← mul_assoc g'ᵀ, ← mul_assoc g'ᵀ, ← transpose_mul, i, transpose_one, one_mul, mul_assoc, ← mul_assoc K⁻¹, w786746 p,
      one_mul, i'])).symm
  have n : (K⁻¹ * (g * e * g')ᵀ * K * (g * e * g')).trace = (K⁻¹ * eᵀ * K * e).trace := by
    rw [← mul_assoc, trace_mul_comm]
    congr 1
    conv_rhs => rw [← w219224]; enter [1, 2]; rw [← s]
    simp only [transpose_mul, mul_assoc]
  generalize hx : g * e * g' = y at d x n
  have n1 := w225675 (x := y + e) p (by rw [show w246276 ℝ (y + e) = w246276 ℝ y + w246276 ℝ e from Matrix.ext fun _ _ => Rat.cast_add _ _, add_mul, mul_add, x, c'])
  rcases w225675 (x := y - e) p (by rw [show w246276 ℝ (y - e) = w246276 ℝ y - w246276 ℝ e from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mul, mul_sub, x, c'])
    with z | z
  · rw [← mul_one (g * e), ← i', ← mul_assoc, hx, sub_eq_zero.1 z]
  obtain ⟨j, hj⟩ : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ∈ zmultiples (k.succ : ℚ) := sum_mem fun i _ => (l _ d).w093127 d.v122109 i i
  have w570428 : 0 ≤ (K⁻¹ * (y + e)ᵀ * K * (y + e)).trace := n1.elim (fun z => by simp [z]) le_of_lt
  have w074350 : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ≤ 4 * (K⁻¹ * eᵀ * K * e).trace := by
    simp only [transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub] at w570428 ⊢
    linarith
  rw [← hj] at z w074350
  simp only [zsmul_eq_mul, Nat.cast_succ] at z w074350
  have w450000 : (0 : ℚ) < k + 1 := by positivity
  have : (1 : ℚ) ≤ j := by exact_mod_cast (show (0 : ℤ) < j by exact_mod_cast (mul_pos_iff_of_pos_right w450000).1 z)
  nlinarith
theorem w308027 [w688233 Ω b] {K : Matrix a a ℚ} (hK : Kᵀ = K) {A : Matrix a b ℚ} (w821985 : w117227 ν Ω K) (w975141 : w117227 ν Ω A) :
    w433119 (ν + 17) Ω fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ) (t t' : Matrix b b ℝ),
    g * g' = 1 → w231743 M (g - 1) → w231743 1 g' → gᵀ * K * g = K → (w246276 ℝ K * θ).PosDef → (w246276 ℝ K * θ').PosDef → θ * w246276 ℝ A = w246276 ℝ A * t →
      θ' * w246276 ℝ A = w246276 ℝ A * t' → w246276 ℝ g * θ = θ' * w246276 ℝ g → ∃ h : Matrix b b ℚ, g * A = A * h := by
  obtain ⟨C, w782478, w977481, hC⟩ : ∃ C : Matrix b b ℚ, Cᵀ = C ∧ w117227 (ν + 5) Ω C ∧ Aᵀ * K * A * C * (Aᵀ * K * A) = Aᵀ * K * A := by
    obtain ⟨C, h, z⟩ := ((w975141.v159054.mul w821985).mul w975141.mono).v562041
    have s : (Aᵀ * K * A)ᵀ = Aᵀ * K * A := by simp [transpose_mul, hK, Matrix.mul_assoc]
    have h' := congrArg transpose h
    rw [transpose_mul, s, transpose_mul, s, ← mul_assoc] at h'
    refine ⟨(2 : ℚ)⁻¹ • (C + Cᵀ), by simp [add_comm], .smul (w399838.B.w398112.w212495 ⟨v847862, one_le_two.trans v847862⟩) (z.add z.v159054), ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h', ← two_smul ℚ, smul_smul]; simp
  have key : ∀ (θ : Matrix a a ℝ) (t : Matrix b b ℝ), (w246276 ℝ K * θ).PosDef → θ * w246276 ℝ A = w246276 ℝ A * t → A * C * Aᵀ * K * A = A ∧
      w246276 ℝ (A * C * Aᵀ * K) * θ = θ * w246276 ℝ (A * C * Aᵀ * K) := fun θ t p h => by
    have k : w246276 ℝ K⁻¹ * w246276 ℝ K = 1 := by rw [← w675402, w786746 p, w568596]
    have hC := congrArg (w246276 ℝ) hC
    have hK := congrArg (w246276 ℝ) hK
    have w782478 := congrArg (w246276 ℝ) w782478
    suffices w246276 ℝ (A * C * Aᵀ * K * A) = w246276 ℝ A ∧ _ from ⟨w181408 this.1, this.2⟩
    simp only [w675402, w778659] at *
    generalize w246276 ℝ K = K, w246276 ℝ A = A, w246276 ℝ C = C, w246276 ℝ K⁻¹ = K' at *
    have e1 : A * C * Aᵀ * K * A = A := sub_eq_zero.1 (w231635 fun v => by
      by_contra z
      have := p.dotProduct_mulVec_pos (by simpa using z)
      have z0 : (A * C * Aᵀ * K * A - A)ᵀ * K * A = 0 := by
        simpa [transpose_mul, hK, w782478, Matrix.mul_assoc, Matrix.sub_mul, sub_eq_zero] using hC
      rw [star_trivial, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, show K * θ * (A * C * Aᵀ * K * A - A) =
        K * A * (t * (C * Aᵀ * K * A - 1)) by simp [Matrix.mul_sub, Matrix.mul_assoc, h, ← Matrix.mul_assoc θ A], ← Matrix.mul_assoc,
        ← Matrix.mul_assoc _ K, z0] at this
      simp at this)
    refine ⟨e1, ?_⟩
    have e2 : θ * (A * C * Aᵀ * K) = A * C * Aᵀ * K * θ * (A * C * Aᵀ * K) := by
      simp only [← Matrix.mul_assoc] at e1 ⊢
      rw [Matrix.mul_assoc _ θ A, h, ← Matrix.mul_assoc _ A t, e1]
    have w694113 := congrArg transpose (congrArg (K * ·) e2)
    have s := w606358 p
    simp only [transpose_mul, hK, w782478, transpose_transpose, Matrix.mul_assoc] at w694113 s e2 ⊢
    rw [← Matrix.mul_assoc θᵀ, s, Matrix.mul_assoc, ← e2] at w694113
    simpa only [← Matrix.mul_assoc, k, Matrix.one_mul] using congrArg (K' * ·) w694113
  refine w582036 (w246534 w821985.mono (((w975141.mono.mul w977481).mul w975141.v159054.mono).mul w821985.mono))
    fun M _ h g g' θ θ' t t' i m m' s p p' c c' w => ⟨C * Aᵀ * K * g * A, ?_⟩
  have := congrArg (· * A) (h g g' θ θ' i m m' s p' (key _ _ p c).2 (key _ _ p' c').2 w)
  simp only [Matrix.mul_assoc g, (key _ _ p c).1] at this
  simpa only [Matrix.mul_assoc] using this
end
variable {n g r : ℕ} {D : w194980 n} {μ₀ μ μ' : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)
structure w943200 (Ω : ℕ) : Prop where
  ρ : ∀ i ν, w117227 ν Ω (e.ρ (Pi.single i 1))
  α : ∀ ν, w117227 ν Ω e.α
  w : ∀ ν, w117227 ν Ω (of fun i (_ : Unit) => D.w i)
  c : ∀ i, w117227 0 Ω ((D.L.c i).map (Int.cast : ℤ → ℚ))
  k : w117227 2 Ω (w825663 B.D.L ℚ)
theorem w208015 (v : w295602 n ℚ) : e.ρ v = ∑ i, v i • e.ρ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul]
variable {e}
theorem w372735 {x} (h : w117227 ν Ω (e.ρ x)) : w117227 ν Ω (v180813 e x) ∧ w117227 ν Ω (w165243 e x) ∧ w117227 ν Ω (w603763 e x) :=
  ⟨fun i j => h (Sum.map (Fin.castAdd r) (Fin.castAdd r) i) (Sum.map (Fin.castAdd r) (Fin.castAdd r) j),
    fun i j => h (w694113 g r (.inl i)) (w694113 g r (.inr (.inr j))), fun i j => h (w694113 g r (.inr (.inl i))) (w694113 g r (.inr (.inr j)))⟩
variable [w688233 Ω (Fin n)] [w688233 Ω (Fin B.D.n)] [w688233 Ω (Fin r)] [w688233 Ω (w613553 g)] [w688233 Ω (w613553 (g + r))] [w688233 Ω (Fin r × Fin n)]
  [w688233 Ω (w613553 g × w613553 g ⊕ Fin B.D.n)] [w688233 Ω (w613553 (g + r) × w613553 (g + r) ⊕ Fin B.D.n)] (ζ : w943200 e Ω)
include ζ
theorem w943200.rw {X : w427199 n ℚ} (h : w117227 ν Ω X) : w117227 (ν + 3) Ω (e.ρ (X *ᵥ D.w)) := by
  rw [w208015]; exact .v078602 fun i => .smul (h.mul (ζ.w _) i ()) (ζ.ρ i _)
theorem w943200.v510590 (j ν) : w117227 ν Ω (v510590 e j) := .v345744 fun k i => by rw [w233229]; exact (w372735 (ζ.ρ k ν)).2.1 i j
theorem w943200.v799560 : w117227 2 Ω (v191352 e) := .v345744 fun k i => by
  rw [w589379, ← neg_neg (J _ ℚ)]; exact (w372735 (ζ.ρ k 1)).1.mul w117227.w771071.v480196 i.2 i.1
theorem w943200.v527400 : w117227 4 Ω (w047994 D ℚ) := by
  have w : w117227 2 Ω (W D ℚ) := .v078602 fun i => .smul (ζ.w 0 i ()) (ζ.c i)
  rw [w047994, ← one_add_one_eq_two]
  exact w.mono.mul ((w117227.v122109.add .v122109).v121055 w)
theorem w003023 : w433119 6 Ω fun M => ∀ β β' δ γ, v667774 e β δ γ → β * β' = 1 → w231743 M (β - 1) → w231743 2⁻¹ β' → w231743 M (δ - 1) → w231743 1 γ := by
  obtain ⟨l, hl, sl⟩ := (w117227.w581994 (A := of fun (p : w613553 (g + r) × w613553 (g + r)) i => e.ρ (Pi.single i 1) p.1 p.2)
    (fun p i => ζ.ρ i 0 p.1 p.2) (ζ.α 0)).v562041
  generalize hA : fromRows _ e.α = A at hl
  have c : ∀ v, A *ᵥ v = Sum.elim (fun p => e.ρ v p.1 p.2) (e.α *ᵥ v) := fun v => by
    rw [← hA, fromRows_mulVec, w208015 e v]
    congr 1
    exact funext fun p => by simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]
  have w674330 : l * A = 1 := w231635 fun v => by
    have : A *ᵥ (l * A) *ᵥ v = A *ᵥ v := by rw [mulVec_mulVec, ← Matrix.mul_assoc, hl]
    rw [c, c] at this
    rw [one_mulVec]
    exact inj e (Matrix.ext fun i j => congrFun this (.inl (i, j))) (funext fun i => congrFun this (.inr i))
  obtain ⟨N, hN, w685173, h1⟩ := (w099618 (ν := 2) (f := fun X : Matrix _ (Fin n) ℚ => l * X) ⟨Matrix.mul_add l, by simp⟩ one_pos
    (one_le_two.trans v847862) fun X x => sl.mul (x _)).ex
  refine w582036 (w467406 (w099618 (f := fun X : w427199 B.D.n ℚ => X * e.α) ⟨by simp [Matrix.add_mul], by simp⟩ hN (w299695.up w685173)
    fun X x => (x _).mul (ζ.α _)) (w389507 fun k => w099618
      (f := fun X => X * e.ρ (Pi.single k 1) - e.ρ (Pi.single k 1) * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ (Nat.mul_pos hN two_pos)
        (w299695.v791119 w774495.1 (.mul (.v570375 w685173) .v952775)) fun X x => ((x _).mul (ζ.ρ k _)).v121055 ((ζ.ρ k _).mul (x _)))) ?_
  rintro M - ⟨h2, h3⟩ β β' δ γ h i p p' q
  suffices w231743 (1 : ℕ) (γ - 1) by simpa using this.v122109.add w008213
  rw [show γ - 1 = l * (A * (γ - 1)) by rw [← Matrix.mul_assoc, w674330, Matrix.one_mul]]
  refine h1 _ fun o k => ?_
  have c1 : ∀ v, e.ρ ((γ - 1) *ᵥ v) = ((β - 1) * e.ρ v - e.ρ v * (β - 1)) * β' := fun v => by
    rw [show (β - 1) * e.ρ v - e.ρ v * (β - 1) = (e.ρ (γ *ᵥ v) - e.ρ v) * β by rw [sub_mul (e.ρ _), h.2]; noncomm_ring, mul_assoc, i, mul_one,
      sub_mulVec, one_mulVec, map_sub]
  rw [show (A * (γ - 1) : Matrix _ (Fin n) ℚ) o k = (A *ᵥ (γ - 1) *ᵥ Pi.single k 1) o by rw [mulVec_single_one]; rfl, c, c1, mulVec_mulVec,
    show e.α * (γ - 1) = (δ - 1) * e.α by rw [Matrix.mul_sub, Matrix.sub_mul, h.1]; simp, mulVec_single_one]
  rcases o with o | o
  exacts [((h3 k _ p).mul p').mono 1 (by simp) o.1 o.2, h2 _ q o k]
variable (a : w481439) (h₀ : μ₀ ∈ w715738 D)
include a
theorem w252600 : ∃ F, w813652 e F ∧ ∀ j, w117227 5 Ω (F j) := by
  obtain ⟨F, hF⟩ := w439204 e a
  obtain ⟨C, h, s⟩ := w117227.v562041 (A := of fun i (p : Fin r × Fin n) => v510590 e p.1 i p.2) fun i p => ζ.v510590 p.1 3 i p.2
  have m : ∀ X : Matrix (Fin r × Fin n) (w613553 g) ℚ, (of fun i (p : Fin r × Fin n) => v510590 e p.1 i p.2) * X = ∑ j, v510590 e j * of fun k i => X (j, k) i :=
    fun X => by ext; simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have h1 := (m (of fun p i => F p.1 p.2 i)).trans hF.1
  have h2 := h1
  rw [← h, Matrix.mul_assoc, h1, Matrix.mul_one, m] at h2
  refine ⟨F, hF, fun j => ?_⟩
  rw [← Matrix.mul_one (F j), ← h2, Matrix.mul_sum, Finset.sum_eq_single j (fun k _ o => by
    rw [← Matrix.mul_assoc, hF.2.2, if_neg o.symm, Matrix.zero_mul]) (by simp), ← Matrix.mul_assoc, hF.2.2, if_pos rfl]
  exact ζ.v527400.mul fun k i => s _ _
include h₀
theorem w537567 : w433119 19 Ω fun M => ∀ μ ∈ v202846 D μ₀, ∀ μ' ∈ v202846 D μ₀, ∀ (γ : w467740 g) δ, w581521.w323984 B.D.L B.D.y₀ δ → w810138.w217070 M γ.1 1 → w217210 M δ.1 1 →
    w246276 ℝ (v886128 γ.1) * w040329 (v918804 (e.σ μ).1) = w040329 (v918804 (e.σ μ').1) * w246276 ℝ (v886128 γ.1) → (e.σ μ').2 = v089970 δ (e.σ μ).2 → ∀ x,
      (∃ y, v180813 e y = v886128 γ.1 * v180813 e x * (v886128 γ.1)⁻¹ ∧ e.α *ᵥ y = w430843 δ *ᵥ e.α *ᵥ x) ∧ v886128 γ.1 * w165243 e x ∈ LinearMap.range (w165243 e) := by
  obtain ⟨F, hF, sF⟩ := w252600 ζ a
  refine w582036 (w467406 (w308027 (K := fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-w825663 B.D.L ℚ)) ?_
    (.w683382 (w117227.w771071.w595371 .w771071) .v665726 .v665726 ζ.k.v480196) (ζ.v799560.w581994 (ζ.α 2)))
    (w389507 fun i => w389507 fun j => w246534 (ν := 10) .w771071 ((ζ.v510590 i _).mul (sF j).mono))) ?_
  · rw [fromBlocks_transpose, ← kroneckerMap_transpose, transpose_neg, transpose_neg, w804354, J_transpose]
    ext (i | i) (j | j) <;> simp
  rintro M - ⟨h, h'⟩ μ m μ' m' γ δ d p q c y x
  have s := ((a.G.f.w586532 g).2.1 γ).1
  have s' : (v886128 γ.1)ᵀ * -J (Fin g) ℚ * v886128 γ.1 = -J (Fin g) ℚ := by rw [mul_neg, neg_mul, SymplecticGroup.mem_iff'.1 s]
  have p : w231743 M (v886128 γ.1 - 1) := w981454 p
  constructor
  · obtain ⟨u, hu⟩ := h (fromBlocks (v886128 γ.1 ⊗ₖ v886128 γ.1) 0 0 (w430843 δ)) (fromBlocks (v886128 γ⁻¹.1 ⊗ₖ v886128 γ⁻¹.1) 0 0 (w430843 δ⁻¹)) _ _ _ _
      (by simp [fromBlocks_multiply, ← mul_kronecker_mul, (w798973 γ).1, (w002485 δ).1, -SymplecticGroup.coe_inv]) (w471046 p (w881329 _) (w981454 q))
      (.w683382 (((w881329 _).w595371 (w881329 _)).mono 1 (by simp)) w659632 w659632 (w881329 _))
      (by simp only [fromBlocks_transpose, ← kroneckerMap_transpose, fromBlocks_multiply, ← mul_kronecker_mul, s', transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [mul_neg, neg_mul, (w960052 d).w825663 (w002485 δ).1])
      (w749941 e a h₀ m rfl).1 (w749941 e a h₀ m' rfl).1 (w749941 e a h₀ m rfl).2 (w749941 e a h₀ m' rfl).2 (by
        simp only [w530652, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, c]
        rw [y, v089970, ← w738304, (w125084.1 (w960052 d)).w178655 (g' := w246276 ℝ (w430843 δ⁻¹)) (by rw [← w675402, (w002485 δ).1, w568596]), mul_assoc, ← w675402,
          (w002485 δ).2, w568596, mul_one])
    rw [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hu
    simp only [Matrix.zero_mul, add_zero, zero_add] at hu
    refine ⟨u *ᵥ x, ?_, by rw [mulVec_mulVec, ← hu.2, mulVec_mulVec]⟩
    have := congrArg (· *ᵥ x) hu.1
    simp only [← mulVec_mulVec, w589379, kronecker_mulVec_vec, vec_inj] at this
    rw [SymplecticGroup.inv_eq_symplectic_inv _ s]
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ + v180813 e (u *ᵥ x) * J_squared (Fin g) ℚ
  · obtain ⟨u, hu⟩ := (hF.w471465 a).2 fun i j => h' i j _ _ _ _ (w798973 γ).1 p (w881329 _) s' (w336586 e a m') (hF.w557006 a h₀ m i j) (hF.w557006 a h₀ m' i j) c
    exact ⟨u *ᵥ x, ((w844588 e).2 fun j => by rw [mulVec_mulVec, hu, mulVec_mulVec]).symm⟩
theorem w328231 : w433119 19 Ω fun M => ∀ μ ∈ v202846 D μ₀, ∀ μ' ∈ v202846 D μ₀, ∀ (β : w467740 (g + r)) δ, w419489 β → w581521.w323984 B.D.L B.D.y₀ δ →
    w810138.w217070 M (w228282.w769232 β.1) 1 → (∀ i j, (M : ℤ) ∣ β.1 (w694113 g r (.inl i)) (.inr (Fin.natAdd g j))) → w217210 M δ.1 1 →
      e.σ μ' = (w810138.v089970 β.1 (e.σ μ).1, v089970 δ (e.σ μ).2) → ∃ γ, w231743 1 γ ∧ v667774 e (v886128 β.1) (w430843 δ) γ := by
  refine w582036 (w467406 (w467406 (w537567 ζ a h₀) (w003023 ζ).mono) (Q := (2 ∣ ·)) fun _ _ => (Nat.dvd_factorial two_pos v847862).trans) ?_
  rintro M - ⟨⟨h, h'⟩, k, hk⟩ μ m μ' m' β δ p d c1 c2 w915672 w
  obtain ⟨-, γ, b, c, e1, e2⟩ := (a.l.w051665 g r).2.2.1 β p
  have s := ((a.G.f.w586532 g).2.1 γ).1
  have hb : w231743 M (b.map (Int.cast : ℤ → ℚ)) := by
    rw [← (congrArg (w484432 _ _) e2).trans (w800414 ..)]
    exact w992790 (Z := β.1.submatrix _ _) c2
  have hc := w881329 c
  generalize b.map (Int.cast : ℤ → ℚ) = b, c.map (Int.cast : ℤ → ℚ) = c at e2 hb hc
  have key := fun (φ : ℂ →ₗ[ℚ] ℚ) t A v S (u : e.ρ (φ ∘ ((2 * I) • μ)) = v602622 t A v S) (i : w238469 A) => v975481 e a (x := φ ∘ ((2 * I) • μ'))
    ((IsUnit.of_mul_eq_one _ (e2 ▸ (w798973 β).1)).mul_right_cancel (.trans (by
      have := congrArg (Matrix.map · φ) (w379555 a p (w023841 e m).1.1).2
      simp only [w222755, w565251, show w810138.v089970 β.1 (e.σ μ).1 = _ from (congrArg Prod.fst w).symm, (w023841 e m).2.2, (w023841 e m').2.2, w229286] at this
      rwa [← e2, ← u]) (w391106 a s b ((2 : ℚ)⁻¹ • c) t v S i)))
  replace h := h μ m μ' m' γ δ d (e1 ▸ c1) w915672 (w577332 fun φ => by
    rw [w222755, w565251, w137435 e a m, w137435 e a m', show v180813 e (φ ∘ w917840 μ') = _ from (key (φ ∘ₗ reLm.restrictScalars ℚ) _ _ _ _ (v489398 e a h₀ _)
      (w479829 e a _).2.1).1, inv_eq_right_inv (w798973 γ).1, mul_assoc, (w798973 γ).2, mul_one]; rfl) (congrArg Prod.snd w)
  have r1 : ∀ x, ∀ v ∈ LinearMap.range (w165243 e), v180813 e x * v ∈ LinearMap.range (w165243 e) := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨_, by rw [← w691979 e a h₀ x (w452417 (v881710 y)).1, (w462872 e a y).2.1]⟩
  have r2 : ∀ v ∈ LinearMap.range (w165243 e), ∀ v' ∈ LinearMap.range (w165243 e), w601501 v v' ∈ LinearMap.range (w603763 e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, by rw [← w356495 e a h₀ (w452417 (v881710 x)).1 (w452417 (v881710 y)).1, (w462872 e a y).2.1, (w462872 e a x).2.1]⟩
  obtain ⟨φ, q⟩ := w268028 e a
  obtain ⟨-, w456038, w475049⟩ := key φ _ _ _ _ (q μ m _ rfl).1 (by simp [w238469])
  simp only [mul_zero, zero_mul, Matrix.zero_mul, sub_zero, one_smul, (w755547 _).2.1, smul_zero, mul_one, smul_smul] at w456038 w475049
  have w841755 : b ∈ LinearMap.range (w165243 e) := by
    rw [← sub_eq_iff_eq_add'.2 w456038]; exact sub_mem ⟨_, rfl⟩ (h _).2
  obtain ⟨z, hz⟩ : (2 : ℚ)⁻¹ • c ∈ LinearMap.range (w603763 e) := Submodule.smul_mem _ _ (by
    rw [mul_inv_cancel₀ two_ne_zero, one_smul] at w475049
    rw [← sub_eq_iff_eq_add'.2 w475049]; exact sub_mem ⟨_, rfl⟩ (add_mem ⟨_, rfl⟩ (r2 _ w841755 _ (h _).2)))
  rw [← (w462872 e a z).2.2] at hz
  have w066881 := w066881 (D := D) z
  generalize w260135 D ℚ *ᵥ z = z at hz w066881
  obtain ⟨u, hu⟩ := w901739 e (β := w228282.v453658 (v886128 γ.1) b 0) (δ := w430843 δ) fun x => by
    obtain ⟨⟨y, w223984, y2⟩, w501625⟩ := h x
    obtain ⟨v, w573381⟩ := add_mem (sub_mem w501625 (r1 y _ w841755)) (Submodule.smul_mem _ (-w731930 D ℚ x) w841755)
    obtain ⟨t, ht⟩ := sub_mem (add_mem (LinearMap.mem_range_self _ x) (r2 _ w841755 _ w501625)) (Submodule.smul_mem _ (2 : ℚ)⁻¹ (r2 _ w841755 _ (r1 y _ w841755)))
    obtain ⟨u, u1, w780697⟩ := mk e a (-w731930 D ℚ x) y v t
    exact ⟨u, by rw [v489398 e a h₀ x, w391106 a s _ _ _ _ _ (w479829 e a x).2.1, u1, w573381, ht, w223984, smul_zero, add_zero], w780697.trans y2⟩
  have w694113 : w228282.v453658 1 0 (w603763 e z) * w228282.v453658 (v886128 γ.1) b 0 = v886128 β.1 := by
    rw [(((a.l.w051665 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, e2, hz]; simp [w601501]
  have w674330 : w231743 2⁻¹ (w228282.v453658 1 (0 : w772616 g r ℚ) (w603763 e z) - 1) :=
    w670045 (by simpa using w659632) w659632 (by simpa using w659632) (by simpa [hz] using hc.w942729 2⁻¹)
  have w662402 : w231743 1 (ad D.L ℚ z) := by
    have := e.w502884 z w066881 fun i j => by
      obtain ⟨k, hk⟩ := w674330 i j
      rw [v113116 e a w066881, show v602622 0 0 0 (w603763 e z) i j = (w228282.v453658 1 (0 : w772616 g r ℚ) (w603763 e z) - 1) i j by
        obtain ⟨i, rfl⟩ := (w228282.w694113 g r).surjective i
        obtain ⟨j, rfl⟩ := (w228282.w694113 g r).surjective j
        rcases i with i | i | i <;> rcases j with j | j | j <;> simp [w228282.v453658, v602622, w683382, one_apply], ← hk]
      simp [mul_left_comm]
    intro i j
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => ⟨(z k).num * D.L.c k i j, by simp [Rat.coe_int_num_of_den_eq_one (this k)]⟩
  refine ⟨_, (w008213.add w662402).w093127 (h' _ (v886128 β⁻¹.1 * w228282.v453658 1 0 (w603763 e z)) _ _ hu (mul_eq_one_comm.1 (by rw [mul_assoc, w694113, (w798973 β).2]))
    (w670045 (w981454 (e1 ▸ c1)) hb ((hb.v159054.w093127 w387731).w093127 (w881329 _)) (w659632.v121055 ((((hb.v159054.w093127 w387731).mul hb).w942729 _).mono k ?_)))
    ((w881329 _).w222759 ?_) (w981454 w915672)), by simpa [w694113] using (w513754 e a h₀ w066881).mul hu⟩
  · rw [hk]; push_cast; ring
  · simpa using w674330.add (w008213.mono 2 (by simp))
theorem w542881 : ∃ N, 0 < N ∧ N ≤ E 23 Ω ∧ ∀ γ : w473129 n, w323984 D μ₀ (γ.1.map Int.cast) → w323984 D μ₀ (γ⁻¹.1.map Int.cast) → w217210 N γ.1 1 →
    ∃ (β : w467740 (g + r)) (δ : w473129 B.D.n), w419489 β ∧ w581521.w323984 B.D.L B.D.y₀ δ ∧ v667774 e (v886128 β.1) (w430843 δ) (w430843 γ) := by
  obtain ⟨F, hF, sF⟩ := w252600 ζ a
  obtain ⟨s, hs, w833695⟩ := (ζ.α 0).v562041
  replace hs : e.α * s = 1 := (v762676 e).elim fun t k => by rw [← Matrix.mul_one (_ * s), ← k, ← Matrix.mul_assoc, hs]
  generalize hK : ∑ j, (v510590 e j * F j)ᵀ * -J (Fin g) ℚ * (v510590 e j * F j) = K
  have w821985 : w117227 9 Ω K := hK ▸ w117227.v078602 fun j => (((ζ.v510590 j _).mul (sF j)).v159054.mul .w771071).mul ((ζ.v510590 j _).mul (sF j).mono)
  have pd : ∀ μ ∈ v202846 D μ₀, (w246276 ℝ K * w040329 (v918804 (e.σ μ).1)).PosDef := fun μ m => by
    convert w977770 (w336586 e a m) (E := fun j => w246276 ℝ (v510590 e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show w246276 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change w246276 ℝ _ * _ = _
    rw [w675402 _ (v510590 e j * F j), w675402 _ (-J _ ℚ), w778659, mul_assoc, hF.w557006 a h₀ m]
    simp only [mul_assoc]
  have cm := fun μ (m : μ ∈ v202846 D μ₀) => w972899 (by simp [← hK, transpose_sum, mul_assoc, -transpose_mul, transpose_mul (_ : v460876 g ℚ)])
    (by simp) (pd μ m) (w336586 e a m)
  obtain ⟨M, hM, w805183, h⟩ := (w246534 (ν := 11) w821985.mono (w821985.v308409.mul .w771071)).ex
  have w652651 : IsLinearMap ℚ (w858857 e F) := ⟨by simp [w858857, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], by simp [w858857, Finset.smul_sum]⟩
  obtain ⟨N, hN, w685173, ⟨h1, h2⟩, h3, h4⟩ := w433119.ex (ν := 22) (w467406 (w467406 (w099618 w652651 hM w805183 fun X x => .v078602 fun j =>
    ((ζ.v510590 j _).mul (x _)).mul (sF j).mono) (w099618 (f := fun X : w427199 n ℚ => e.α * X * s)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos (one_le_two.trans v847862) fun X x => ((ζ.α _).mul (x _)).mul w833695.mono)) (w467406
    (w099618 (f := fun X : w427199 n ℚ => w165243 e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos v847862
      fun X x => (w372735 (ζ.rw (x 18))).2.1)
    (w099618 (f := fun X : w427199 n ℚ => w603763 e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos v847862
      fun X x => (w372735 (ζ.rw (x 18))).2.2)))
  refine ⟨N, hN, w685173, fun γ A A' c => ?_⟩
  have q := w342685 e a h₀ A
  have q' := w342685 e a h₀ A'
  obtain ⟨i, i'⟩ := w002485 γ
  have c : w231743 N (w430843 γ - 1) := w981454 c
  have c' : w231743 N (w430843 γ⁻¹ - 1) := by simpa [sub_mul, i] using (c.w093127 (B := w430843 γ⁻¹) (w881329 _)).v480196
  generalize w430843 γ = u, w430843 γ⁻¹ = u' at q q' i i' c c'
  have m := mem_connectedComponentIn h₀
  replace h1 : ∀ X, w231743 N (X - 1) → w231743 M (w858857 e F X - 1) ∧ w231743 1 (w858857 e F X) ∧ w231743 1 (e.α * X * s) := fun X c => by
    have := h1 _ c
    rw [w652651.map_sub, show w858857 e F 1 = 1 by simpa [w858857] using hF.1] at this
    exact ⟨this, by simpa using this.v122109.add w008213, by simpa [Matrix.mul_sub, Matrix.sub_mul, hs] using (h2 _ c).v122109.add w008213⟩
  have w403562 : w917840 (w246276 ℂ u *ᵥ μ₀) = w246276 ℝ u *ᵥ w917840 μ₀ := w124797 fun φ => by
    rw [w783970]
    exact .trans (by rw [mulVec_smul]; rfl) (w783970 (φ ∘ₗ reLm.restrictScalars ℚ) u ((2 * I) • μ₀))
  have sp : w858857 e F u ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.mem_iff'.2 (by
    have k := hK ▸ hF.w763547 a h₀ q
    have k' := mul_eq_one_comm.1 (w786746 (pd _ m))
    have := h _ _ _ _ (hF.ext fun y o => by
      rw [Matrix.mul_assoc, (hF.w991681 a q' y).2 o, (hF.w991681 a q _).2 (q'.hi _ o), mulVec_mulVec, i, one_mulVec, Matrix.one_mul])
      (h1 _ c).1 (h1 _ c').2.1 k (pd _ q.mem) (cm _ m) (cm _ q.mem)
      (w577332 fun φ => by rw [w222755, w565251, w137435 e a m, w137435 e a q.mem, w403562, w783970, hF.v413562 a h₀ q i])
    linear_combination (norm := noncomm_ring) (w858857 e F u)ᵀ * K * this + k * K⁻¹ * J (Fin g) ℚ + k' * J (Fin g) ℚ -
      (w858857 e F u)ᵀ * k' * J (Fin g) ℚ * w858857 e F u)
  have b := (h3 _ c).v480196
  have d := (h4 _ c).w942729 (-2⁻¹)
  rw [sub_mulVec, one_mulVec, map_sub] at b d
  rw [(v975481 e a (w120991 e a)).2.1, sub_zero] at b
  rw [(v975481 e a (w120991 e a)).2.2, sub_zero] at d
  obtain ⟨β, p, e1⟩ := w458150 (by simpa using w231743.add (w670045 (h1 _ c).1.v122109 b.v122109 ((b.v122109.v159054.w093127 w387731).w093127 (h1 _ c).2.1)
      ((d.mono (-1) (by simp)).v121055 ((((b.v159054.w093127 w387731).w093127 b.v122109).w942729 _).mono 1 (by simp)))) w008213)
    ((((a.l.w051665 g r).1 ℚ).1 _).2 ⟨_, sp, -w165243 e (u *ᵥ D.w), -(2 : ℚ)⁻¹ • w603763 e (u *ᵥ D.w), (w479829 e a _).2.2.smul _, rfl⟩)
  obtain ⟨δ, e2⟩ := w950700 (h1 _ c).2.2 (h1 _ c').2.2 (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← q.v599770 e i hs, Matrix.mul_assoc e.α, i, Matrix.mul_one, hs])
  have R : v667774 e (v886128 β.1) (w430843 δ) u := ⟨e2 ▸ q.v599770 e i hs, e1 ▸ hF.rel a h₀ q i sp⟩
  refine ⟨β, δ, p, w329596 (fun x => w231635 fun y => ?_) (w023841 e m).1.2 ?_, R⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← hs]
    simp only [← mulVec_mulVec, ← w262166, ← R.v599770, q.hm.w059037]
  · convert (w023841 e q.mem).1.2 using 1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [v089970, ← w738304, ← mulVec_smul, ← w639108 e m, ← w639108 e q.mem, w403562, mulVec_mulVec, ← w675402, R.1]
omit ζ a h₀ in
theorem w917290 {G F : Type} [Group G] [Finite F] {P Q : G → Prop} (f : ∀ x, P x → F) (h : ∀ x p y q, f x p = f y q → Q (x⁻¹ * y)) :
    ∃ T : Finset G, T.card ≤ Nat.card F ∧ ∀ x, P x → ∃ t ∈ T, Q (t⁻¹ * x) := by
  classical
  have := Fintype.ofFinite F
  choose t p k using fun y : {y // ∃ x p, f x p = y} => y.2
  exact ⟨Finset.univ.image t, Finset.card_image_le.trans ((Fintype.card_subtype_le _).trans Nat.card_eq_fintype_card.ge),
    fun x q => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨_, x, q, rfl⟩), h _ _ _ _ (k _)⟩⟩
omit ζ a h₀ in
theorem w939315 (n N : ℕ) : Nat.card (w427199 n (ZMod N)) = (N ^ n) ^ n := by
  change Nat.card (Fin n → Fin n → ZMod N) = _
  simp [Nat.card_fun]
theorem w655840 (x : w037870) {M c 𝒯} (hM : 0 < M) (G : w228282.w767388 g M c 𝒯) (w269440 : (E 19 Ω).factorial ∣ M) {S : Finset (w467740 (g + r))}
    (hS : ∀ γ, w419489 γ → ∃ γ' ∈ S, w419489 γ' ∧ γ'⁻¹ * γ ∈ w228282.w457624 g r M) :
    e.v854328 M (w915440 e M) ∧ w837530.v185394 D μ₀ (w915440 e M) ((E 23 Ω ^ n) ^ n * (S.card * (M ^ B.D.n) ^ B.D.n)) := by
  classical
  obtain ⟨N, hN, w685173, l⟩ := w542881 ζ a h₀
  have d := w328231 ζ a h₀ M hM w269440
  have b := a.b.w860498 g r M c 𝒯 G
  have p : ∀ {β}, β ∈ w228282.w457624 g r M → w419489 β := fun h => ((b.mem _).1 h).1
  have lv := fun M => (x.lv B.D M).1
  replace d : ∀ μ ∈ v202846 D μ₀, ∀ μ' ∈ v202846 D μ₀, ∀ β ∈ w228282.w457624 g r M, ∀ δ ∈ B.D.w499190 M, _ → _ := fun μ m μ' m' β s δ t =>
    d μ m μ' m' β δ (p s) ((lv M δ).1 t).1 (fun i j => (b.w602365 β s).1.elim (fun h => .trans ⟨2, by push_cast; ring⟩ (h i j)) fun h => by
      obtain ⟨F, hF, -⟩ := w439204 e a
      obtain rfl := h.1
      simpa using congrFun (congrFun hF i) i) (b.w602365 β s).2 ((lv M δ).1 t).2
  have c1 : ∀ μ ∈ v202846 D μ₀, ∀ μ' ∈ v202846 D μ₀, e.σ μ' ∈ w892357.w059429 M {e.σ μ} ↔ ∃ γ ∈ w915440 e M, μ' = w246276 ℂ (w430843 γ) *ᵥ μ := fun μ m μ' m' => by
    constructor
    · rintro ⟨β, s, δ, t, _, rfl, w⟩
      obtain ⟨u, i, R⟩ := d μ m μ' m' β s δ t w
      obtain ⟨u', i', R'⟩ := d μ' m' μ m _ (inv_mem s) _ (inv_mem t) (Prod.ext (by
        have q := fun β s => ((a.l.w051665 g r).2.2.1 β (p s)).1
        simp only [w, (a.G.f.w586532 _).1]
        rw [← ((a.l.w751528 g r _ (w023841 e m).1.1).2.2.2 _ (q _ s)).2.2 _ (q _ (inv_mem s)), (w798973 β).2, ((a.G.f.w586532 _).2.2.1 _).1])
        (by simp only [w, v089970]; rw [mulVec_mulVec, (w619373 δ).2, one_mulVec]))
      have := R.mul R'
      rw [(w798973 β).1, (w002485 δ).1] at this
      obtain ⟨γ, rfl⟩ := w950700 i i' this.v122109
      have v := R.w754151 a (p s) ((lv M δ).1 t).1 m
      exact ⟨γ, ⟨β, s, δ, t, R⟩, w886067 e m' v.1 (w.trans v.2)⟩
    · rintro ⟨γ, ⟨β, s, δ, t, R⟩, rfl⟩
      exact ⟨β, s, δ, t, _, rfl, (R.w754151 a (p s) ((lv M δ).1 t).1 m).2.symm⟩
  refine (fun w899098 : w837530.v185394 D μ₀ (w915440 e M) _ => ⟨⟨⟨w899098.1, w899098.2.elim fun T h => ⟨T, T.finite_toSet, h.2⟩⟩, fun γ h => h,
    fun μ m μ' m' => ⟨(c1 μ m μ' m').trans (exists_congr fun γ => and_congr_right fun _ => ?_), ?_, ?_⟩⟩, w899098⟩)
    ⟨fun γ ⟨β, s, δ, t, R⟩ => R.v905798 a (p s) ((lv M δ).1 t).1 (p (inv_mem s)) ((lv M _).1 (inv_mem t)).1, ?_⟩
  · have := NeZero.of_pos hN
    have := NeZero.of_pos hM
    obtain ⟨T, f, h⟩ := w917290 (Q := fun γ => ∃ (β : w467740 (g + r)) (δ : w473129 B.D.n), w419489 β ∧ w581521.w323984 B.D.L B.D.y₀ δ ∧
      v667774 e (v886128 β.1) (w430843 δ) (w430843 γ)) (fun γ _ => w656176 (ZMod N) γ) fun γ i γ' i' h => l _ (w199624 i i') (by simpa using w199624 i' i) (w151568 h)
    choose β δ p1 p2 w042049 using fun (γ : w473129 n) (h : ∃ (β : w467740 (g + r)) (δ : w473129 B.D.n), w419489 β ∧ w581521.w323984 B.D.L B.D.y₀ δ ∧
      v667774 e (v886128 β.1) (w430843 δ) (w430843 γ)) => h
    choose t t1 _ t2 using hS
    have o := fun γ h => (lv 1 _).2 ⟨p2 γ h, fun _ _ => one_dvd _⟩
    obtain ⟨T', f', h'⟩ := w917290 (Q := (· ∈ w915440 e M)) (fun γ h => ((⟨_, t1 _ (p1 γ h)⟩ : S), w656176 (ZMod M) (δ γ h))) fun γ i γ' i' h =>
      ⟨(β γ i)⁻¹ * β γ' i', by
        have := mul_mem (inv_mem (t2 _ (p1 γ i))) (t2 _ (p1 γ' i'))
        rwa [show t _ (p1 γ i) = t _ (p1 γ' i') from congrArg (·.1.1) h, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this,
      _, (lv M _).2 ⟨((lv 1 _).1 (mul_mem (inv_mem (o γ i)) (o γ' i'))).1, w151568 (congrArg Prod.snd h)⟩, by
        rw [w119666, show w430843 _ = _ from w283727 _ _, show w430843 _ = _ from w283727 _ _]
        exact ((w042049 γ i).v308409 (w798973 _).2 (w002485 _).2 (w002485 _).1).mul (w042049 γ' i')⟩
    rw [Nat.card_prod, w939315, Nat.card_eq_finsetCard] at f'
    refine ⟨T.image₂ (· * ·) T', (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul (f.trans ((w939315 _ _).trans_le (by gcongr))) f'),
      fun γ i => ?_⟩
    obtain ⟨u, m, k⟩ := h γ i
    obtain ⟨v, m', k'⟩ := h' _ k
    exact ⟨_, Finset.mem_image₂_of_mem m m', by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  · rw [w738304]
    refine ⟨fun h => ⟨0, zero_mem _, by rwa [w611040, add_zero, mul_one]⟩, fun ⟨s, o, h⟩ => ?_⟩
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) o,
      w611040, add_zero, mul_one] at h
  · rintro ⟨β, s, δ, t, z, w, k⟩
    obtain ⟨v, o, m1, rfl⟩ := (w784069 e a m).1 w
    obtain ⟨γ, i, h⟩ := (c1 _ m1 _ m').1 ⟨β, s, δ, t, _, rfl, k⟩
    exact ⟨γ, i, v, o, by rwa [← mulVec_mulVec, w198504 e a m h₀ (w205928 o), ← w738304]⟩
  · rintro ⟨γ, i, v, o, h⟩
    rw [← mulVec_mulVec, w198504 e a m h₀ (w205928 o), ← w738304] at h
    obtain ⟨β, s, δ, t, R⟩ := inv_mem i
    have m1 := (R.w754151 a (p s) ((lv M δ).1 t).1 m').1
    rw [h, mulVec_mulVec, ← w675402, (w002485 γ).2, w568596, one_mulVec] at m1
    obtain ⟨β, s, δ, t, _, rfl, k⟩ := (c1 _ m1 _ m').2 ⟨γ, i, h⟩
    exact ⟨β, s, δ, t, _, (w784069 e a m).2 ⟨v, o, m1, rfl⟩, k⟩
end w175273.w675311.N
namespace w837530.w677880
open Matrix w581521 w175273 w175273.w675311 w175273.w675311.N
open w399838 (w265480 w599178)
open w810138 (w613553)
open w299695 (w524132 E Le)
def w865193 : Prop := ∀ g r M, 0 < M → 2 ∣ M → ∃ G : Finset (w810138.w467740 (g + r)),
  G.card ≤ (Fintype.card (w810138.w529675 g M)).factorial * (4 * M) ^ Fintype.card (w228282.w247873 g r M) ∧
    ∀ γ, w228282.w419489 γ → ∃ γ' ∈ G, w228282.w419489 γ' ∧ γ'⁻¹ * γ ∈ w228282.w457624 g r M
theorem w854427 (w085240 : w399838.K.w061500) {a b : Type} {A : Matrix a b ℚ} {R : ℕ} (h : w599178 R A) (ν : ℕ) : N.w117227 ν (E 1 R) A := fun i j => by
  obtain ⟨P, p0, p1, p2, w042049⟩ := h i j
  have := (w085240 R (A i j) ⟨P, p0, p1, p2, by
    rw [show ((A i j : ℚ) : ℂ) = (Rat.castHom ℂ).toIntAlgHom (A i j) from rfl, Polynomial.aeval_algHom_apply, w042049, map_zero]⟩).2.2.2.2.2.2 _ rfl
  exact w399838.B.w942054 ⟨by have := this.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, this.1⟩ (w299695.w718892 ν (w299695.w633640 1 R))
theorem w340772 (a : w481439) (x : w037870) (w085240 : w399838.K.w061500) (go : w228282.w928204 9) (cos : w865193) : w625077 fun _ D μ₀ _ _ _ _ e => ∀ R, w350125 e R → ∀ M, 0 < M →
    (E 20 R).factorial ∣ M → e.v854328 M (w915440 e M) ∧ v185394 D μ₀ (w915440 e M) (E 25 (R + M)) := by
  rintro n D μ₀ h₀ g r B 𝔲 e R ⟨⟨nR, w229224, w963894, -⟩, w011638, ⟨⟨b, ⟨w972062, w111335⟩, -⟩, -⟩, sα, w439196, -⟩ M hM w269440
  replace b : w524132 R := b
  have := Fact.mk (b.E 1)
  have g1 : g ≤ R := le_self_add.trans w011638
  have r1 : r ≤ R := le_add_self.trans w011638
  have cd : ∀ (a : Type) [Fintype a], Fintype.card a ≤ (R + R) * (R + R) + R → w688233 (E 1 R) a := fun a _ h =>
    ⟨h.trans (w299695.w938564 b (.add (.mul (.add (.v570375 le_rfl) (.v570375 le_rfl)) (.add (.v570375 le_rfl) (.v570375 le_rfl))) (.v570375 le_rfl)))⟩
  have w588463 : R + R ≤ (R + R) * (R + R) := Nat.le_mul_self _
  have := cd (Fin n) (by rw [Fintype.card_fin]; omega)
  have := cd (Fin B.D.n) (by rw [Fintype.card_fin]; omega)
  have := cd (Fin r) (by rw [Fintype.card_fin]; omega)
  have := cd (w613553 g) (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have := cd (w613553 (g + r)) (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have := cd (Fin r × Fin n) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact le_add_right (Nat.mul_le_mul (by omega) (by omega)))
  have := cd (w613553 g × w613553 g ⊕ Fin B.D.n) (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; gcongr)
  have := cd (w613553 (g + r) × w613553 (g + r) ⊕ Fin B.D.n) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) w972062)
  have w174531 : ∀ {m} {L : w148367 m}, (∀ i j k, |L.c i j k| ≤ R) → ∀ i, N.w117227 0 (E 1 R) ((L.c i).map (Int.cast : ℤ → ℚ)) := fun h i j k =>
    w399838.B.w942054 (w399838.B.w592996 (h i j k) (lt_of_lt_of_le (by norm_num) b)) (w299695.w633640 1 R)
  rw [← w299695.w579519 19 1] at w269440
  obtain ⟨c, 𝒯, G⟩ := go g M ⟨hM, (Nat.factorial_dvd_factorial (w299695.up (w299695.w689939 9 (w299695.w938564 b (.add (.v570375 g1) .v952775))))).trans w269440⟩
  obtain ⟨S, cS, hS⟩ := cos g r M hM ((Nat.dvd_factorial two_pos v847862).trans w269440)
  obtain ⟨h, i, T, w908345, hT⟩ := w655840 (e := e) ⟨fun i => w854427 w085240 (w439196 i), w854427 w085240 sα, fun ν i _ => w399838.B.w942054 (w963894 i) (w299695.w718892 ν (w299695.w633640 1 R)),
    w174531 w229224, fun i j => by
      convert ((w174531 w111335 i).mul (w174531 w111335 j)).w033404 using 1
      simp [w825663, trace, mul_apply]⟩ a h₀ x hM G w269440 hS
  refine ⟨h, i, T, w908345.trans ?_, hT⟩
  have k : Fintype.card (w228282.w247873 g r M) ≤ (r * r + 1) * M ^ (g + g) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun]
    simp only [Fintype.card_sum, Fintype.card_fin]
    gcongr
    exact (Fintype.card_subtype_le _).trans (by simp)
  replace cS := cS.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) k))
  rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at cS
  have u : ∀ {y j}, y ≤ R → Le j (E 24 (R + M)) y := fun h => .v570375 (w299695.w718892 _ (le_add_right h))
  have m : ∀ {j}, Le j (E 24 (R + M)) M := .v570375 (w299695.w718892 _ le_add_self)
  rw [w299695.w579519]
  exact w299695.v791119 (b.mono le_self_add) (.mul (.pow (.pow (.v570375 (w299695.w689939 _ le_self_add)) (u nR)) (u nR)) (.mul (.v558824 cS
    (.mul (.v576702 (.pow m (.add (u g1) (u g1)))) (.pow (.mul .v952775 m) (.mul (.add (.mul (u r1) (u r1)) .v952775) (.pow m (.add (u g1) (u g1)))))))
    (.pow (.pow m (u w972062)) (u w972062))))
theorem w185917 (a : w481439) (x : w037870) (w085240 : w399838.K.w061500) (go : w228282.w928204 9) (cos : w865193) (F : ℕ → ℕ) (f : w265480 F) : w975890 F :=
  fun n D μ₀ h₀ g r B 𝔲 e R s M hM w269440 =>
  have b := s.2.2.1.1.1
  let ⟨h, i, T, c, t⟩ := w340772 a x w085240 go cos n D μ₀ h₀ g r B 𝔲 e R s M hM ((Nat.factorial_dvd_factorial (w029068 (m := 0) f b le_rfl)).trans w269440)
  ⟨_, h, i, T, c.trans (w029068 (m := 0) f (le_add_right b) le_rfl), t⟩
end w837530.w677880
