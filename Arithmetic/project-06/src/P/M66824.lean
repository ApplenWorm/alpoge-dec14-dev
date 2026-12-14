import P.M89658
import P.M40766
import P.M77512

open scoped NNReal BigOperators
open Matrix

noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

namespace w485928

theorem w427492 {K σ σ' 𝒜 ι : Type} [Field K] [Finite σ] [Fintype σ']
    [Finite 𝒜] [Finite ι] [DecidableEq ι] [DecidableEq σ'] (u : σ ⊕ σ' → 𝒜 → K)
    (M : Matrix σ' σ' K)
    (r : σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → K) (hu : LinearIndependent K u) (hM : M.det ≠ 0)
    (h1 : ∀ α l, r (.inl α) (.inl l) = u (.inl α) l) (h2 : ∀ α m, r (.inl α) (.inr m) = 0)
    (h3 : ∀ i β l, r (.inr (i, β)) (.inl l) = u (.inr β) l)
    (h4 : ∀ i β i' β', r (.inr (i, β)) (.inr (i', β')) = if i' = i then M β β' else 0) :
    LinearIndependent K r := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite 𝒜
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg
  have col : ∀ m, ∑ α, g α * r α m = 0 := fun m => by
    simpa using congrFun hg m
  have hinr : ∀ i β, g (.inr (i, β)) = 0 := by
    intro i
    have w573381 : (fun β => g (.inr (i, β))) ᵥ* M = 0 := by
      funext β'
      have e := col (.inr (i, β'))
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
      simp only [h2, h4, mul_zero, Finset.sum_const_zero, zero_add, mul_ite] at e
      simpa [Matrix.vecMul, dotProduct] using e
    intro β
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hM w573381) β
  have hinl : ∀ α, g (.inl α) = 0 := by
    have key := hu (Sum.elim (fun α => g (.inl α)) 0) ?_
    · intro α
      simpa using key (.inl α)
    funext l
    have e := col (.inl l)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
    simp only [h1, h3, hinr, zero_mul, Finset.sum_const_zero, add_zero] at e
    simpa [Fintype.sum_sum_type] using e
  rintro (α | ⟨i, β⟩)
  exacts [hinl α, hinr i β]

variable {R 𝒜 σ σ' ι : Type} [CommRing R] [Fintype 𝒜] [Fintype σ'] [DecidableEq ι]

def w922755 (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → R
  | .inl α, .inl l => w α l
  | .inl _, .inr _ => 0
  | .inr (_, β), .inl l => w' β l
  | .inr (i, β), .inr (i', β') => if i' = i then v489398 w' β (k β') else 0

def shift (k : σ' → 𝒜 → ℤ) (i : ι) (v : 𝒜 ⊕ ι × σ' → ℤ) : 𝒜 → ℤ :=
  fun l => v (.inl l) + ∑ β, v (.inr (i, β)) * k β l

omit [DecidableEq ι] in
theorem w170072 (u : σ → 𝒜 → R) (k : σ' → 𝒜 → ℤ) (i : ι) (α : σ) (v : 𝒜 ⊕ ι × σ' → ℤ) :
    v489398 u α (shift k i v) =
      ∑ l, u α l * (v (.inl l) : R) + ∑ β, (v (.inr (i, β)) : R) * v489398 u α (k β) := by
  simp only [v489398, shift, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring


theorem w780854 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ)
    (hk : ∀ α β, v489398 w α (k β) = 0) (i : ι) :
    w673423 (shift k i) (Sum.elim w w') fun α => w922755 w w' k (Sum.map id (Prod.mk i) α) := by
  refine ⟨⟨fun v v' => ?_, fun u => ⟨Sum.elim u 0, ?_⟩⟩, ?_⟩
  · funext l
    simp only [shift, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · funext l
    simp [shift]
  · rintro (α | β) v
    · have hk' : ∀ β, v489398 (Sum.elim w w') (.inl α) (k β) = 0 := fun β => hk α β
      rw [w170072]
      simp only [hk', mul_zero, Finset.sum_const_zero, add_zero]
      simp [v489398, Fintype.sum_sum_type, w922755]
    · rw [w170072]
      simp [v489398, Fintype.sum_sum_type, Fintype.sum_prod_type, w922755, mul_comm]

theorem w461932 {A : v166225} (P : A.w682678) [Finite σ] [Finite ι] [DecidableEq σ']
    (w : σ → 𝒜 → A.v129527) (w' : σ' → 𝒜 → A.v129527) (k : σ' → 𝒜 → ℤ) (hw : w999350 P (Sum.elim w w'))
    (hu : IsUnit (P.2 (Matrix.of fun β β' => v489398 w' β (k β')).det)) :
    w999350 P (w922755 (ι := ι) w w' k) := by
  set f : A.v129527 →+* w080701.w702044 P.1 := WittVector.constantCoeff.comp P.2 with hf
  have w557112 : (Matrix.of fun β β' => f (v489398 w' β (k β'))).det ≠ 0 := by
    have e := f.map_det (Matrix.of fun β β' => v489398 w' β (k β'))
    have e' : f.mapMatrix (Matrix.of fun β β' => v489398 w' β (k β')) =
        Matrix.of fun β β' => f (v489398 w' β (k β')) := by
      ext β β'
      simp
    rw [e', hf] at e
    rw [← e]
    exact (hu.map WittVector.constantCoeff).ne_zero
  refine w427492 (fun α l => (P.2 (Sum.elim w w' α l)).coeff 0) _ _ hw w557112
    (fun α l => rfl) (fun α m => ?_) (fun i β l => rfl) (fun i β i' β' => ?_)
  · simp [w922755]
  · simp only [Matrix.of_apply, w922755, hf, RingHom.comp_apply, WittVector.constantCoeff_apply]
    split_ifs <;> simp

variable {n : ℕ}

def w537248 (a : (σ ⊕ σ') × Fin n → ℝ≥0) (i : ι) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (.inl α, j)
  | (.inr (i', β), j) => if i' = i then a (.inr β, j) else 0

def w991223 (N : ℝ≥0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => N * a (.inl α, j)
  | (.inr _, _) => 0

theorem w577476 {A : v166225} (S : v501792 A n) [Fintype σ] [DecidableEq σ] [DecidableEq σ']
    (hG : w377374) (N : ℕ) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (s : ℝ) (hs : ∑ x, (a x : ℝ) ≤ s) :
    w113447 S (∑ i : Fin N, w537248 a i) (w991223 (ι := Fin N) (N : ℝ≥0) a) ^ 2 ≤
      n * S.κ * (N * s ^ 2) := by
  refine (hG S _ _).1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg n.cast_nonneg S.w963999))
  set t : σ' → ℝ := fun β => ∑ j, (a (.inr β, j) : ℝ)
  have t0 : ∀ β, 0 ≤ t β := fun β => Finset.sum_nonneg fun j _ => (a _).2
  have tsum : ∑ β, t β ≤ s := by
    refine le_trans ?_ hs
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => (a _).2)
  have sq : ∑ β, t β ^ 2 ≤ s ^ 2 := by
    calc ∑ β, t β ^ 2 ≤ ∑ β, t β * ∑ β', t β' := Finset.sum_le_sum fun β _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun β' _ => t0 β') (Finset.mem_univ β)) (t0 β)
      _ = (∑ β, t β) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun β _ => t0 β) tsum 2
  have h1 : ∀ α j, ((∑ i : Fin N, w537248 a i) (.inl α, j) : ℝ) -
      w991223 (ι := Fin N) (N : ℝ≥0) a (.inl α, j) = 0 := by
    intro α j
    simp [Finset.sum_apply, w537248, w991223]
  have h2 : ∀ i β j, |((∑ i' : Fin N, w537248 a i') (.inr (i, β), j) : ℝ) -
      w991223 (ι := Fin N) (N : ℝ≥0) a (.inr (i, β), j)| = a (.inr β, j) := by
    intro i β j
    simp [Finset.sum_apply, w537248, w991223]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [h1, h2, abs_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left sq N.cast_nonneg

theorem w359721 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    w673423 (fun (v : 𝒜 ⊕ ι × σ' → ℤ) l => v (.inl l)) w (w922755 (ι := ι) w w' k ∘ Sum.inl) :=
  ⟨⟨fun _ _ => rfl, fun u => ⟨Sum.elim u 0, rfl⟩⟩, fun α v => by
    simp [v489398, Fintype.sum_sum_type, w922755]⟩

theorem w237746 (w875376 : w439130.E.w267573) {A : v166225} {n : ℕ} {S : v501792 A n} {P : A.w682678}
    {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → v936915} {w : σ → 𝒜 → A.v129527}
    {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e e' p p' : ℝ} (h : S.w557519 P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.w557519 P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E (w875376 _ _ _ _ _ hE hp)).trans he⟩

theorem w992543 {A : v166225} {n : ℕ} {L : w140411 A n} (hL : L.v502187) :
    100 ≤ L.ε ∧ L.S.w894435 ≤ L.h ∧ L.top = (L.U : ℝ) ^ 4 * L.h ∧ 0 ≤ L.h ∧
    (L.U : ℝ) ^ 14 * L.ε = (L.U : ℝ) ^ 9 * L.S.lam ∧ 25 * (n * L.S.κ) ≤ L.U * (L.S.lam : ℝ) ^ 2 ∧
    2 * L.J ^ 2 + (L.U : ℝ) ^ 14 * L.S.w456622 ≤ L.μ₁ := by
  obtain ⟨⟨hU, w143865, w446949⟩, ⟨w605702, -, w528198⟩, -, w060301, ⟨w275207, -, hJ2, -⟩, -,
    ⟨hsize, -, hH, hUx⟩⟩ := hL
  have w383021 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have w647341 : (0 : ℝ) < L.U := by linarith
  have w535036 : 10 * (n : ℝ) ≤ L.U := by exact_mod_cast w446949
  have w455129 : (L.U : ℝ) ^ 6 ≤ L.S.lam := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans w605702
  have w391934 : (100 : ℝ) * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 6 := by
    rw [pow_succ]; nlinarith [pow_pos w647341 5]
  have w847787 : 0 ≤ L.J := by
    have : 0 ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) := mul_nonneg (by positivity) (by linarith)
    linarith
  have c0 := L.S.w727006.nonneg
  have w406525 : (1 : ℝ) ≤ L.S.w392597 := by exact_mod_cast L.S.one_le
  have w012389 := pow_pos w647341 5
  have w732818 := pow_pos w647341 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w140411.ε, le_div_iff₀ w012389]
    linarith
  · have w575453 : L.S.w894435 * (L.U : ℝ) ^ 3 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      have e1 : L.S.w894435 ≤ 2 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3) := by
        rw [v501792.w894435]
        have : (L.S.w392597 : ℝ) ^ 2 ≤ (L.S.w392597 : ℝ) ^ 3 := pow_le_pow_right₀ w406525 (by norm_num)
        nlinarith
      have e2 : (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have w359744 : (L.U : ℝ) ≤ L.S.lam := (le_self_pow₀ (by linarith) (by norm_num)).trans w455129
      have w694113 : (2 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by nlinarith
      have w033666 : 0 ≤ L.S.c₀ * (L.S.w392597 : ℝ) ^ 3 := by positivity
      have w574061 : 0 ≤ L.S.w894435 := by rw [v501792.w894435]; positivity
      calc L.S.w894435 * (L.U : ℝ) ^ 3 ≤ 2 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3) * (L.U : ℝ) ^ 60 :=
            mul_le_mul e1 e2 w732818.le (by positivity)
        _ = 2 * ((L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3)) := by ring
        _ ≤ 2 * L.J := by linarith
        _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_right w694113 w847787
    rw [w140411.h, le_div_iff₀ w732818]
    exact w575453
  · rw [w140411.top, w140411.h]
    field_simp
  · rw [w140411.h]
    positivity
  · rw [w140411.ε]
    field_simp
  · nlinarith
  · have w619739 : (4 : ℝ) ≤ (L.U : ℝ) ^ 15 := by
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := (L.U : ℝ)) (n := 14) (by linarith),
        pow_succ (L.U : ℝ) 14]
    have e : (L.U : ℝ) ^ 15 = (L.U : ℝ) ^ 14 * L.U := pow_succ _ 14
    have w664246 := pow_pos w647341 14
    have w153466 := sq_nonneg L.J
    have a1 : 4 * L.J ^ 2 ≤ L.μ₁ := (mul_le_mul_of_nonneg_right w619739 w153466).trans hJ2
    rcases le_or_gt L.S.w456622 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos w664246.le h]
    · have a2 : 2 * ((L.U : ℝ) ^ 14 * L.S.w456622) ≤ (L.U : ℝ) ^ 15 * L.S.w456622 := by
        rw [e]
        nlinarith [mul_pos w664246 h]
      nlinarith

theorem w125512 {A : v166225} {n : ℕ} {L : w140411 A n} (hL : L.v502187) {m : ℕ}
    (hm : m ≤ L.N + L.U ^ 15) :
    2 * (m : ℝ) * Real.exp (n * L.S.w794754 - L.x) ≤ L.π ∧ 2 * (m : ℝ) * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨⟨hU, -, -⟩, -, -, -, -, ⟨-, -, hπ, w464893, hN, -⟩, -⟩ := hL
  have w383021 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have w966260 : (1 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≤ L.N + (L.U : ℝ) ^ 15 := by exact_mod_cast hm
  have w619739 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have w012389 : (4 : ℝ) ≤ (L.U : ℝ) ^ 5 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have w973699 : 4 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 20 := by
    rw [show (L.U : ℝ) ^ 20 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 5 by ring]
    nlinarith
  have key : 2 * (m : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have E := Real.exp_pos (n * L.S.w794754 - L.x)
  have first : 2 * (m : ℝ) * Real.exp (n * L.S.w794754 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right key E.le).trans hπ
  have e0 : Real.exp (-L.x) ≤ Real.exp (n * L.S.w794754 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) w464893])
  exact ⟨first, (mul_le_mul_of_nonneg_left e0 (by positivity)).trans first⟩

theorem w853555 {A : v166225} {n : ℕ} {L : w140411 A n} (hL : L.v502187) (w460165 : w932280)
    (w802614 : w439130.E.w985487) {𝒜 σ' : Type} [Fintype 𝒜] [Fintype σ'] {N : ℕ}
    (z : 𝒜 → ℝ) (k : σ' → 𝒜 → ℤ) (Z : 𝒜 → v936915) (V : Fin N × σ' → v936915)
    (w651147 : w931289 (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0) (hσ' : Fintype.card σ' ≤ L.U)
    (hk : ∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) (i : Fin N) :
    ∃ g : w354531, w932892 (w060389 g Z) (v987712 (shift k i) (Sum.elim Z V))
      (2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
  classical
  have w793807 : (Fintype.card σ' : ℝ) ≤ Real.exp L.x := by
    have : (Fintype.card σ' : ℝ) ≤ L.U := by exact_mod_cast hσ'
    linarith [hL.size.2.2.2, Real.add_one_le_exp L.x]
  refine (fun ⟨g, hg⟩ => ⟨g, w802614 _ _ _ hg fun l v => v (.inl l)⟩)
    ((w460165 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x w651147).2 (Set.range Sum.inl)
    (fun v => Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0) (fun α => ?_) (fun v α hα => ?_)
    (fun v w573381 α => ?_))
  · rcases α with l | m
    · intro v v' h
      exact Finset.sum_congr rfl fun β _ => by rw [h (.inr (i, β)) (by simp)]
    · intro v v' _
      rfl
  · rcases α with l | m
    · exact absurd ⟨l, rfl⟩ hα
    · rfl
  · rcases α with l | m
    · have hb : ∀ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * L.x) := by
        intro β
        have h1 : |(v (.inr (i, β)) : ℝ)| ≤ Real.exp L.x := w573381 _
        have h2 : |(k β l : ℝ)| ≤ Real.exp (z l) / Real.exp (3 * L.x) :=
          (le_div_iff₀ (Real.exp_pos _)).2 (hk β l)
        have w694113 : Real.exp (z l - 2 * L.x) =
            Real.exp L.x * (Real.exp (z l) / Real.exp (3 * L.x)) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          ring_nf
        rw [Int.cast_mul, abs_mul, w694113]
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      calc |((Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0 (.inl l) : ℤ) : ℝ)|
          = |∑ β, ((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := by simp
        _ ≤ ∑ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _β : σ', Real.exp (z l - 2 * L.x) := Finset.sum_le_sum fun β _ => hb β
        _ = Fintype.card σ' * Real.exp (z l - 2 * L.x) := by simp
        _ ≤ Real.exp L.x * Real.exp (z l - 2 * L.x) :=
          mul_le_mul_of_nonneg_right w793807 (Real.exp_pos _).le
        _ = Real.exp (Sum.elim z (fun _ => L.x) (.inl l) - L.x) := by
          rw [← Real.exp_add]
          simp only [Sum.elim_inl]
          ring_nf
    · simp

theorem w947827 (w694869 : w289083) (w389050 : w792634) {A : v166225} {n : ℕ} {S : v501792 A n}
    {P : A.w682678} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype σ'] [DecidableEq σ'] {N : ℕ} {Z : 𝒜 → v936915} (w512847 : ∀ l, w080701.Loc (Z l))
    (V : Fin N × σ' → v936915) (w : σ → 𝒜 → A.v129527) (w' : σ' → 𝒜 → A.v129527) (k : σ' → 𝒜 → ℤ)
    (w441061 : ∀ α β, v489398 w α (k β) = 0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (y : A.M.F) (e p p' : ℝ)
    (i : Fin N) (g : w354531) (hrep : S.w557519 P Z (Sum.elim w w') a y e p)
    (hu : IsUnit (P.2 (Matrix.of fun β β' => v489398 w' β (k β')).det))
    (hoff : w932892 (w060389 g Z) (v987712 (shift k i) (Sum.elim Z V)) p') :
    S.w557519 P (Sum.elim Z V) (w922755 w w' k) (w537248 a i) (g • y) e (p - p') := by
  classical
  have hfr : w999350 P (w922755 (ι := Fin N) w w' k) := w461932 P w w' k hrep.1 hu
  refine ⟨hfr, fun E hE => ?_⟩
  have hc := (w389050 S P Z (Sum.elim w w') a y e p hP hrep).carry (Sum.elim Z V) (shift k i) _ g
    p' w512847 hoff (w780854 w w' k w441061 i)
  have hs := ((w694869 S P (w922755 w w' k) E hP hfr hE.1).sub (Sum.map id (Prod.mk i))
    (w537248 a i) a (Sum.map_injective.2 ⟨Function.injective_id, Prod.mk_right_injective i⟩)
    (fun β j => ?_) (fun x hx => ?_)).2
  · rw [hs]
    exact hc.2 E hE
  · rcases β with α | β
    · rfl
    · simp [w537248]
  · rcases x with ⟨α | ⟨i', β⟩, j⟩
    · exact absurd ⟨.inl α, rfl⟩ hx
    · have : i' ≠ i := fun e => hx ⟨.inr β, by simp [e]⟩
      simp [w537248, this]

theorem w033056 (w694869 : w289083) (w875376 : w439130.E.w267573) {A : v166225} {n : ℕ}
    {S : v501792 A n} {P : A.w682678} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {N : ℕ}
    (Z : 𝒜 ⊕ Fin N × σ' → v936915) (w : σ → 𝒜 → A.v129527) (w' : σ' → 𝒜 → A.v129527) (k : σ' → 𝒜 → ℤ)
    (a : (σ ⊕ σ') × Fin n → ℝ≥0) (x : A.M.F) (e δ p p' : ℝ)
    (hrep : S.w557519 P Z (w922755 w w' k) (∑ i : Fin N, w537248 a i) x e p)
    (hgd : w113447 S (∑ i : Fin N, w537248 a i) (w991223 (ι := Fin N) (N : ℝ≥0) a) ≤ δ)
    (hp : p' ≤ p) :
    S.w557519 P Z (w922755 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) x (e + δ) p' := by
  refine ⟨hrep.1.comp Sum.inl Sum.inl_injective, fun E hE => ?_⟩
  have w745764 := w875376 _ _ _ _ _ hE hp
  have w727006 := w694869 S P (w922755 (ι := Fin N) w w' k) E hP hrep.1 hE.1
  have hs : S.v749107 (w922755 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) P E =
      S.v749107 (w922755 w w' k) (w991223 (N : ℝ≥0) a) P E :=
    (w727006.sub (τ := σ) Sum.inl (w991223 (N : ℝ≥0) a)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2))
      Sum.inl_injective (fun β j => by simp [w991223]) fun x hx => ?_).2.symm
  · rw [hs]
    calc dist (A.w420401 P x) (S.v749107 (w922755 w w' k) (w991223 (N : ℝ≥0) a) P E)
        ≤ dist (A.w420401 P x) (S.v749107 (w922755 w w' k) (∑ i, w537248 a i) P E) +
          dist (S.v749107 (w922755 w w' k) (∑ i, w537248 a i) P E)
            (S.v749107 (w922755 w w' k) (w991223 (N : ℝ≥0) a) P E) := dist_triangle _ _ _
      _ ≤ e + δ := add_le_add (hrep.2 E w745764) (by rw [(w727006.metric _ _).1]; exact hgd)
  · rcases x with ⟨α | m, j⟩
    · exact absurd ⟨α, rfl⟩ hx
    · rfl

end w485928

open w485928 in
theorem w523500 : w141342 := by
  intro w869096 w501723 w694869 w389050 w460165 w105017 w674138 A n L hL 𝒜 σ _ _ _ _ σ' _ _ z w w' a k D c w034648 hσ'
    w441061 w557112 w342205 hk w922230 Z w512847
  obtain ⟨y, w712056, w949169⟩ := w922230 Z w512847
  obtain ⟨-, -, -, -, w802614, -, -, w674936, w087863, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, w875376, -, w341274, -, -⟩ := w439130.E.w730737
  obtain ⟨hε, w575453, htop, hh, w325738, hκ, hμ⟩ := w992543 hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.w883062.1
  have w592256 : L.S.v159054 ≤ 1 := hL.low.2.2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L.U ^ 14 := ⟨_, rfl⟩
  have w595136 : 0 < N := hN ▸ pow_pos (by have := hL.w883062.1; omega) _
  have w751008 : (N : ℝ) = (L.U : ℝ) ^ 14 := by rw [hN]; push_cast; ring
  choose w235974 w984921 using w512847.1
  have w750698 : ∀ l, DependsOn (Z l) ((Finset.univ.biUnion w235974 : Finset v642603) : Set v642603) := fun l =>
    (w984921 l).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem w235974 (Finset.mem_univ l)))
  obtain ⟨V, I', w005810, hV⟩ := w674936 (τ := Fin N × σ') (Finset.univ.biUnion w235974) fun _ => L.x
  have w651147 : w931289 (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0 := by
    have h := w087863 Z z 0 0 V 0 (fun _ => L.x) 0 _ I' hV w005810 (fun _ _ _ _ => rfl) w750698 w512847
      (fun _ => le_rfl) (w080701.w063112.w030168 fun ω ⟨β, hβ⟩ => by simp at hβ).le
    have e : (fun β ω => V β ω + (0 : Fin N × σ' → v936915) β ω) = V := by
      funext β ω
      simp
    rw [e] at h
    exact w341274 _ _ _ _ h (by simp)
  have hcard : Fintype.card (𝒜 ⊕ Fin N × σ') ≤ L.N + L.U ^ 15 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hN, pow_succ]
    exact Nat.add_le_add w034648.card (Nat.mul_le_mul_left _ hσ')
  obtain ⟨w784553, w429795⟩ := w125512 hL hcard
  have w887369 := (w460165 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x w651147).1 L.S
    (by rintro (l | m); exacts [w034648.w641148 l, le_rfl])
  choose g hoff using w853555 hL w460165 w802614 z k Z V w651147 hσ' hk
  have hunit := (w869096 L.S).unit _ (L.J ^ 2) w557112 w342205
  have w926297 : L.S.w953472 (c * L.μ₁ + 2 * L.J ^ 2) fun P => w999350 P (w922755 (ι := Fin N) w w' k) ∧
      ∀ i, L.S.w557519 P (Sum.elim Z V) (w922755 w w' k) (w537248 a i) (g i • y) (c * L.ε)
        (100 * L.π - 2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
    refine (w869096 L.S).mono ((w869096 L.S).and w949169 hunit) le_rfl fun P hP ⟨hrep, hu⟩ =>
      ⟨w461932 P w w' k hrep.1 hu, fun i => ?_⟩
    exact w947827 w694869 w389050 hP w512847.1 V w w' k w441061 a y _ _ _ i (g i) hrep hu (hoff i)
  have w213810 : ∀ i, A.v011500 L.ρ (D + c * L.h) (g i • y) := fun i =>
    ⟨w712056.1.v481252 _, w352097.w028290 w712056.2.1 _, (A.w316874 _ w712056.1).trans_le w712056.2.2⟩
  have w559366 : Fintype.card (Fin N) * L.ρ ≤ L.S.w392597 := by
    rw [Fintype.card_fin, hN]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hL.w883062.1; omega)
      (by norm_num))) hL.low.1
  have w424931 : D + c * L.h + L.S.w894435 ≤ L.top := by
    have hc : (c : ℝ) ≤ L.U := by exact_mod_cast w034648.w361913
    have w315701 : 4 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 2 := by nlinarith
    have w769432 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hc hh
    have h2 : 2 * ((L.U : ℝ) + 1) * L.h ≤ (L.U : ℝ) ^ 4 * L.h :=
      mul_le_mul_of_nonneg_right (by linarith) hh
    have := w034648.ht
    rw [htop] at this ⊢
    nlinarith
  have w008460 : 0 ≤ L.top := by rw [htop]; positivity
  have w088767 : ∑ _i : Fin N, (D + c * L.h + L.S.w894435) ≤ L.S.w806956 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w751008]
    have w063747 : (L.U : ℝ) ^ 14 ≤ (L.U : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (L.U : ℝ) ^ 14 * (D + c * L.h + L.S.w894435) ≤ (L.U : ℝ) ^ 14 * L.top :=
          mul_le_mul_of_nonneg_left w424931 (by positivity)
      _ ≤ (L.U : ℝ) ^ 16 * L.top := mul_le_mul_of_nonneg_right w063747 w008460
      _ ≤ L.S.w806956 := hL.low.2.1
  obtain ⟨x, w026302, w515044⟩ := w105017 L.S (Sum.elim Z V) (w922755 w w' k) (w537248 a)
    (fun i => g i • y) L.ρ (fun _ => D + c * L.h) (fun _ => c * L.ε) _ _ w213810 w559366 w088767 w926297
  have hgd : w113447 L.S (∑ i : Fin N, w537248 a i) (w991223 (ι := Fin N) (N : ℝ≥0) a) ≤
      N * (L.ε / 5) := by
    have h := w577476 L.S w501723 N a L.U (by exact_mod_cast w034648.sum)
    have h0 : 0 ≤ w113447 L.S (∑ i : Fin N, w537248 a i) (w991223 (ι := Fin N) (N : ℝ≥0) a) :=
      Real.sqrt_nonneg _
    have h1 : (n : ℝ) * L.S.κ * (N * (L.U : ℝ) ^ 2) ≤ (N * (L.ε / 5)) ^ 2 := by
      have e : (N * (L.ε / 5)) ^ 2 = (L.U : ℝ) ^ 18 * (L.S.lam : ℝ) ^ 2 / 25 := by
        rw [w751008, mul_div_assoc', w325738]
        ring
      rw [e, w751008]
      have w283218 : (0 : ℝ) ≤ (L.U : ℝ) ^ 16 := by positivity
      have w383021 : (L.U : ℝ) ^ 17 ≤ (L.U : ℝ) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hκ w283218, sq_nonneg (L.S.lam : ℝ)]
    nlinarith [h.trans h1, mul_pos (show (0 : ℝ) < N by exact_mod_cast w595136)
      (show 0 < L.ε / 5 by linarith)]
  have w850081 : L.S.w710721 (Sum.elim Z V) (w922755 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q => a (.inl q.1, q.2)) x ((N : ℝ≥0) * (c * L.ε + L.S.v159054 + L.ε / 5))
      (90 * L.π) (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.w456622) := by
    refine (w869096 L.S).mono w515044 (by simp) fun P hP hrep => ?_
    have h := w033056 w694869 w875376 hP _ w w' k a x _ _ _ (90 * L.π) hrep hgd
      (by linarith [w429795, hL.w987722.1])
    refine w237746 w875376 h (le_of_eq ?_) le_rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_natCast]
    ring
  have hD : A.D x ≤ ((N : ℝ≥0) : ℝ) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    have h1 : A.D x ≤ ∑ _i : Fin N, (D + c * L.h + L.S.w894435) := w026302.2.2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [NNReal.coe_natCast]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    push_cast
    linarith
  have w949001 : L.S.w889322 (Sum.elim Z V) L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := w887369 P hP
    exact ⟨E, w875376 _ _ _ _ _ hE w784553⟩
  have hsum : ∑ q : σ × Fin n, (a (.inl q.1, q.2) : ℝ) ≤ L.U := by
    have := w034648.sum
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type] at this
    rw [Fintype.sum_prod_type]
    have h0 : 0 ≤ ∑ β : σ', ∑ j, (a (.inr β, j) : ℝ) := by positivity
    linarith
  obtain ⟨y', w126987, w396203⟩ := w674138 L hL (Sum.elim Z V) Z (fun v l => v (.inl l))
    (w922755 (ι := Fin N) w w' k ∘ Sum.inl) w (fun q => a (.inl q.1, q.2)) x 1 (N : ℝ≥0)
    (D + ((c + 1 : ℕ) : ℝ) * L.h) (c * L.ε + L.S.v159054 + L.ε / 5)
    (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.w456622) (by exact_mod_cast w595136) w026302.1 hD w850081 w949001 w651147.1
    ((w080701.w063112.w030168 fun ω ⟨α, h⟩ => h rfl).le.trans hL.w987722.1.le)
    (w359721 w w' k) w034648.card hsum
  have w032394 : c * L.ε + L.S.v159054 + L.ε / 5 + L.ε / 2 ≤ ((c + 1 : ℕ) : ℝ) * L.ε := by
    push_cast
    linarith
  have hm : c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.w456622 ≤ ((c + 1 : ℕ) : ℝ) * L.μ₁ := by
    rw [w751008]
    push_cast
    linarith
  exact ⟨y', w126987, (w869096 L.S).mono w396203 hm fun P _ h => w237746 w875376 h w032394 le_rfl⟩

end w439130.w906888.w682013.v992012
