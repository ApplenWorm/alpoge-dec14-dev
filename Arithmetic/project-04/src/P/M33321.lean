import P.M55095

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.M
open Polynomial

section w738162
variable {E : Type} [Field E]

def v489398 (de : ℕ) (a : Fin (de + 1) → E) : MvPolynomial (Fin 2) E :=
  ∑ k : Fin (de + 1), MvPolynomial.C (a k) * MvPolynomial.X 0 ^ (k : ℕ) * MvPolynomial.X 1 ^ (de - k)

theorem w507728 (de : ℕ) (a : Fin (de + 1) → E) : (v489398 de a).IsHomogeneous de := by
  unfold v489398
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
  have hk := k.isLt
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (a k)).mul
    ((MvPolynomial.isHomogeneous_X E (0 : Fin 2)).pow (k : ℕ))).mul
    ((MvPolynomial.isHomogeneous_X E (1 : Fin 2)).pow (de - k))
  convert h using 1
  omega

theorem w077712 {A : Type} [CommRing A] [Algebra E A] (de : ℕ) (a : Fin (de + 1) → E)
    (v : Fin 2 → A) : MvPolynomial.aeval v (v489398 de a) =
      ∑ k : Fin (de + 1), algebraMap E A (a k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  simp [v489398, map_sum, mul_assoc]

theorem w004672 (de : ℕ) (a : Fin (de + 1) → E) (v : Fin 2 → E) :
    MvPolynomial.eval v (v489398 de a) = ∑ k : Fin (de + 1), a k * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  simp [v489398, map_sum, mul_assoc]

theorem w127447 {E' : Type} [Field E'] (s : E →+* E') (de : ℕ) (a : Fin (de + 1) → E) :
    MvPolynomial.map s (v489398 de a) = v489398 de (fun k => s (a k)) := by
  simp [v489398, map_sum]

theorem w246463 (de : ℕ) (μ : E) (a : Fin (de + 1) → E) :
    v489398 de (fun k => μ * a k) = MvPolynomial.C μ * v489398 de a := by
  simp only [v489398, Finset.mul_sum, MvPolynomial.C_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem w112293 (m0 : v568754.v132643) {K : Type} [Field K] [Infinite K] {de : ℕ} (g : w247009 K de) (i : Fin 2) :
    ![g.F, g.G] i = v489398 de (fun k => w029893 de ![g.F, g.G] (i, k)) := by
  obtain ⟨-, -, -, -, -, hact, -⟩ := m0 K de g
  apply MvPolynomial.funext
  intro v
  have e1 : MvPolynomial.eval v (![g.F, g.G] i) = g.v089970 v i := by fin_cases i <;> rfl
  rw [e1, hact v i, w004672]

def w455305 (de : ℕ) (a : Fin (de + 1) → E) : E[X] := ∑ k : Fin (de + 1), C (a k) * X ^ (k : ℕ)

theorem w602766 (de : ℕ) (a : Fin (de + 1) → E) (k : Fin (de + 1)) : (w455305 de a).coeff k = a k := by
  simp [w455305, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]

theorem w660664 (de : ℕ) (a : Fin (de + 1) → E) : (w455305 de a).natDegree ≤ de := by
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := k.isLt
  omega

theorem w934367 (de : ℕ) (a : Fin (de + 1) → E) (x : E) :
    (w455305 de a).eval x = ∑ k : Fin (de + 1), a k * x ^ (k : ℕ) := by
  simp [w455305, eval_finsetSum]

theorem w591386 (de : ℕ) (p : E[X]) (hp : p.natDegree ≤ de) : p = w455305 de (fun k => p.coeff k) := by
  ext n
  simp only [w455305, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hn : n ≤ de
  · rw [Finset.sum_eq_single ⟨n, by omega⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    have := b.isLt
    omega

def w897359 (de : ℕ) (c : Fin 2 × Fin (de + 1) → E) (v y : Fin 2 → E) : Prop :=
  (∑ k : Fin (de + 1), c (0, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * y 1 =
    (∑ k : Fin (de + 1), c (1, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * y 0

theorem w564411 (de : ℕ) (a : Fin (de + 1) → E) :
    ∑ k : Fin (de + 1), a k * ((1 : E) ^ (k : ℕ) * (0 : E) ^ (de - k)) = a (Fin.last de) := by
  rw [Finset.sum_eq_single (Fin.last de)]
  · simp
  · intro b _ hb
    have : (b : ℕ) < de := Fin.val_lt_last hb
    rw [zero_pow (by omega), mul_zero, mul_zero]
  · simp

theorem w113971 (de : ℕ) (a : Fin (de + 1) → E) (x : E) :
    ∑ k : Fin (de + 1), a k * (x ^ (k : ℕ) * (1 : E) ^ (de - k)) = (w455305 de a).eval x := by
  simp [w934367]

theorem v629579 (α β γ δ : E) (w : Fin 2 → E) (hw : w ≠ 0) (h1 : α * w 1 = β * w 0)
    (h2 : γ * w 1 = δ * w 0) : α * δ = β * γ := by
  have e1 : w 1 * (α * δ - β * γ) = 0 := by linear_combination δ * h1 - β * h2
  have e0 : w 0 * (α * δ - β * γ) = 0 := by linear_combination γ * h1 - α * h2
  by_contra w713276
  have hd : α * δ - β * γ ≠ 0 := sub_ne_zero.mpr w713276
  apply hw
  funext i
  fin_cases i
  · simpa using (mul_eq_zero.mp e0).resolve_right hd
  · simpa using (mul_eq_zero.mp e1).resolve_right hd

theorem w292865 (P Q p q : E[X]) (hcop : IsCoprime P Q) (hP : P ≠ 0) (hd : p.natDegree ≤ P.natDegree)
    (h : p * Q = q * P) : ∃ μ : E, p = C μ * P ∧ q = C μ * Q := by
  obtain ⟨r, hr⟩ : P ∣ p := hcop.dvd_of_dvd_mul_right ⟨q, by rw [h, mul_comm]⟩
  obtain ⟨μ, rfl⟩ : ∃ μ, r = C μ := by
    by_cases hr' : r = 0
    · exact ⟨0, by simp [hr']⟩
    · refine ⟨r.coeff 0, eq_C_of_natDegree_eq_zero ?_⟩
      have := natDegree_mul hP hr'
      rw [← hr] at this
      omega
  subst hr
  refine ⟨μ, mul_comm _ _, ?_⟩
  apply mul_right_cancel₀ hP
  rw [← h]
  ring

end w738162

theorem w897277 {E : Type} [Field E] (w : Fin 2 → E) (z : Option E) (h : v568754.w231031 w = z) :
    w 0 * w752720 z 1 = w 1 * w752720 z 0 := by
  unfold v568754.w231031 at h
  split_ifs at h with h1
  · subst h
    simp [w752720, h1]
  · subst h
    simp only [w752720, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, mul_one]
    field_simp

theorem w180395 {A B : Type} [Field A] [Field B] (s : A →+* B) (x : Option A) :
    w752720 (x.map s) = fun i => s (w752720 x i) := by
  cases x <;> funext i <;> fin_cases i <;> simp [w752720]

theorem w773350 {A : Type} [Field A] (x : Option A) : w752720 x ≠ 0 := by
  cases x with
  | none => intro h; simpa [w752720] using congrFun h 0
  | some a => intro h; simpa [w752720] using congrFun h 1

theorem w468716 (m0 : v568754.v132643) {K ι : Type} [Field K] {de : ℕ} (g : w247009 K de) (T : Finset ι)
    (p : ι → Option K) (hp : Function.Injective p) (w491099 : ι → Fin 2 → K) (hy0 : ∀ x ∈ T, w491099 x ≠ 0)
    (hT : 2 * de < T.card) (hg : ∀ x ∈ T, w897359 de (w029893 de ![g.F, g.G]) (w752720 (p x)) (w491099 x))
    (c : Fin 2 × Fin (de + 1) → K) (hc : ∀ x ∈ T, w897359 de c (w752720 (p x)) (w491099 x)) :
    ∃ μ : K, c = μ • w029893 de ![g.F, g.G] := by
  classical
  obtain ⟨w513159, w308868, hcop, htop, w639332, -⟩ := m0 K de g
  set w321856 := w029893 de ![g.F, g.G] with w144612
  set P := v568754.w255389 g.F
  set Q := v568754.w255389 g.G
  have hP : P = w455305 de (fun k => w321856 (0, k)) := by
    rw [w591386 de P w513159]; congr 1; funext k; exact (w639332 k).1.symm
  have hQ : Q = w455305 de (fun k => w321856 (1, k)) := by
    rw [w591386 de Q w308868]; congr 1; funext k; exact (w639332 k).2.symm
  set pc := w455305 de (fun k => c (0, k))
  set qc := w455305 de (fun k => c (1, k))
  set R := pc * Q - qc * P with hR
  have w914978 : R.natDegree ≤ 2 * de := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h1 : pc.natDegree ≤ de := w660664 de _
      exact natDegree_mul_le.trans (by omega)
    · have h1 : qc.natDegree ≤ de := w660664 de _
      exact natDegree_mul_le.trans (by omega)
  set w816339 : Finset K := (T.image p).eraseNone
  have hroots : ∀ a ∈ w816339, R.eval a = 0 := by
    intro a ha
    rw [Finset.mem_eraseNone, Finset.mem_image] at ha
    obtain ⟨x, hx, hpx⟩ := ha
    have h1 := hc x hx
    have h2 := hg x hx
    unfold w897359 at h1 h2
    rw [hpx] at h1 h2
    simp only [w752720, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
    rw [w113971, w113971] at h1 h2
    rw [← hP, ← hQ] at h2
    have := v629579 _ _ _ _ (w491099 x) (hy0 x hx) h1 h2
    simp only [hR, eval_sub, eval_mul]
    rw [this]; ring
  have w184270 : R = 0 := by
    by_cases hn : none ∈ T.image p
    · obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp hn
      have h1 := hc x hx
      have h2 := hg x hx
      unfold w897359 at h1 h2
      rw [hpx] at h1 h2
      simp only [w752720, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
      rw [w564411, w564411] at h1 h2
      have hx' := v629579 _ _ _ _ (w491099 x) (hy0 x hx) h1 h2
      have w058519 : R.coeff (2 * de) = 0 := by
        rw [hR, coeff_sub, two_mul,
          coeff_mul_add_eq_of_natDegree_le (w660664 de _) (by rw [hQ]; exact w660664 de _),
          coeff_mul_add_eq_of_natDegree_le (w660664 de _) (by rw [hP]; exact w660664 de _)]
        have e0 := w602766 de (fun k => c (0, k)) (Fin.last de)
        have e1 := w602766 de (fun k => c (1, k)) (Fin.last de)
        have e2 := w602766 de (fun k => w321856 (0, k)) (Fin.last de)
        have w694113 := w602766 de (fun k => w321856 (1, k)) (Fin.last de)
        simp only [Fin.val_last] at e0 e1 e2 w694113
        rw [hP, hQ, e0, e1, e2, w694113, hx']
        ring
      have hcard : 2 * de ≤ w816339.card := by
        rw [Finset.card_eraseNone_of_mem hn, Finset.card_image_of_injective _ hp]
        omega
      by_contra w221876
      have w713276 : R.natDegree ≠ 2 * de := fun h =>
        w221876 (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h]; exact w058519))
      exact w221876 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R w816339 hroots (by omega))
    · have hcard : T.card = w816339.card := by
        rw [Finset.card_eraseNone_of_not_mem hn, Finset.card_image_of_injective _ hp]
      exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R w816339 hroots (by omega)
  have heq : pc * Q = qc * P := sub_eq_zero.mp w184270
  obtain ⟨μ, hμ0, hμ1⟩ : ∃ μ : K, pc = C μ * P ∧ qc = C μ * Q := by
    rcases htop with h | h
    · have w773064 : P.natDegree = de := le_antisymm w513159 (le_natDegree_of_ne_zero h)
      have hP0 : P ≠ 0 := fun h' => h (by simp [h'])
      exact w292865 P Q pc qc hcop hP0 (by rw [w773064]; exact w660664 de _) heq
    · have w398051 : Q.natDegree = de := le_antisymm w308868 (le_natDegree_of_ne_zero h)
      have w307765 : Q ≠ 0 := fun h' => h (by simp [h'])
      obtain ⟨μ, h1, h2⟩ := w292865 Q P qc pc hcop.symm w307765 (by rw [w398051]; exact w660664 de _)
        heq.symm
      exact ⟨μ, h2, h1⟩
  refine ⟨μ, ?_⟩
  funext w919495
  obtain ⟨i, k⟩ := w919495
  fin_cases i
  · have := congrArg (fun p => p.coeff k) hμ0
    simp only [coeff_C_mul] at this
    rw [w602766, hP, w602766] at this
    simpa using this
  · have := congrArg (fun p => p.coeff k) hμ1
    simp only [coeff_C_mul] at this
    rw [w602766, hQ, w602766] at this
    simpa using this

theorem w644160 (m0 : v568754.v132643) : v568754.w839687 := by
  intro K' K _ _ _ _ s de g T hT w428092
  letI : Algebra K' K := s.toAlgebra
  obtain ⟨-, -, -, htop, w639332, hact, -, -, -⟩ := m0 K de g
  set w321856 := w029893 de ![g.F, g.G] with w144612
  have w185056 : ∀ x : Option K', ∃ y : Option K', x ∈ T → v568754.w373349 g (x.map s) = y.map s := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨y, hy⟩ := w428092 x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨none, fun h => absurd h hx⟩
  choose y hy using w185056
  have w197194 : ∀ x ∈ T, w897359 de w321856 (w752720 (x.map s)) (fun i => s (w752720 (y x) i)) := by
    intro x hx
    have h1 := w897277 (g.v089970 (w752720 (x.map s))) _ (hy x hx)
    rw [w180395 s (y x)] at h1
    unfold w897359
    rw [← hact (w752720 (x.map s)) 0, ← hact (w752720 (x.map s)) 1]
    exact h1
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, w321856 (i₀, Fin.last de) ≠ 0 := by
    rcases htop with h | h
    · exact ⟨0, by rw [(w639332 (Fin.last de)).1]; simpa [Fin.val_last] using h⟩
    · exact ⟨1, by rw [(w639332 (Fin.last de)).2]; simpa [Fin.val_last] using h⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K' K, φ (w321856 (i₀, Fin.last de)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hi₀ ((Module.forall_dual_apply_eq_zero_iff K' _).mp h)
  have key : ∀ (a : K) (b : K'), φ (a * s b) = φ a * b := fun a b => by
    have e : a * s b = b • a := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [e, map_smul, smul_eq_mul, mul_comm]
  have w362322 : ∀ (i : Fin 2) (v : Fin 2 → K') (z : K'),
      φ ((∑ k : Fin (de + 1), w321856 (i, k) * (s (v 0) ^ (k : ℕ) * s (v 1) ^ (de - k))) * s z) =
        (∑ k : Fin (de + 1), φ (w321856 (i, k)) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * z := by
    intro i v z
    rw [Finset.sum_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, ← map_pow, ← map_mul, mul_assoc, ← map_mul, key]
    ring
  have w663786 : ∀ x ∈ T, w897359 de (fun w919495 => φ (w321856 w919495)) (w752720 x) (w752720 (y x)) := by
    intro x hx
    have h := congrArg φ (w197194 x hx)
    unfold w897359 at h ⊢
    rw [w180395] at h
    rw [w362322, w362322] at h
    exact h
  have w671154 : ∀ x ∈ T, w897359 de (fun w919495 => s (φ (w321856 w919495))) (w752720 (x.map s))
      (fun i => s (w752720 (y x) i)) := by
    intro x hx
    have h := congrArg s (w663786 x hx)
    unfold w897359 at h ⊢
    rw [w180395]
    simpa only [map_mul, map_sum, map_pow] using h
  have hy0 : ∀ x ∈ T, (fun i => s (w752720 (y x) i)) ≠ 0 := by
    intro x _
    rw [← w180395]
    exact w773350 _
  obtain ⟨μ, w549592⟩ := w468716 m0 g T (fun x => x.map s) (Option.map_injective s.injective)
    (fun x i => s (w752720 (y x) i)) hy0 (by omega) w197194 _ w671154
  have hμ : μ ≠ 0 := by
    rintro rfl
    have h := congrFun w549592 (i₀, Fin.last de)
    simp only [zero_smul, Pi.zero_apply] at h
    exact hφ ((map_eq_zero_iff s s.injective).mp h)
  have hcomp : ∀ i : Fin 2, (fun k => s (φ (w321856 (i, k)))) = fun k => μ * w321856 (i, k) := fun i =>
    funext fun k => by simpa using congrFun w549592 (i, k)
  have hF : g.F = v489398 de (fun k => w321856 (0, k)) := w112293 m0 g 0
  have hG : g.G = v489398 de (fun k => w321856 (1, k)) := w112293 m0 g 1
  refine ⟨⟨v489398 de (fun k => φ (w321856 (0, k))), v489398 de (fun k => φ (w321856 (1, k))), w507728 _ _,
    w507728 _ _, ?_⟩, μ⁻¹, inv_ne_zero hμ, ?_, ?_⟩
  · intro v w573381
    by_contra hcon
    push Not at hcon
    let ψ : AlgebraicClosure K' →ₐ[K'] AlgebraicClosure K := IsAlgClosed.lift
    have w107972 : ∀ i : Fin 2, ψ (MvPolynomial.aeval v (v489398 de (fun k => φ (w321856 (i, k))))) =
        algebraMap K (AlgebraicClosure K) μ *
          MvPolynomial.aeval (fun j => ψ (v j)) (v489398 de (fun k => w321856 (i, k))) := by
      intro i
      rw [w077712, w077712, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K' K (AlgebraicClosure K)]
      have h : s (φ (w321856 (i, k))) = μ * w321856 (i, k) := congrFun (hcomp i) k
      rw [show algebraMap K' K (φ (w321856 (i, k))) = s (φ (w321856 (i, k))) from rfl, h, map_mul]
      ring
    have hv' : (fun j => ψ (v j)) ≠ 0 := by
      intro h
      apply w573381
      funext j
      have := congrFun h j
      simpa using this
    have hμ' : algebraMap K (AlgebraicClosure K) μ ≠ 0 := (_root_.map_ne_zero _).mpr hμ
    rcases g.w458269 _ hv' with h | h
    · apply h
      have := w107972 0
      rw [hcon.1, map_zero] at this
      rw [hF]
      exact (mul_eq_zero.mp this.symm).resolve_left hμ'
    · apply h
      have := w107972 1
      rw [hcon.2, map_zero] at this
      rw [hG]
      exact (mul_eq_zero.mp this.symm).resolve_left hμ'
  · show g.F = MvPolynomial.C μ⁻¹ * MvPolynomial.map s (v489398 de (fun k => φ (w321856 (0, k))))
    rw [w127447, hcomp 0, w246463, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hμ,
      MvPolynomial.C_1, one_mul]
    exact hF
  · show g.G = MvPolynomial.C μ⁻¹ * MvPolynomial.map s (v489398 de (fun k => φ (w321856 (1, k))))
    rw [w127447, hcomp 1, w246463, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hμ,
      MvPolynomial.C_1, one_mul]
    exact hG

end w018216.M
