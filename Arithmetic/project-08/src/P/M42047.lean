module
public import P.M53530

@[expose] public section

namespace w387988.w321873

open Real UpperHalfPlane Matrix
open scoped MatrixGroups

theorem w089645 : ∀ (n : ℕ) (f : Fin n → ℤ → ℂ), (∀ i, Summable fun m => ‖f i m‖) →
    Summable (fun v : Fin n → ℤ => ‖∏ i, f i (v i)‖) ∧
      ∏ i, ∑' m, f i m = ∑' v : Fin n → ℤ, ∏ i, f i (v i)
  | 0, f, _ => by
    refine ⟨Summable.of_finite, ?_⟩
    simp [tsum_fintype]
  | n + 1, f, hf => by
    obtain ⟨h1, h2⟩ := w089645 n (fun i => f i.succ) (fun i => hf i.succ)
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
    have key : ∀ q : ℤ × (Fin n → ℤ), ∏ i, f i (e q i) = f 0 q.1 * ∏ i : Fin n, f i.succ (q.2 i) := by
      intro q
      simp [e, Fin.prod_univ_succ, Fin.consEquiv]
    refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      have hs := summable_mul_of_summable_norm (f := fun m => ‖f 0 m‖)
        (g := fun w : Fin n → ℤ => ‖∏ i : Fin n, f i.succ (w i)‖) (by simpa using hf 0) (by simpa using h1)
      refine hs.congr fun q => ?_
      simp only [Function.comp_apply, key, norm_mul]
    · rw [Fin.prod_univ_succ, h2, tsum_mul_tsum_of_summable_norm (hf 0) h1, ← e.tsum_eq]
      exact tsum_congr fun q => (key q).symm

theorem w460795 (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    Summable fun m : ℤ => ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set s : ℝ := (24 * p)⁻¹
  have hs : 0 < s := by positivity
  have w588651 : 0 < ((s : ℂ) * τ).im := by
    rw [Complex.im_ofReal_mul]; exact mul_pos hs τ.im_pos
  have h := summable_norm_iff.2 ((summable_jacobiTheta₂_term_iff 0 ((s : ℂ) * τ)).2 w588651)
  refine h.congr fun m => ?_
  simp only [jacobiTheta₂_term, s]
  congr 2
  push_cast
  field_simp
  ring

noncomputable def w034309 (κ : (Fin 3 → ℤ) → ℤ) (c : Fin 3 → ZMod 48) : ℤ :=
  κ fun i => ((c i).val : ℤ)

theorem w503672 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : w787283 n κ) (v : Fin 3 → ℤ) :
    w034309 κ (fun i => (v i : ZMod 48)) = κ v := by
  unfold w034309
  have h : (fun i => (((v i : ZMod 48)).val : ℤ)) = v + 24 • (fun i => -2 * (v i / 48)) := by
    funext i
    simp only [ZMod.val_intCast, Pi.add_apply, Pi.smul_apply]
    rw [Int.emod_def]
    push_cast
    ring
  rw [h, hκ.2.1]

theorem w016604 {p : ℕ} [Fact p.Prime] {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : w787283 n κ) (τ : ℍ) (x : Fin 3 → ZMod p) :
    w453003 κ τ x = ∑ c : Fin 3 → ZMod 48, (w034309 κ c : ℂ) * ∏ i, w558251 (c i) τ (x i) := by
  set e : ℤ → ℂ := fun m => Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))
  set F : (Fin 3 → ZMod 48) → Fin 3 → ℤ → ℂ := fun c i m =>
    if (m : ZMod 48) = c i ∧ (m : ZMod p) = x i then e m else 0
  have hF : ∀ c i, Summable fun m => ‖F c i m‖ := by
    intro c i
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (w460795 p τ)
    simp only [F]
    split_ifs <;> simp [e]
  have w728137 : ∀ c, ∏ i, w558251 (c i) τ (x i) = ∑' v : Fin 3 → ℤ, ∏ i, F c i (v i) :=
    fun c => (w089645 3 (F c) (hF c)).2
  have hsum : ∀ c, Summable fun v : Fin 3 → ℤ => (w034309 κ c : ℂ) * ∏ i, F c i (v i) :=
    fun c => ((w089645 3 (F c) (hF c)).1.of_norm).mul_left _
  simp_rw [w728137, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun c _ => hsum c)]
  unfold w453003
  refine tsum_congr fun v => ?_
  have w500537 : ∀ c : Fin 3 → ZMod 48, ∏ i, F c i (v i) =
      if (fun i => (v i : ZMod 48)) = c ∧ (fun i => (v i : ZMod p)) = x then
        Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0 := by
    intro c
    simp only [F]
    rw [Finset.prod_ite_zero]
    have hiff : (∀ i ∈ Finset.univ, (v i : ZMod 48) = c i ∧ (v i : ZMod p) = x i) ↔
        (fun i => (v i : ZMod 48)) = c ∧ (fun i => (v i : ZMod p)) = x := by
      simp only [Finset.mem_univ, true_implies, funext_iff, forall_and]
    by_cases h1 : ∀ i ∈ Finset.univ, (v i : ZMod 48) = c i ∧ (v i : ZMod p) = x i
    · rw [if_pos h1, if_pos (hiff.1 h1)]
      simp only [e, Fin.prod_univ_three, dotProduct, Fin.sum_univ_three, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · rw [if_neg h1, if_neg fun h => h1 (hiff.2 h)]
  simp_rw [w500537]
  by_cases hx : (fun i => (v i : ZMod p)) = x
  · simp only [hx, and_true, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [w503672 hκ]
  · simp [hx]

def v137121 {α : Type} [Fintype α] (f g : α → ℂ) : ℂ := ∑ x, f x * (starRingEnd ℂ) (g x)

noncomputable def w760462 {α : Type} [Fintype α] (f : α → ℂ) : ℝ := √(∑ x, ‖f x‖ ^ 2)

theorem w118010 {α : Type} [Fintype α] (f g : α → ℂ) : ‖v137121 f g‖ ≤ w760462 f * w760462 g := by
  unfold v137121 w760462
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem w206583 {α : Type} [Fintype α] (f : α → ℂ) : v137121 f f = ((w760462 f ^ 2 : ℝ) : ℂ) := by
  unfold v137121 w760462
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  push_cast
  exact Finset.sum_congr rfl fun x _ => Complex.mul_conj' (f x)

theorem w214100 {p : ℕ} (f h : Fin 3 → ZMod p → ℂ) [NeZero p] :
    v137121 (fun x : Fin 3 → ZMod p => ∏ i, f i (x i)) (fun x => ∏ i, h i (x i)) =
      ∏ i, v137121 (f i) (h i) := by
  unfold v137121
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_prod, ← Finset.prod_mul_distrib]

theorem w285556 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (g : SL(2, ZMod p)) (f : Fin 3 → ZMod p → ℂ) (x : Fin 3 → ZMod p) :
    w849359 ρ g (fun y => ∏ i, f i (y i)) x = ∏ i, (ρ g *ᵥ f i) (x i) := by
  simp only [w849359, mulVec, dotProduct]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]

theorem w105753 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (g : SL(2, ZMod p)) {ι : Type} (s : Finset ι) (a : ι → ℂ) (φ : ι → (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) :
    w849359 ρ g (fun y => ∑ j ∈ s, a j * φ j y) x = ∑ j ∈ s, a j * w849359 ρ g (φ j) x := by
  simp only [w849359, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring

theorem w974835 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (φ : (Fin 3 → ZMod p) → ℂ) : w849359 ρ 1 φ = φ := by
  funext x
  have h : ∀ y : Fin 3 → ZMod p, ∏ i, (ρ 1) (x i) (y i) = if x = y then 1 else 0 := by
    intro y
    simp only [map_one, one_apply]
    rw [Finset.prod_ite_zero]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy]
      simpa using Function.ne_iff.mp hxy
  simp only [w849359, h, ite_mul, one_mul, zero_mul]
  simp

theorem w701488 {p : ℕ} [Fact p.Prime] {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : w787283 n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) :
    v137121 (w849359 ρ g (w453003 κ τ)) (w453003 κ τ) =
      ∑ c : Fin 3 → ZMod 48, ∑ c' : Fin 3 → ZMod 48, (w034309 κ c : ℂ) * (w034309 κ c' : ℂ) *
        ∏ i, v137121 (ρ g *ᵥ w558251 (c i) τ) (w558251 (c' i) τ) := by
  have hθ : w453003 κ τ =
      fun y => ∑ c : Fin 3 → ZMod 48, (w034309 κ c : ℂ) * ∏ i, w558251 (c i) τ (y i) :=
    funext (w016604 (p := p) hκ τ)
  have hM : w849359 ρ g (w453003 κ τ) = fun x => ∑ c : Fin 3 → ZMod 48,
      (w034309 κ c : ℂ) * ∏ i, (ρ g *ᵥ w558251 (c i) τ) (x i) := by
    funext x
    have h := w105753 ρ g Finset.univ (fun c => (w034309 κ c : ℂ))
      (fun c y => ∏ i, w558251 (c i) τ (y i)) x
    rw [hθ, h]
    simp only [w285556]
  rw [hM, hθ]
  unfold v137121
  simp only [map_sum, map_mul, map_intCast]
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  have h := w214100 (fun i => ρ g *ᵥ w558251 (c i) τ) (fun i => w558251 (c' i) τ)
  unfold v137121 at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem w979850 {p : ℕ} [Fact p.Prime] (t : ZMod p) : ‖w341795 t‖ = 1 := by
  simp [w341795, ZMod.stdAddChar_apply]

theorem w620799 {p : ℕ} [Fact p.Prime] {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : w106290 ρ) (g : SL(2, ZMod p)) (x : ZMod p) : ∑ y, ‖ρ g x y‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (hρ.1 g) x) x
  rw [mul_apply, one_apply_eq] at h
  have h' : ((∑ y, ‖ρ g x y‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_apply, ← starRingEnd_apply, Complex.mul_conj']
  exact_mod_cast h'

theorem w373595 {p : ℕ} [Fact p.Prime] {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hρ : w106290 ρ) (g : SL(2, ZMod p)) (hg : g 1 0 ≠ 0) (u u' : ZMod p → ℂ) :
    ‖v137121 (ρ g *ᵥ u) u'‖ * √p ≤ (∑ x, ‖u x‖) * ∑ x, ‖u' x‖ := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have hnorm : ∀ x y, ‖ρ g x y‖ = ‖C‖ := fun x y => by rw [hC, norm_mul, w979850, mul_one]
  have w222260 : ‖C‖ * √p = 1 := by
    have h := w620799 hρ g 0
    simp only [hnorm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h
    have h0 : 0 ≤ ‖C‖ * √p := by positivity
    have h1 : (‖C‖ * √p) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; linarith
    exact (pow_left_inj₀ h0 zero_le_one two_ne_zero).1 h1
  have w573381 : ∀ x, ‖(ρ g *ᵥ u) x‖ ≤ ‖C‖ * ∑ y, ‖u y‖ := by
    intro x
    simp only [mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => by rw [norm_mul, hnorm]
  have hs : ‖v137121 (ρ g *ᵥ u) u'‖ ≤ ‖C‖ * (∑ x, ‖u x‖) * ∑ x, ‖u' x‖ := by
    unfold v137121
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_conj]
    calc ∑ x, ‖(ρ g *ᵥ u) x‖ * ‖u' x‖ ≤ ∑ x, (‖C‖ * ∑ y, ‖u y‖) * ‖u' x‖ :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (w573381 x) (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]
  calc ‖v137121 (ρ g *ᵥ u) u'‖ * √p ≤ ‖C‖ * (∑ x, ‖u x‖) * (∑ x, ‖u' x‖) * √p :=
        mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = (‖C‖ * √p) * ((∑ x, ‖u x‖) * ∑ x, ‖u' x‖) := by ring
    _ = _ := by rw [w222260, one_mul]

theorem w463296 {α : Type} [Fintype α] (u : α → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : (∑ x, ‖u x‖) ^ 2 ≤ K * ∑ x, ‖u x‖ ^ 2) : ∑ x, ‖u x‖ ≤ √K * w760462 u := by
  unfold w760462
  rw [← Real.sqrt_mul hK]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

theorem w742062 {p : ℕ} [Fact p.Prime]
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : w106290 ρ) (g : SL(2, ZMod p))
    (hg : g 1 0 = 0) : ∃ C : ℂ, ‖C‖ = 1 ∧ ∀ (u : ZMod p → ℂ) (x : ZMod p),
      (ρ g *ᵥ u) x = C * w341795 (g 0 0 * g 0 1 * x ^ 2) * u (g 0 0 * x) := by
  obtain ⟨C, -, hC⟩ := hρ.2.2.2 g hg
  refine ⟨C, ?_, fun u x => ?_⟩
  · have h := w620799 hρ g 0
    simp only [hC] at h
    rw [Finset.sum_eq_single (g 0 0 * 0)] at h
    · simp only [if_true, norm_mul, w979850, mul_one] at h
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [h, one_pow])
    · intro b _ hb
      rw [mul_zero] at hb
      simp [hb]
    · simp
  · simp [mulVec, dotProduct, hC, mul_assoc]

theorem w610486 {p : ℕ} [Fact p.Prime]
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : w106290 ρ) (g : SL(2, ZMod p))
    (hg : g 1 0 = 0) (u u' : ZMod p → ℂ) :
    ‖v137121 (ρ g *ᵥ u) u'‖ ≤ ∑ x, ‖u (g 0 0 * x)‖ * ‖u' x‖ := by
  obtain ⟨C, w821773, hC⟩ := w742062 hρ g hg
  unfold v137121
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [norm_mul, Complex.norm_conj, hC, norm_mul, norm_mul, w821773, w979850, one_mul, one_mul]

theorem w532262 {p : ℕ} [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) (u u' : ZMod p → ℂ) :
    ∑ x, ‖u (a * x)‖ * ‖u' x‖ ≤ w760462 u * w760462 u' := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
  unfold w760462
  congr 2
  exact Fintype.sum_bijective (a * ·) (mulLeft_bijective₀ a ha) _ _ fun x => rfl

theorem w418339 {p : ℕ} (hp : 3 ≤ p) : (1 : SL(2, ZMod p)) ≠ -1 := by
  intro h
  have h' := congrArg (fun g : SL(2, ZMod p) => g 0 0) h
  simp only [SpecialLinearGroup.coe_one, SpecialLinearGroup.coe_neg, neg_apply, one_apply_eq] at h'
  have : Fact (2 < p) := ⟨by omega⟩
  exact ZMod.neg_one_ne_one h'.symm

end w387988.w321873
