module
public import P.M63347
import P.M84051
import P.M78494
import P.M94976

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w480668
open w075803 w903466

theorem w948958 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : w075803.v296260 n κ a = w075803.v296260 n 1 a * κ := by
  simp [w075803.v296260, Finset.sum_mul]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w883447 {ζ : w745122 W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : w216828 ζ κ κ₁ l) {E : σ → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    w225675 (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * v376252 σ n 1 x y * a y) * κ := by
  rw [← w903466.w206583, h.gram E a a hE, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [v376252]
  split_ifs <;> ring

theorem w389780 {ζ ζ' : w745122 W n} {κ κ' e δ r : ℝ} {α γ : σ} (w713276 : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (w305471 : ∀ E : σ → w131897 → ZMod (p ^ n), (w369767 fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → w131897 → ZMod (p ^ n), (w369767 fun ω α => E α ω) → w225675 (ζ E a) ≤ r)
    (h : w151421 ζ κ α γ a k e) :
    w151421 ζ' κ' α γ a k (e + (w075803.v296260 n 1 (fun j => a (α, j)) - w075803.v296260 n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have key := h E N β χ s hE hN hβ hs
  beta_reduce at key ⊢
  have w960514 : ∀ v, w369767 fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using w550942.w440379 hE w713276 isUnit_one (N v)
  have w845739 := w550942.w440379 hE w713276 hβ χ
  have hinj : Function.Injective fun v => w910115 (w342176 (N v)) := fun v w hvw => hN (by
    simpa [w910115, (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective.eq_iff] using hvw)
  set z := fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a
  set z' := fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a
  set y := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set y' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have hδ : 0 ≤ δ := dist_nonneg.trans (w305471 E hE)
  have w847700 : ∀ {x x' : W.M.F}, dist x' x ≤ δ → w903466.w225675 x ≤ r → w903466.w225675 x' ≤ r + δ := fun {x x'} hd hx =>
    show dist x' 0 ≤ r + δ from ((dist_triangle x' x 0).trans (add_le_add hd hx)).trans_eq (add_comm _ _)
  obtain ⟨hd, -⟩ := w603710 W.mass p hinj z z' (w910115 s)
  obtain ⟨-, hn⟩ := w603710 W.mass p hinj z' z (w910115 s)
  have hd' : dist (v568159 p (fun v => w910115 (w342176 (N v))) z (w910115 s)) (v568159 p (fun v => w910115 (w342176 (N v))) z' (w910115 s)) ≤ k * δ :=
    hd.trans ((Finset.sum_le_sum fun v _ => (dist_comm (z v) (z' v)).le.trans (w305471 _ (w960514 v))).trans_eq (by simp))
  have hn' : w903466.w225675 (v568159 p (fun v => w910115 (w342176 (N v))) z' (w910115 s)) ≤ k * (r + δ) :=
    hn.trans ((Finset.sum_le_sum fun v _ => w847700 (w305471 _ (w960514 v)) (size _ (w960514 v))).trans_eq (by simp [mul_add]))
  have q₁ := w903466.w097848 (v568159 p (fun v => w910115 (w342176 (N v))) z (w910115 s)) (v568159 p (fun v => w910115 (w342176 (N v))) z' (w910115 s)) y 0
  have q₂ := w903466.w097848 (v568159 p (fun v => w910115 (w342176 (N v))) z' (w910115 s)) 0 y y'
  simp only [w903466.w087532, w903466.w468558, sub_zero, add_zero] at q₁ q₂
  change _ ≤ _ * w903466.w225675 y at q₁
  change _ ≤ w903466.w225675 _ * _ at q₂
  have hy : w903466.w225675 y ≤ r := size _ w845739
  have w315725 : dist y y' ≤ δ := (dist_comm y y').le.trans (w305471 _ w845739)
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hr : 0 ≤ r := (w903466.w603083 _).trans hy
  have m₁ := mul_le_mul hd' hy (w903466.w603083 _) (mul_nonneg hk hδ)
  have m₂ := mul_le_mul hn' w315725 dist_nonneg (mul_nonneg hk (by linarith))
  have u := size E hE
  have u' := w847700 (w305471 E hE) u
  have w916375 : |w903466.w225675 (ζ' E a) - w903466.w225675 (ζ E a)| ≤ δ := (abs_dist_sub_le _ _ 0).trans (w305471 E hE)
  rw [abs_le] at w916375
  have sq : w903466.w225675 (ζ' E a) ^ 2 - w903466.w225675 (ζ E a) ^ 2 ≤ δ * (2 * r + δ) := by
    nlinarith [w903466.w603083 (ζ E a), w903466.w603083 (ζ' E a)]
  have w679804 := mul_le_mul_of_nonneg_left sq hk
  rw [w948958 n κ, w948958 n κ] at key
  rw [w948958 n κ', w948958 n κ']
  linarith

private theorem w279629 {ζ : w745122 W n} {κ : ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0} {k : ℕ} {e e' : ℝ}
    (h : w151421 ζ κ α γ a k e) (he : e ≤ e') : w151421 ζ κ α γ a k e' :=
  fun E N β χ s h₁ h₂ h₃ h₄ => le_trans (by linarith) (h E N β χ s h₁ h₂ h₃ h₄)
end Prime

variable {R : w913560} (S : v232698 R) {ζ : ∀ p : ℕ × Nat.Primes, w745122 (p := p.2) (S.A.res p.2) R.n}

abbrev w262819 (ζ : ∀ p : ℕ × Nat.Primes, w745122 (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.w113581, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → w131897 → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), w369767 (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem w161928 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.w113581,
    ∀ E : σ → w131897 → ZMod ((p.2 : ℕ) ^ R.n), (w369767 fun ω α => E α ω) → w225675 (S.ζ p E a) ≤ c * S.lam p.1 := by
  have hk : ∀ᶠ p in R.w113581, 0 < S.w374330 p.1 ∧ S.w374330 p.1 ≤ (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2 := by
    filter_upwards [(S.w590038.comp R.w150986).eventually (Ioo_mem_nhds S.w664480 (lt_add_one S.κ)),
      w024046.w885716 (S := S)] with p hp hl
    have e : S.w374330 p.1 = S.w374330 p.1 / (S.lam p.1 : ℝ) ^ 2 * (S.lam p.1 : ℝ) ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
    rw [e]
    exact ⟨mul_pos hp.1 (by positivity), mul_le_mul_of_nonneg_right hp.2.le (by positivity)⟩
  obtain ⟨G, hG⟩ : ∃ G, ∑ x, ∑ y, (a x : ℝ) * v376252 σ R.n 1 x y * a y = G := ⟨_, rfl⟩
  refine ⟨√(max G 0 * (S.κ + 1)), ?_⟩
  filter_upwards [S.w870895, hk, w024046.w885716 (S := S)] with p hz hkp hl E hE
  have hsq : w903466.w225675 (S.ζ p E a) ^ 2 ≤ max G 0 * (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2 := by
    rw [w883447 hz hE a, hG, mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left G 0) hkp.1.le).trans
      (mul_le_mul_of_nonneg_left hkp.2 (le_max_right G 0))
  calc w903466.w225675 (S.ζ p E a) = √(w903466.w225675 (S.ζ p E a) ^ 2) := (Real.sqrt_sq (w903466.w603083 _)).symm
    _ ≤ √(max G 0 * (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hl.le]

variable {S}

theorem w522722 {w374330 : ℕ → ℝ} (lim : Tendsto (fun i => w374330 i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (w305471 : w262819 S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (w713276 : α ≠ γ) (ha : w004246 (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.w113581, w151421 (ζ p) (w374330 p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := w161928 S a
  obtain ⟨w537118, hsa⟩ : ∃ w537118, ∑ q, (a q : ℝ) = w537118 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, (w075803.v296260 R.n 1 fun j => a (α, j)) - w075803.v296260 R.n 1 (fun j => a (γ, j)) = D :=
    ⟨_, rfl⟩
  have w051838 : 0 ≤ w537118 := hsa ▸ Finset.sum_nonneg fun q _ => (a q).2
  obtain ⟨M, hM⟩ : ∃ M, 2 * k * w537118 * (2 * |c| + w537118) + 1 = M := ⟨_, rfl⟩
  have M0 : 0 < M := hM ▸ by positivity
  obtain ⟨η, hη⟩ : ∃ η, min 1 (ε / (4 * M)) = η := ⟨_, rfl⟩
  have w512593 : 0 < η := hη ▸ lt_min one_pos (by positivity)
  have w305028 : η ≤ 1 := hη ▸ min_le_left _ _
  have w876256 : η * M ≤ ε / 4 := by
    have h := hη ▸ min_le_right 1 (ε / (4 * M))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hdiff := (((S.w590038.sub lim).const_mul D).comp R.w150986).eventually
    (gt_mem_nhds (show D * (S.κ - S.κ) < ε / 4 by rw [sub_self, mul_zero]; positivity))
  filter_upwards [S.w305037 α γ a k (ε / 2) w713276 ha (by positivity), w305471 η w512593, hc, w024046.w885716 (S := S),
    hdiff] with p hcb w752278 hcp hl hs
  have size : ∀ E : σ → w131897 → ZMod ((p.2 : ℕ) ^ R.n), (w369767 fun ω α => E α ω) →
      w903466.w225675 (S.ζ p E a) ≤ |c| * S.lam p.1 :=
    fun E hE => (hcp E hE).trans (mul_le_mul_of_nonneg_right (le_abs_self c) hl.le)
  refine w279629 (w389780 w713276 (fun E hE => w752278 E a hE) size hcb) ?_
  rw [hsa, hD]
  set l : ℝ := (S.lam p.1 : ℝ)
  have e₁ : D * (S.w374330 p.1 - w374330 p.1) = D * (S.w374330 p.1 / l ^ 2 - w374330 p.1 / l ^ 2) * l ^ 2 := by
    field_simp
  have m₁ : D * (S.w374330 p.1 - w374330 p.1) ≤ ε / 4 * l ^ 2 := e₁ ▸ mul_le_mul_of_nonneg_right hs.le (by positivity)
  have w450000 : (0 : ℝ) ≤ k := k.cast_nonneg
  have m₂ : 2 * k * w537118 * (2 * |c| + η * w537118) ≤ M := by
    have : η * w537118 ≤ w537118 := mul_le_of_le_one_left w051838 w305028
    have : 0 ≤ 2 * k * w537118 := by positivity
    nlinarith
  have m₃ : 2 * k * (η * w537118 * l * (2 * (|c| * l) + η * w537118 * l)) ≤ ε / 4 * l ^ 2 :=
    calc _ = η * (2 * k * w537118 * (2 * |c| + η * w537118)) * l ^ 2 := by ring
      _ ≤ η * M * l ^ 2 := by gcongr
      _ ≤ ε / 4 * l ^ 2 := by gcongr
  linarith

theorem w952466 (w305471 : w262819 S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → w131897 → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.w113581, w369767 fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.w113581]
      fun p => (S.lam p.1 : ℝ) := by
  refine IsLittleO.of_bound fun ⦃c⦄ hc => ?_
  filter_upwards [w305471 c hc, hE] with p hp w655835
  have h := hp (E p) (Pi.single ((), j) 1) w655835
  have one : ∑ q, ((Pi.single (M := fun _ => ℝ≥0) ((), j) 1 q : ℝ≥0) : ℝ) = 1 := by
    simp [Pi.single_apply, apply_ite (fun x : ℝ≥0 => (x : ℝ))]
  rw [one, mul_one] at h
  rwa [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem w021872 (w305471 : w262819 S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → w131897 → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.w113581, w369767 fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.w113581] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.w113581] fun p => (S.lam p.1 : ℝ) := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)).trans_isLittleO (red.add (w952466 w305471 hE j))
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  exact dist_triangle_right _ _ _

end w357961.w560388.w480668
