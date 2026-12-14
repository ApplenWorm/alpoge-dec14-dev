import P.M64289

set_option autoImplicit false
noncomputable section
namespace w228282.v542856
open Matrix Complex w810138 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M k : ℕ} {μ : w599178 r ℚ} {f : w300491 (g + r) → ℂ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}

theorem w203803 {κ : Type} {x y : κ → ℂ} (h : w478944 x y) : w478944 y x :=
  let ⟨s, a, b⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [b, inv_smul_smul₀ a]⟩
theorem w864450 {κ : Type} {x y z : κ → ℂ} (h : w478944 x y) (h' : w478944 y z) : w478944 x z :=
  let ⟨s, a, b⟩ := h; let ⟨t, c, d⟩ := h'; ⟨t * s, mul_ne_zero c a, by rw [d, b, mul_smul]⟩
theorem v405338.w860305 (H : v405338) {γ : w467740 (g + r)} {T : w300491 (g + r)} (a : w419489 γ) (t : T ∈ w982834 g r) :
    v089970 γ.1 (v089970 γ⁻¹.1 T) = T ∧ v089970 γ⁻¹.1 (v089970 γ.1 T) = T :=
  ⟨by rw [← H.w939312 (w419489.v308409 a) a t, mul_inv_cancel, w047994.v834731 H.w079641],
    by rw [← H.w939312 a (w419489.v308409 a) t, inv_mul_cancel, w047994.v834731 H.w079641]⟩
def v062926 (H : v405338) {κ : Type} (θ : w300491 (g + r) → κ → ℂ) : Subgroup (w467740 (g + r)) where
  carrier := {γ | w419489 γ ∧ ∀ T ∈ w982834 g r, w478944 (θ T) (θ (v089970 γ.1 T))}
  one_mem' := ⟨w419489.v122109, fun T _ => by rw [w047994.v834731 H.w079641]; exact w906773 _⟩
  mul_mem' := fun a b => ⟨w419489.mul a.1 b.1, fun T t => by
    rw [H.w939312 b.1 a.1 t]; exact w864450 (b.2 T t) (a.2 _ (H.w688049 b.1 t))⟩
  inv_mem' := fun a => ⟨w419489.v308409 a.1, fun T t => w203803 (by
    have := a.2 _ (H.w688049 (w419489.v308409 a.1) t); rwa [(H.w860305 a.1 t).1] at this)⟩
theorem w884984 {G : Type} [Group G] {Γ Γ₁ : Subgroup G} {S : Set G} (f : S.Finite) (h : ∀ γ ∈ Γ, ∃ δ ∈ S, δ⁻¹ * γ ∈ Γ₁) :
    ∃ S : Set G, S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧ γ'⁻¹ * γ ∈ Γ₁ := by
  have : ∀ δ : G, ∃ γ' ∈ Γ, ∀ γ ∈ Γ, δ⁻¹ * γ ∈ Γ₁ → δ⁻¹ * γ' ∈ Γ₁ := fun δ => by
    by_cases e : ∃ γ ∈ Γ, δ⁻¹ * γ ∈ Γ₁
    · exact e.imp fun _ a => ⟨a.1, fun _ _ _ => a.2⟩
    · exact ⟨1, Γ.one_mem, fun γ a b => absurd ⟨γ, a, b⟩ e⟩
  choose u a b using this
  refine ⟨_, f.image u, fun γ m => ?_⟩
  obtain ⟨δ, x, y⟩ := h γ m
  exact ⟨_, ⟨δ, x, rfl⟩, a δ, by simpa [mul_assoc] using Γ₁.mul_mem (Γ₁.inv_mem (b δ γ m y)) y⟩

def w814908 (g : ℕ) (t : ℚ) (i : Fin (g + r)) : ℂ := Sum.elim (fun _ => 1) (fun _ => (t : ℂ)) (finSumFinEquiv.symm i)
def v081207 (t : ℚ) (T : w300491 (g + r)) : w300491 (g + r) := Matrix.of fun i j => w814908 g t i * w814908 g t j * T i j
theorem w466020 {m n : Type} (t : ℝ) (A : Matrix m n ℝ) : v708981 (t • A) = (t : ℂ) • v708981 A := by ext i j; simp [v708981]
theorem w088065 {m n : Type} (t : ℚ) (A : Matrix m n ℚ) : w343542 (t • A) = (t : ℝ) • w343542 A := by ext i j; simp [w343542]
theorem w163957 (t : ℚ) (τ : w300491 g) (v : w772616 g r ℝ) (s : w300491 r) :
    v081207 t (v749107 τ v s) = v749107 τ ((t : ℝ) • v) (((t * t : ℚ) : ℂ) • s) := by
  have e : ((t : ℝ) • v).toRows₂ = (t : ℝ) • v.toRows₂ := rfl
  simp only [v749107, e, w466020, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [v081207, w814908, Matrix.of_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp
  ring
theorem w985158 {t u : ℚ} (h : t * u = 1) (T : w300491 (g + r)) : v081207 t (v081207 u T) = T := by
  have : ∀ i : Fin (g + r), w814908 g t i * w814908 g u i = 1 := fun i => by
    unfold w814908; rcases finSumFinEquiv.symm i with i | i <;> simp [← Rat.cast_mul, h]
  ext i j
  simp only [v081207, Matrix.of_apply]
  linear_combination (w814908 g t j * w814908 g u j * T i j) * this i + T i j * this j
theorem w835018 (t : ℚ) (μ : w599178 r ℚ) (S : w300491 r) : w532367 μ ((t : ℂ) • S) = w532367 (t • μ) S := by
  have : (t • μ).map (Rat.cast : ℚ → ℂ) = (t : ℂ) • μ.map Rat.cast := by ext i j; simp
  rw [w532367, w532367, this, Matrix.mul_smul, Matrix.smul_mul]
theorem v405338.w772522 (H : v405338) (t : ℚ) {T : w300491 (g + r)} (h : T ∈ w982834 g r) : v081207 t T ∈ w982834 g r ∧ v918804 (v081207 t T) = v918804 T ∧
    w833695 (v081207 t T) = ((t * t : ℚ) : ℂ) • w833695 T ∧ v081207 t T = pull (t • 1) T ∧
    ∀ S, v081207 t (T + v394629 g S) = v081207 t T + v394629 g (((t * t : ℚ) : ℂ) • S) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  have w087246 : v708981 (w343542 (1 : w599178 r ℚ)) = 1 ∧ w343542 (1 : w599178 r ℚ) = 1 := by simp [v708981, w343542]
  rw [pull, w163957, H.w405555 hτ v hs, H.w760713 hτ v hs, H.w335392 hτ v hs]
  refine ⟨H.v509008 hτ _ (hs.smul _), H.w405555 hτ _ (hs.smul _), H.w335392 hτ _ (hs.smul _), ?_, fun S => ?_⟩
  · rw [w088065, w466020, w087246.1, w087246.2]; simp [smul_smul]
  · rw [← H.w931863 hτ v hs, w163957, smul_add, H.w931863 hτ _ (hs.smul _)]
theorem w371044.v081207 (H : v405338) (t : ℚ) (h : w371044 M k μ f) : w371044 M k ((t * t) • μ) fun T => f (v081207 t T) := by
  obtain ⟨C, p, b⟩ := h.w236842
  refine ⟨h.w499379.comp (f := fun (T : Fin (g + r) → Fin (g + r) → ℂ) i j => w814908 g t i * w814908 g t j * T i j)
    (by fun_prop) fun T a => (H.w772522 t a).1, fun T a S s => ?_, C, p, fun T a => ?_⟩
  · rw [(H.w772522 t a).2.2.2.2, h.idx _ (H.w772522 t a).1 _ (s.smul _), w835018]
  · have := b _ (H.w772522 t a).1
    rwa [(H.w772522 t a).2.1, (H.w772522 t a).2.2.1, w835018] at this
theorem v405338.w958305 (H : v405338) (t : ℚ) {γ : w467740 (g + r)} {γ₀ b c} (d : w070497 γ γ₀ b c) {τ : w300491 g} (hτ : τ ∈ w499241 g)
    (v : w772616 g r ℝ) {s : w300491 r} (hs : s.IsSymm) : v081207 t (v089970 γ.1 (v749107 τ v s)) = v749107 (v089970 γ₀.1 τ)
      (toR (v886128 γ₀.1) * ((t : ℝ) • v) + w343542 (t • w519884 b))
      (((t * t : ℚ) : ℂ) • s + v708981 (v156606 (v886128 γ₀.1) (t • w519884 b) ((t * t) • c) ((t : ℝ) • v))) := by
  rw [H.w672237 hτ v hs d, w163957, smul_add, smul_add, w088065, Matrix.mul_smul, ← ofReal_ratCast (t * t), ← w466020]
  congr 3
  simp only [v156606, w601501, w088065, Matrix.mul_smul, Matrix.smul_mul, transpose_smul, Rat.cast_mul]
  module
theorem w258664 {m n : Type} (N : ℕ) (b : Matrix m n ℤ) : w519884 ((N : ℤ) • b) = (N : ℚ) • w519884 b := by
  ext i j; simp only [w519884, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
theorem v405338.v796793 (H : v405338) {N : ℕ} (w314287 : 0 < N) {γ δ : w467740 (g + r)} {γ₀ b c} (d : w070497 δ γ₀ b c)
    (e : w070497 γ γ₀ ((N : ℤ) • b) (((N : ℚ) * N) • c)) {T : w300491 (g + r)} (h : T ∈ w982834 g r) :
    v081207 (N : ℚ)⁻¹ (v089970 γ.1 T) = v089970 δ.1 (v081207 (N : ℚ)⁻¹ T) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  rw [H.w958305 _ e hτ v hs, w163957, H.w672237 hτ _ (hs.smul _) d, w258664, inv_smul_smul₀ n, ← mul_inv,
    inv_smul_smul₀ (mul_ne_zero n n)]
theorem w443571 (N : ℕ) (b : w772616 g r ℤ) (c : w599178 r ℚ) : ((N : ℚ) * N) • c - (2 : ℚ)⁻¹ • ((w519884 ((N : ℤ) • b))ᵀ * J (Fin g) ℚ *
    w519884 ((N : ℤ) • b)) = ((N : ℚ) * N) • (c - (2 : ℚ)⁻¹ • ((w519884 b)ᵀ * J (Fin g) ℚ * w519884 b)) := by
  simp only [w258664, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]; module
theorem v405338.lift (H : v405338) (N : ℕ) {δ : w467740 (g + r)} {γ₀ b c} (d : w070497 δ γ₀ b c) :
    ∃ γ, w070497 γ γ₀ ((N : ℤ) • b) (((N : ℚ) * N) • c) ∧ (w217070 N γ₀.1 1 → w217070 N γ.1 1) := by
  obtain ⟨γ, e⟩ := H.w758238 γ₀ ((N : ℤ) • b) (d.w419095.smul ((N : ℚ) * N)) fun i j =>
    ⟨N * N * δ.1 (w694113 g r (.inr (.inl i))) (w694113 g r (.inr (.inr j))), by
      rw [w443571, Matrix.smul_apply, d.v926915, smul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast]⟩
  refine ⟨γ, e, fun h i j => ?_⟩
  obtain ⟨i, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨j, rfl⟩ := (w694113 g r).surjective j
  have a : ((γ.1 (w694113 g r i) (w694113 g r j) : ℤ) : ℚ) = _ := congrFun (congrFun e.eq _) _
  have b' : ((δ.1 (w694113 g r i) (w694113 g r j) : ℤ) : ℚ) = _ := congrFun (congrFun d.eq _) _
  rw [v453658, w443571, w258664, transpose_smul, Matrix.smul_mul, Matrix.smul_mul] at a
  rw [v453658] at b'
  simp only [w683382, reindex_apply, submatrix_apply, Equiv.symm_apply_apply] at a b'
  have k : ∀ n : ℤ, ((γ.1 (w694113 g r i) (w694113 g r j) : ℤ) : ℚ) = (if i = j then 1 else 0) + N * n →
      (N : ℤ) ∣ (γ.1 - 1) (w694113 g r i) (w694113 g r j) := fun n hn => ⟨n, Int.cast_injective (α := ℚ) (by
    simp [Matrix.one_apply, hn])⟩
  rcases i with i | i | i <;> rcases j with j | j | j
  · obtain ⟨n, hn⟩ := h i j
    refine k n (a.trans ?_)
    have := congrArg (Int.cast : ℤ → ℚ) hn
    simpa [v886128, Matrix.one_apply, sub_eq_iff_eq_add'] using this
  · exact k 0 (by simpa using a)
  · exact k (δ.1 (w694113 g r (.inl i)) (w694113 g r (.inr (.inr j)))) (by rw [b']; simpa using a)
  · exact k (δ.1 (w694113 g r (.inr (.inl i))) (w694113 g r (.inl j))) (by rw [b']; simpa using a)
  · exact k 0 (by simpa [Matrix.one_apply] using a)
  · exact k (N * δ.1 (w694113 g r (.inr (.inl i))) (w694113 g r (.inr (.inr j)))) (by rw [Int.cast_mul, b', a]; simp [mul_assoc])
  · exact k 0 (by simpa using a)
  · exact k 0 (by simpa using a)
  · exact k 0 (by simpa [Matrix.one_apply] using a)
theorem v405338.drop (H : v405338) {N : ℕ} (w314287 : 0 < N) {γ : w467740 (g + r)} (p : w419489 γ) (h : w217070 (N * N) γ.1 1) :
    ∃ δ, w419489 δ ∧ ∀ T ∈ w982834 g r, v081207 (N : ℚ)⁻¹ (v089970 γ.1 T) = v089970 δ.1 (v081207 (N : ℚ)⁻¹ T) := by
  obtain ⟨γ₀, b, c, d⟩ := H.v989340 p
  have n : (N : ℚ) * N ≠ 0 := by positivity
  have k : ∀ i j, i ≠ j → ((N * N : ℕ) : ℤ) ∣ γ.1 (w694113 g r i) (w694113 g r j) := fun i j e => by
    simpa [Matrix.one_apply, e] using h (w694113 g r i) (w694113 g r j)
  choose b' hb using fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro N rfl)).trans (k (.inl i) (.inr (.inr j)) (by simp))
  obtain rfl : b = (N : ℤ) • Matrix.of b' := by ext i j; rw [d.hb, hb]; rfl
  obtain ⟨c, rfl⟩ : ∃ c', c = ((N : ℚ) * N) • c' := ⟨_, (smul_inv_smul₀ n c).symm⟩
  obtain ⟨δ, e⟩ := H.w758238 γ₀ (Matrix.of b') (c := c) (inv_smul_smul₀ n c ▸ d.w419095.smul ((N : ℚ) * N)⁻¹) fun i j => by
    obtain ⟨m, hm⟩ := k (.inr (.inl i)) (.inr (.inr j)) (by simp)
    have := d.v926915 i j
    rw [w443571, hm, Matrix.smul_apply, smul_eq_mul] at this
    exact ⟨m, mul_left_cancel₀ n (by rw [this]; push_cast; rfl)⟩
  exact ⟨δ, e.w462907, fun T t => H.v796793 w314287 e d t⟩

def v407895 (x y : w613553 g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
theorem w846634 (x y : w613553 g → ℝ) : v407895 x y = ∑ j, (x (.inr j) * y (.inl j) - x (.inl j) * y (.inr j)) := by
  simp [v407895, J, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, Finset.sum_sub_distrib]
  ring
theorem w010805 (x y : w613553 g → ℝ) : v407895 y x = -v407895 x y := by
  rw [w846634, w846634, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
theorem w230130 (τ : w300491 g) (y : w613553 g → ℝ) (m : w613553 g → ℤ) : w309952 τ (y + fun i => (m i : ℝ)) =
    ex ((v407895 (fun i => m i) y + ∑ j, (m (.inl j) : ℂ) * m (.inr j)) / 2) * w309952 τ y := by
  unfold w309952
  rw [← tsum_mul_left, ← (Equiv.addRight fun j => m (.inr j)).tsum_eq]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((Equiv.addRight (fun j => m (.inr j)) n j : ℤ) : ℂ) + -((y (.inr j) + m (.inr j) : ℝ) : ℂ)) =
      fun j => (n j : ℂ) + -(y (.inr j) : ℂ) := by
    funext j; simp
  simp only [Pi.add_apply]
  rw [e, ← w047994.w958366, ← mul_one (ex (_ + (_ - _))), ← w047994.w158689 (∑ j, n j * m (.inl j)), ← w047994.w958366, w846634]
  congr 1
  generalize (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) = q
  push_cast
  simp only [dotProduct, Finset.sum_div, add_div]
  rw [add_sub_assoc, add_sub_assoc, add_left_comm, add_assoc (q / 2)]
  congr 1
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem w285835 (hM : 0 < M) (w : w613553 g → ℤ) (x : w529675 g M) : ∃ (x' : w529675 g M) (ζ : ℂ), ∀ (τ : w300491 g) y,
    v892529 M τ (y + fun i => (w i : ℝ) / M) x * ex (-(v407895 (fun i => (w i : ℝ) / M) y : ℂ) / 2) = ζ * v892529 M τ y x' := by
  have a : ∀ i, 0 ≤ ((x i : ℕ) + w i) % M := fun i => Int.emod_nonneg _ (by omega)
  have b : ∀ i, ((x i : ℕ) + w i) % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
  let x' : w529675 g M := fun i => ⟨(((x i : ℕ) + w i) % M).toNat, by have := a i; have := b i; omega⟩
  obtain ⟨l, e⟩ : ∃ l : w613553 g → ℤ, (fun i => (w i : ℝ) / M) = (fun i => ((x' i : ℕ) : ℝ) / M) +
      (fun i => (l i : ℝ)) - fun i => ((x i : ℕ) : ℝ) / M := by
    refine ⟨fun i => ((x i : ℕ) + w i) / M, funext fun i => ?_⟩
    have m0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e := congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv ((x i : ℕ) + w i) M)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at e
    simp only [Pi.sub_apply, Pi.add_apply, x']
    rw [← Int.cast_natCast (_ % (M : ℤ)).toNat, Int.toNat_of_nonneg (a i)]
    field_simp; linarith
  rw [e]
  unfold v892529 v269580
  generalize (fun i => ((x i : ℕ) : ℝ) / M) = p
  refine ⟨x', ?_⟩
  generalize (fun i => ((x' i : ℕ) : ℝ) / M) = q
  refine ⟨ex ((v407895 (fun i => l i) q - v407895 p (q + (fun i => (l i : ℝ)) - p) + ∑ j, (l (.inl j) : ℂ) * l (.inr j)) / 2),
    fun τ y => ?_⟩
  rw [show p + (y + (q + (fun i => (l i : ℝ)) - p)) = q + y + fun i => (l i : ℝ) by abel, w230130, ← mul_assoc,
    ← mul_assoc, mul_right_comm, ← w047994.w958366, ← w047994.w958366, ← w047994.w958366]
  congr 2
  simp only [v407895, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
  push_cast; ring
theorem w731670 (o : w570889 r) (β v : w772616 g r ℝ) : w532367 (v665522 o) (v708981 ((2 : ℝ)⁻¹ • w601501 β v)) =
    ex (-(v407895 (β *ᵥ fun j => v821038 o j) (v *ᵥ fun j => v821038 o j) : ℂ) / 2) := by
  have a : ∀ A : w599178 r ℝ, (fun j => (v821038 o j : ℂ)) ⬝ᵥ v708981 A *ᵥ (fun j => (v821038 o j : ℂ)) =
      ((fun j => (v821038 o j : ℝ)) ⬝ᵥ A *ᵥ (fun j => (v821038 o j : ℝ)) : ℝ) := fun A => by
    simp [v708981, dotProduct, Matrix.mulVec]
  have b : ∀ (p q : w772616 g r ℝ) (m : Fin r → ℝ), m ⬝ᵥ (qᵀ * J (Fin g) ℝ * p) *ᵥ m = v407895 (q *ᵥ m) (p *ᵥ m) := fun p q m => by
    rw [v407895, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [w220157, a, w601501, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, b, b, w010805]
  congr 2; simp; ring

end w228282.v542856
