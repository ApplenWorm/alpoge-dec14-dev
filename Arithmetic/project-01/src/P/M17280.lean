import P.M20993

set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185

open w189363

namespace w442963

variable {S S₀ S₁ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀]
  [InnerProductSpace ℂ S₀] [NormedAddCommGroup S₁] [InnerProductSpace ℂ S₁]

theorem w130041 (f : S₀ →L[ℂ] S₁) (g : S →L[ℂ] S₀) (u : Completion S) :
    (f ∘L g).completion u = f.completion (g.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (f ∘L g).completion.continuous (f.completion.continuous.comp g.completion.continuous)
  | ih a => simp

theorem w123485 (f g : S →L[ℂ] S) (u : Completion S) : (f * g).completion u = f.completion (g.completion u) :=
  w130041 f g u

theorem w223749 (f : S₀ →L[ℂ] S) (g : S →L[ℂ] S₀) (h : ∀ u, f (g u) = u) (u : Completion S) :
    f.completion (g.completion u) = u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (f.completion.continuous.comp g.completion.continuous) continuous_id
  | ih a => simp [h]

theorem w865931 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y : S →L[ℂ] S) (u : Completion S₀) :
    (v978183 e e' y).completion u = e.completion (y.completion (e'.completion u)) := by
  unfold v978183
  rw [w130041, w130041]

theorem w045160 (x x' : S →L[ℂ] S) (h : v393366 (v676901 x) (v676901 x')) (u v : Completion S) :
    ⟪x.completion u, v⟫_ℂ = ⟪u, x'.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (x.completion.continuous.comp continuous_fst) continuous_snd)
      (Continuous.inner (𝕜 := ℂ) continuous_fst (x'.completion.continuous.comp continuous_snd))
  | ih a b => simpa using h a b

variable {P : w189363 S} {P₀ : w189363 S₀} {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S}

theorem w240900 (hI : P.v991277 P₀ e e') (u v : Completion S) :
    ⟪e.completion u, P₀.σ.completion (e.completion v)⟫_ℂ = ⟪u, P.σ.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (e.completion.continuous.comp continuous_fst)
        (P₀.σ.completion.continuous.comp (e.completion.continuous.comp continuous_snd)))
      (Continuous.inner (𝕜 := ℂ) continuous_fst (P.σ.completion.continuous.comp continuous_snd))
  | ih a b => simpa [w189363.Q] using hI.Q a b

theorem w485366 (hI : P.v991277 P₀ e e') : P₀.v991277 P e' e where
  n_eq := hI.n_eq.symm
  left := hI.right
  right := hI.left
  d u := by
    have := congrArg e' (hI.d (e' u))
    rw [hI.left, hI.right] at this
    exact this.symm
  h u := by
    have := congrArg e' (hI.h (e' u))
    rw [hI.left, hI.right] at this
    exact this.symm
  Q u v := by rw [← hI.Q, hI.right, hI.right]

theorem w680208 {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} (f g : S →L[ℂ] S₀) (h : ∀ s, f (X s) = X₀ (g s))
    {u a : Completion S} (hl : w977758 X u a) : w977758 X₀ (g.completion u) (f.completion a) := by
  obtain ⟨s, h1, h2⟩ := hl
  refine ⟨fun j => g (s j), ?_, ?_⟩
  · refine ((g.completion.continuous.tendsto u).comp h1).congr fun j => ?_
    simp
  · refine ((f.completion.continuous.tendsto a).comp h2).congr fun j => ?_
    simp [h]

theorem w079322 {X : Module.End ℂ S} {u a : Completion S} (hl : w977758 X u a) : w977758 X (-u) (-a) := by
  obtain ⟨s, h1, h2⟩ := hl
  refine ⟨fun j => -s j, h1.neg.congr fun j => ?_, h2.neg.congr fun j => ?_⟩
  · rw [Completion.coe_neg]
  · rw [map_neg, Completion.coe_neg]

theorem w515763 {X : Module.End ℂ S} {u a w : Completion S} (hl : w977758 X u a) (hw : w280460 X w) : ⟪a, w⟫_ℂ = 0 := by
  obtain ⟨s, -, h2⟩ := hl
  have h3 : Tendsto (fun j => ⟪((X (s j) : S) : Completion S), w⟫_ℂ) atTop (𝓝 ⟪a, w⟫_ℂ) :=
    h2.inner tendsto_const_nhds
  have h4 : (fun j => ⟪((X (s j) : S) : Completion S), w⟫_ℂ) = fun _ => 0 := funext fun j => hw (s j)
  rw [h4] at h3
  exact tendsto_nhds_unique h3 tendsto_const_nhds

theorem w207164 (hd : P.d = P.v809484 + P.w199037) {u : Completion S} (h : P.v668392 u) : w977758 P.d u 0 := by
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨s, h1, ?_⟩
  have h3 := (h2 P.v809484 (by simp)).add (h2 P.w199037 (by simp))
  have h4 := ((Completion.continuous_coe S).tendsto _).comp h3
  rw [add_zero, Completion.coe_zero] at h4
  refine h4.congr fun j => ?_
  rw [hd]
  rfl

theorem w275017 (hσ : v393366 (v676901 P.σ) (v676901 P.σ)) (s : S) (u : Completion S) :
    ⟪((P.d' s : S) : Completion S), u⟫_ℂ = -⟪((P.d (P.σ s) : S) : Completion S), P.σ.completion u⟫_ℂ := by
  have : P.d' s = -(P.σ (P.d (P.σ s))) := by simp [w189363.d']
  rw [this, Completion.coe_neg, inner_neg_left, ← w045160 _ _ hσ, ContinuousLinearMap.completion_apply_coe]

def w419095 {r : ℕ} (b : Fin r → Completion S) (β : Fin r → ℂ) : Completion S := ∑ i, β i • b i

variable {r r₀ r₁ : ℕ}

theorem w998262 (b : Fin r → Completion S) (u v : Completion S) : co b (u - v) = co b u - co b v := by
  funext i
  simp [co, inner_sub_right]

theorem w674635 (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) (f : S →L[ℂ] S₀) (β : Fin r → ℂ) :
    co b₀ (f.completion (w419095 b β)) = w127261 b₀ b f *ᵥ β := by
  funext i
  show ⟪b₀ i, f.completion (∑ l, β l • b l)⟫_ℂ = ∑ l, ⟪b₀ i, f.completion (b l)⟫_ℂ * β l
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

theorem w278474 (b : Fin r → Completion S) (β : Fin r → ℂ) (w : Completion S) :
    ⟪w419095 b β, w⟫_ℂ = ∑ l, star (β l) * co b w l := by
  unfold w419095
  rw [sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left]
  rfl

theorem w599500 (b : Fin r → Completion S) (x : S →L[ℂ] S) (A B : Matrix (Fin r) (Fin r₀) ℂ) (i j : Fin r₀) :
    (Aᴴ * w718061 b x * B) i j = ⟪w419095 b fun l => A l i, x.completion (w419095 b fun l => B l j)⟫_ℂ := by
  rw [w278474, w674635, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => rfl

structure w767388 (P : w189363 S) (b : Fin r → Completion S) : Prop where
  w537118 : v393366 (v676901 P.σ) (v676901 P.σ)
  sq : P.σ * P.σ = 1
  fr : P.w012146 b
  solve : ∀ a ∈ P.w712746ᗮ, w280460 P.d' a → ∃ u, w977758 P.d u a
  w598952 : ∀ u, co b u = 0 → u ∈ P.w712746ᗮ

variable {b : Fin r → Completion S} {b₀ : Fin r₀ → Completion S₀}

theorem v392561 (hK : w085210) (hSo : w115054) (hM : w990077) (hP : P.w652286) (hb : P.w012146 b) : w767388 P b := by
  obtain ⟨-, -, -, h4, h5, -⟩ := hK S P hP.1
  obtain ⟨-, -, -, -, -, -, -, w376869, -⟩ := hM S P hP r b hb
  refine ⟨h4, h5, hb, fun a ha hp => ?_, fun u hu => (w376869 u).2.2.1 hu⟩
  obtain ⟨u, -, hu⟩ := hSo S P hP a ha (P.d, P.d') (by simp) hp
  exact ⟨u, hu⟩

theorem w767388.w739853 (G : w767388 P b) (u : Completion S) : w280460 P.d' u ↔ w280460 P.d (P.σ.completion u) := by
  constructor
  · intro h s
    have h1 := h (P.σ s)
    have h2 : P.σ (P.σ s) = s := congrArg (fun f : S →L[ℂ] S => f s) G.sq
    rw [w275017 G.w537118, h2, neg_eq_zero] at h1
    exact h1
  · intro h s
    rw [w275017 G.w537118, h (P.σ s), neg_zero]

theorem w767388.w751669 (G : w767388 P b) (i : Fin r) : b i ∈ P.w712746 := by
  rw [← G.fr.2]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem w767388.w629810 (G : w767388 P b) (β : Fin r → ℂ) : w419095 b β ∈ P.w712746 :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (G.w751669 i)

theorem w767388.w829199 (G : w767388 P b) (β : Fin r → ℂ) : co b (w419095 b β) = β :=
  funext fun i => G.fr.1.inner_right_fintype β i

theorem w767388.split (G : w767388 P b) {z : Completion S} (hz : w280460 P.d' z) : ∃ u, w977758 P.d u (z - w419095 b (co b z)) := by
  refine G.solve _ (G.w598952 _ ?_) fun s => ?_
  · rw [w998262, G.w829199, sub_self]
  · rw [inner_sub_right, hz s, (G.w629810 _).2 s, sub_zero]

theorem w767388.w684834 (G : w767388 P b) {u a : Completion S} (hl : w977758 P.d u a) : co b a = 0 :=
  funext fun i => inner_eq_zero_symm.1 (w515763 hl (G.w751669 i).1)

theorem v233583 (G : w767388 P b) (G₀ : w767388 P₀ b₀) (f g : S →L[ℂ] S₀) (h : ∀ s, f (P.d s) = P₀.d (g s))
    {z : Completion S} (hz : w280460 P.d' z) : co b₀ (f.completion z) = w127261 b₀ b f *ᵥ co b z := by
  obtain ⟨u, hu⟩ := G.split hz
  have := G₀.w684834 (w680208 f g h hu)
  rwa [map_sub, w998262, w674635, sub_eq_zero] at this

theorem v112887 (G : w767388 P b) (G₀ : w767388 P₀ b₀) (f g : S →L[ℂ] S₀) (h : ∀ s, f (P.d s) = P₀.d (g s))
    (b₁ : Fin r₁ → Completion S₁) (x : S₁ →L[ℂ] S) (hx : ∀ j, w280460 P.d' (x.completion (b₁ j))) :
    w127261 b₀ b f * w127261 b b₁ x = w127261 b₀ b₁ (f ∘L x) := by
  ext i j
  have h1 := congrFun (v233583 G G₀ f g h (hx j)) i
  rw [← w130041] at h1
  exact h1.symm

theorem w565002 (G : w767388 P b) (G₀ : w767388 P₀ b₀) (hI : P.v991277 P₀ e e') {z : Completion S} (hz : w280460 P.d' z) :
    w280460 P₀.d' (e.completion z) := by
  rw [G₀.w739853]
  intro s
  have h1 : ((P₀.d s : S₀) : Completion S₀) = e.completion ((P.d (e' s) : S) : Completion S) := by
    rw [ContinuousLinearMap.completion_apply_coe, hI.d, hI.right]
  rw [h1, w240900 hI]
  exact (G.w739853 z).1 hz _

theorem v376252 (G : w767388 P b) (G₀ : w767388 P₀ b₀) (hI : P.v991277 P₀ e e') :
    (w127261 b b₀ e')ᴴ * w718061 b P.σ * w127261 b b₀ e' = w718061 b₀ P₀.σ := by
  ext i j
  have hz : ∀ j, w280460 P.d' (e'.completion (b₀ j)) := fun j => w565002 G₀ G (w485366 hI) (G₀.w751669 j).2
  obtain ⟨u1, h1⟩ := G.split (hz i)
  obtain ⟨w780697, h2⟩ := G.split (hz j)
  have a1 := w515763 h1 ((G.w739853 _).1 (G.w629810 (co b (e'.completion (b₀ j)))).2)
  have a2 := inner_eq_zero_symm.1 (w515763 h2 ((G.w739853 _).1 (hz i)))
  have w560602 := w240900 (w485366 hI) (b₀ i) (b₀ j)
  rw [w045160 _ _ G.w537118, map_sub, inner_sub_right] at a2
  rw [inner_sub_left] at a1
  rw [w599500]
  show ⟪w419095 b (co b (e'.completion (b₀ i))), P.σ.completion (w419095 b (co b (e'.completion (b₀ j))))⟫_ℂ =
    ⟪b₀ i, P₀.σ.completion (b₀ j)⟫_ℂ
  linear_combination w560602 - a1 - a2

theorem lam (hS : w805717) (U : Matrix (Fin r₀) (Fin r) ℂ) (U' : Matrix (Fin r) (Fin r₀) ℂ) (hU : U' * U = 1)
    (L Λ h : Matrix (Fin r) (Fin r) ℂ) (L₀ Λ₀ h₀ : Matrix (Fin r₀) (Fin r₀) ℂ) (s : w880977 L Λ h) (s₀ : w880977 L₀ Λ₀ h₀)
    (hL : U * L * U' = L₀) (hh : U * h * U' = h₀) : U * Λ * U' = Λ₀ := by
  have cm : ∀ x y : Matrix (Fin r) (Fin r) ℂ, U * x * U' * (U * y * U') = U * (x * y) * U' := fun x y => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U' U, hU, Matrix.one_mul]
  have w059037 : ∀ x y : Matrix (Fin r) (Fin r) ℂ,
      U * x * U' * (U * y * U') - U * y * U' * (U * x * U') = U * (x * y - y * x) * U' := fun x y => by
    rw [cm, cm, Matrix.mul_sub, Matrix.sub_mul]
  have h1 := w059037 L Λ
  have h2 := w059037 h Λ
  have e1 : L * Λ - Λ * L = h := s.w921594
  have e2 : h * Λ - Λ * h = (-2 : ℂ) • Λ := s.hΛ
  have w572186 : L₀ * Λ₀ - Λ₀ * L₀ = h₀ := s₀.w921594
  have w922199 : h₀ * Λ₀ - Λ₀ * h₀ = (-2 : ℂ) • Λ₀ := s₀.hΛ
  rw [hL, e1, hh] at h1
  rw [hh, e2, Matrix.mul_smul, Matrix.smul_mul] at h2
  generalize U * Λ * U' = Y at h1 h2 ⊢
  refine sub_eq_zero.1 (hS _ L₀ Λ₀ h₀ (Y - Λ₀) 1 s₀ ?_ ?_)
  · show L₀ * (Y - Λ₀) = (Y - Λ₀) * L₀
    rw [Matrix.mul_sub, Matrix.sub_mul, ← sub_eq_zero]
    have : L₀ * Y - L₀ * Λ₀ - (Y * L₀ - Λ₀ * L₀) = (L₀ * Y - Y * L₀) - (L₀ * Λ₀ - Λ₀ * L₀) := by abel
    rw [this, h1, w572186, sub_self]
  · show h₀ * (Y - Λ₀) - (Y - Λ₀) * h₀ = (-(((1 : ℕ) : ℂ) + 1)) • (Y - Λ₀)
    have c : (-(((1 : ℕ) : ℂ) + 1)) = -2 := by norm_num
    rw [c, Matrix.mul_sub, Matrix.sub_mul, smul_sub, ← h2, ← w922199]
    abel

end w442963

open w442963 in
theorem w283018 : w805717 → w085210 → v190684 → w115054 → w990077 → v652689 := by
  intro hS hK hSt hSo hM S _ _ P S₀ _ _ P₀ e e' r r₀ b b₀ hP hP₀ hI hb hb₀
  have G := v392561 hK hSo hM hP hb
  have G₀ := v392561 hK hSo hM hP₀ hb₀
  obtain ⟨-, hd, -, -, -, w634888, w820797, -⟩ := hK S P hP.1
  obtain ⟨-, m1, w795919, -, -, -, w295212, -⟩ := hM S P hP r b hb
  obtain ⟨-, w062286, -, -, -, -, w651970, -, -, w210857, -⟩ := hM S₀ P₀ hP₀ r₀ b₀ hb₀
  obtain ⟨st, keep⟩ := hSt S P hP
  have hz : ∀ j, w280460 P.d' (e'.completion (b₀ j)) := fun j => w565002 G₀ G (w485366 hI) (G₀.w751669 j).2
  have hz₀ : ∀ j, w280460 P₀.d' (e.completion (b j)) := fun j => w565002 G G₀ hI (G.w751669 j).2
  have w492985 : w127261 b₀ b e * w127261 b b₀ e' = 1 := by
    have h1 : e ∘L e' = 1 := ContinuousLinearMap.ext hI.right
    rw [v112887 G G₀ e e hI.d b₀ e' hz, h1]
    exact w062286
  have w832642 : w127261 b b₀ e' * w127261 b₀ b e = 1 := by
    have h1 : e' ∘L e = 1 := ContinuousLinearMap.ext hI.left
    rw [v112887 G₀ G e' e' (w485366 hI).d b e hz₀, h1]
    exact m1
  have hr : ∀ j, rep b₀ b e e' j = e.completion (w419095 b fun l => w127261 b b₀ e' l j) := fun _ => rfl
  have w391106 : ∀ y ∈ P.v784864, ∀ y' : S →L[ℂ] S, (∀ s, y (P.d s) = P.d (y' s)) →
      w127261 b₀ b e * w718061 b y * w127261 b b₀ e' = w718061 b₀ (v978183 e e' y) := by
    intro y hy y' h
    have h1 : w127261 b₀ b e * w718061 b y = w127261 b₀ b (e ∘L y) :=
      v112887 G G₀ e e hI.d b y fun j => (keep y hy _ (G.w751669 j)).2
    rw [h1]
    exact v112887 G G₀ (e ∘L y) (e ∘L y') (fun s => by simp [h, hI.d]) b₀ e' hz
  refine ⟨?_, w492985, w832642, v376252 G G₀ hI, fun s hs => ?_, fun y i j => ?_, fun j => ⟨?_, fun y hy => ?_⟩, fun hN => ?_⟩
  · have t := Matrix.trace_mul_comm (w127261 b₀ b e) (w127261 b b₀ e')
    rw [w492985, w832642, Matrix.trace_one, Matrix.trace_one] at t
    simpa using t.symm
  · have hp : w280460 P.d' (s : Completion S) := (G.w739853 _).2 fun t => by
      rw [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe]
      have := hP.1.w821576 t s
      rw [hs] at this
      simpa [w189363.Q] using this
    have := v233583 G G₀ e e hI.d hp
    rwa [ContinuousLinearMap.completion_apply_coe] at this
  · have h1 : w718061 b₀ P₀.σ * (w127261 b₀ b e * w718061 b y * w127261 b b₀ e') =
        (w127261 b b₀ e')ᴴ * w718061 b (P.σ * y) * w127261 b b₀ e' := by
      rw [← v376252 G G₀ hI, ((w795919 _ w634888).1 y).1]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (w127261 b b₀ e') (w127261 b₀ b e), w832642, Matrix.one_mul]
    rw [h1, w599500, w123485, w123485, w865931, hr i, hr j, w223749 e' e hI.left, w240900 hI]
  · obtain ⟨u, hu⟩ := G.split (hz j)
    have := w680208 e e hI.d (w079322 hu)
    rw [neg_sub, map_sub, w223749 e e' hI.right] at this
    exact ⟨_, this⟩
  · rw [w865931, hr j, w223749 e' e hI.left]
    have := w680208 e e hI.d (w207164 hd ((st _).1.1 (keep y hy _ (G.w629810 fun l => w127261 b b₀ e' l j))))
    rwa [map_zero] at this
  · have hL : w127261 b₀ b e * w718061 b P.L * w127261 b b₀ e' = w718061 b₀ P₀.L := by
      rw [w391106 P.L (Algebra.subset_adjoin (by simp)) P.L fun s => LinearMap.congr_fun hP.1.w449706.eq s]
      have := (w210857 P₀.d (by simp)).2.1 _ hN
      rwa [map_sub, sub_eq_zero] at this
    have hh : w127261 b₀ b e * w718061 b P.h * w127261 b b₀ e' = w718061 b₀ P₀.h := by
      have h0 : v676901 P.h * P.d - P.d * v676901 P.h = (1 : ℂ) • P.d := hP.1.hd
      have h2 : v978183 e e' P.h = P₀.h := ContinuousLinearMap.ext fun u => by
        show e (P.h (e' u)) = P₀.h u
        rw [hI.h, hI.right]
      rw [w391106 P.h w820797 (P.h + 1) fun s => ?_, h2]
      have h1 : P.h (P.d s) - P.d (P.h s) = (1 : ℂ) • P.d s := LinearMap.congr_fun h0 s
      rw [one_smul, sub_eq_iff_eq_add] at h1
      show P.h (P.d s) = P.d (P.h s + s)
      rw [map_add, h1, add_comm]
    exact ⟨hL, lam hS _ _ w832642 _ _ _ _ _ _ w295212 w651970 hL hh⟩

end w675311.w776185
