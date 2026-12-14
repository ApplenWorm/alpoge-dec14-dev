import P.M20993
import P.M30275
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open w341306 w341306.w776185
namespace w675311.w776185
open w189363
namespace w959108
variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] {P : w189363 S} {P₀ : w189363 S₀}

theorem w098071 (P : w189363 S) : P.N ∈ P.v784864 := Algebra.subset_adjoin (.inl rfl)

theorem v054060 (h : P.w921563) (u a z c : Completion S) (h1 : w977758 P.d u a) (h2 : w977758 P.d z c) : ⟪a, P.σ.completion z⟫_ℂ = -⟪u, P.σ.completion c⟫_ℂ :=
  h1.elim fun _ p => h2.elim fun _ q => w775305 P.σ P.d h.w821576 p.1 p.2 q.1 q.2

theorem w133764 {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (h : P.v991277 P₀ e e') {y y' : S →L[ℂ] S} (a : ∀ u w, P.Q (y u) w = P.Q u (y' w)) (u w : S₀) :
    ⟪v978183 e e' y u, P₀.σ w⟫_ℂ = ⟪u, P₀.σ (v978183 e e' y' w)⟫_ℂ := by
  have p := h.Q (y (e' u)) (e' w)
  have q := h.Q (e' u) (y' (e' w))
  rw [h.right] at p q
  exact p.trans ((a _ _).trans q.symm)

theorem w414135 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) {y : S →L[ℂ] S} {C a : ℝ} (h : ‖y‖ ≤ C * a) : ‖v978183 e e' y‖ ≤ ‖e‖ * C * ‖e'‖ * a :=
  (e.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left ((y.opNorm_comp_le e').trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))

theorem w061318 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y y' : S →L[ℂ] S) : v978183 e e' (y + y') = v978183 e e' y + v978183 e e' y' :=
  ContinuousLinearMap.ext fun u => map_add e (y (e' u)) (y' (e' u))

theorem v122109 (w492569 : w085210) (w222759 : w990077) (h : P.w652286) {r : ℕ} {b : Fin r → Completion S} (f : P.w012146 b) :
    w718061 b P.T = w718061 b P.N + I • (w718061 b P.L - w718061 b P.Λ) ∧ star (w718061 b P.T) = w718061 b P.T ∧ w718061 b P.σ = (w718061 b P.σ)ᴴ ∧ w718061 b P.σ * w718061 b P.σ = 1 ∧
    Commute (w718061 b P.N) (w718061 b P.L - w718061 b P.Λ) ∧ (∀ y c, w654877 P.N y c → w718061 b P.N * w718061 b y - w718061 b y * w718061 b P.N = c • w718061 b y) ∧
    (∀ y y' : S →L[ℂ] S, (∀ u w, P.Q (y u) w = P.Q u (y' w)) → w718061 b y' = w718061 b P.σ * (w718061 b y)ᴴ * w718061 b P.σ) ∧
    ∃ y ∈ P.v784864, ∀ u w, P.Q (y u) w = P.Q u (P.N w) := by
  obtain ⟨-, m1, w066881, w894543, -⟩ := w222759 S P h r b f
  obtain ⟨-, -, -, w456038, w475049, w303567, -⟩ := w492569 S P h.1
  have e : w718061 b P.T = w718061 b P.N + I • (w718061 b P.L - w718061 b P.Λ) := by rw [w189363.T, map_add, map_smul, map_sub]
  have w833695 : ∀ w, P.σ (P.σ w) = w := fun w => congrArg (fun y : S →L[ℂ] S => y w) w475049
  have s2 : w718061 b P.σ * w718061 b P.σ = 1 := by rw [← ((w066881 _ w303567).1 P.σ).1, w475049, m1]
  have cm : ∀ y, Commute P.N y → Commute (w718061 b P.N) (w718061 b y) := fun y c => by
    show _ * _ = _ * _
    rw [← ((w066881 _ (w098071 P)).1 y).1, ← ((w066881 _ (w098071 P)).1 y).2, c.eq]
  refine ⟨e, ?_, w894543 _ _ w456038, s2, (cm _ h.1.w098477).sub_right (cm _ h.1.w559121), fun y c w => ?_, fun y y' a => w358394 s2 ?_, P.σ * P.N * P.σ, mul_mem (mul_mem w303567 (w098071 P)) w303567, fun u w => ?_⟩
  · rw [e]
    exact w735293 (w894543 _ _ h.1.w194572) (w894543 _ _ h.1.w075459)
  · rw [← ((w066881 _ (w098071 P)).1 y).1, ← ((w066881 _ (w098071 P)).1 y).2, ← map_sub, show P.N * y - y * P.N = c • y from w, map_smul]
  · rw [← ((w066881 _ w303567).1 y').1, ← ((w066881 _ w303567).1 (P.σ * y')).2]
    refine w894543 _ _ fun u w => ?_
    have q : ⟪y u, P.σ (P.σ w)⟫_ℂ = ⟪u, P.σ (y' (P.σ w))⟫_ℂ := a u (P.σ w)
    rw [w833695] at q
    exact q
  · have w087246 : ⟪P.σ (P.N (P.σ u)), P.σ w⟫_ℂ = ⟪P.N (P.σ u), P.σ (P.σ w)⟫_ℂ := w456038 _ _
    have w105579 : ⟪P.N (P.σ u), w⟫_ℂ = ⟪P.σ u, P.N w⟫_ℂ := h.1.w194572 _ _
    have w358612 : ⟪P.σ u, P.N w⟫_ℂ = ⟪u, P.σ (P.N w)⟫_ℂ := w456038 _ _
    rw [w833695] at w087246
    exact w087246.trans (w105579.trans w358612)
end w959108
open w959108

theorem w301289 : w580170 → w085210 → w990077 → v652689 → w020563 → w797542 := by
  intro pl w492569 w222759 tr rc B _ _ _ S₀ _ _ P₀ O S _ _ P x x' e e' r b b₀ F fb w085608 θ hθ w236842
  have A := fun t (h : t ∈ O) => v122109 w492569 w222759 (F.pack t h) (fb t h)
  have M := fun t (h : t ∈ O) => (w222759 (S t) (P t) (F.pack t h) r (b t) (fb t h)).2.2.2.2
  have T := fun t (h : t ∈ O) => (tr (S t) (P t) S₀ P₀ (e t) (e' t) r r (b t) b₀ (F.pack t h) F.w318853 (F.iso t h) (fb t h) w085608).2
  have w484959 := rc B S₀ P₀ O S P x x' e e' r b b₀ F fb w085608
  have hM : ∀ t ∈ O, w127261 b₀ (b t) (e t) * (w718061 (b t) (P t).L - w718061 (b t) (P t).Λ) * w127261 (b t) b₀ (e' t) = w718061 b₀ P₀.L - w718061 b₀ P₀.Λ := fun t h => by
    rw [Matrix.mul_sub, Matrix.sub_mul, ((T t h).2.2.2.2.2.2 (F.cls t h)).1, ((T t h).2.2.2.2.2.2 (F.cls t h)).2]
  have D : ∀ s ∈ O, ∀ i j, (fun t => (w127261 b₀ (b t) (e t) * w718061 (b t) (P t).N * w127261 (b t) b₀ (e' t) - w127261 b₀ (b s) (e s) * w718061 (b s) (P s).N * w127261 (b s) b₀ (e' s) -
      (2 : ℂ) • (w127261 b₀ (b s) (e s) * (θ s (t - s) + w718061 (b s) (P s).σ * (θ s (t - s))ᴴ * w718061 (b s) (P s).σ) * w127261 (b s) b₀ (e' s))) i j) =o[𝓝 s] fun t => t - s := fun s h => by
    obtain ⟨C, hC⟩ := w236842 s h
    obtain ⟨y, w223984, y2⟩ := (A s h).2.2.2.2.2.2.2
    refine w725355 (v122109 w492569 w222759 F.w318853 w085608).2.2.2.1 fun i j => (v537254 s P₀.σ (fun t => v978183 (e t) (e' t) (P t).N) (fun v => v978183 (e s) (e' s) (x s v))
      (fun v => v978183 (e s) (e' s) (x' s v)) (fun v => v978183 (e s) (e' s) (x s v + x' s v)) (fun v => w061318 _ _ _ _) (rep b₀ (b s) (e s) (e' s) i)
      (fun t => rep b₀ (b t) (e t) (e' t) j) ((w484959 j).continuousAt (F.isOpen.mem_nhds h)) (F.deriv s h) (fun v => w414135 _ _ (hC v))
      fun v => w133764 (F.iso s h) (F.adj s h v)).congr' ?_ .rfl
    filter_upwards [F.isOpen.mem_nhds h] with t ht
    have e1 := (w169351 P₀.σ.completion (v054060 F.w318853.1) ((T s h).2.2.2.2.2.1 i).1 ((T t ht).2.2.2.2.2.1 i).1 (((T t ht).2.2.2.2.2.1 j).2 _ (w098071 _))).1
    have e2 := (w169351 P₀.σ.completion (v054060 F.w318853.1) ((T t ht).2.2.2.2.2.1 j).1 ((T s h).2.2.2.2.2.1 j).1 (((T s h).2.2.2.2.2.1 i).2 _ w223984)).2
    rw [w763039 (w133764 (F.iso s h) y2), w763039 (w133764 (F.iso s h) y2)] at e2
    rw [e1, e2, hθ s h, ← (A s h).2.2.2.2.2.2.1 _ _ (F.adj s h (t - s)), ← map_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.sub_apply,
      Matrix.smul_apply, (T t ht).2.2.2.2.1, (T s h).2.2.2.2.1, (T s h).2.2.2.2.1, w040872, w040872, w040872, smul_eq_mul]
  have W : ∀ s ∈ O, ∀ v, w654877 (w718061 (b s) (P s).T) (θ s v) (-2) := fun s h v => by
    have c := w199804 (θ s) (M := w718061 (b s) (P s).L - w718061 (b s) (P s).Λ) (T s h).2.1 (by
      filter_upwards [F.isOpen.mem_nhds h] with t ht
      refine Commute.sub_right ?_ (w863670 (T s h).2.1 (A s h).2.2.2.2.1)
      rw [hM s h, ← hM t ht]
      exact w863670 (T t ht).2.1 (A t ht).2.2.2.2.1) (D s h) v
    rw [(A s h).1]
    refine wt ?_ c
    rw [hθ s h]
    exact (A s h).2.2.2.2.2.1 _ _ (F.wt s h v)
  have fl : ∀ t ∈ O, star (w127261 (b t) b₀ (e' t)) * v458770 P₀.n (w718061 (b t) (P t).T) * w127261 (b t) b₀ (e' t) = w718061 b₀ P₀.σ := fun t h => by
    rw [← (F.iso t h).n_eq, ← (M t h).2.1]
    exact (T t h).2.2.1
  refine ⟨F.isOpen, fun t h => ⟨(F.iso t h).n_eq ▸ (M t h).1, (A t h).2.1⟩, W, fun t h => ⟨(T t h).1, (T t h).2.1⟩, fun s hs t ht => (fl t ht).trans (fl s hs).symm,
    fun s h i j => (D s h i j).congr' ?_ .rfl⟩
  filter_upwards [F.isOpen.mem_nhds h] with t ht
  have q := ((pl _ (P s).n (w718061 (b s) (P s).T)).2.2.1 (M s h).1).2.2.2.2.2.2.1 _ (W s h (t - s))
  rw [← (M s h).2.1] at q
  rw [v480196 (A s h).2.2.1 (A s h).2.2.2.1 q.2.2, (A t ht).1, (A s h).1, w883369 (hM t ht), w883369 (hM s h), add_sub_add_right_eq_sub]

end w675311.w776185
