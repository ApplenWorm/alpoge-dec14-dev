import P.M20993

set_option autoImplicit false
noncomputable section
open Filter Topology Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open w341306 w341306.w776185
namespace w675311.w776185
open w189363
namespace w455145
variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀]

theorem w260805 (y : S →L[ℂ] S₀) (s : S) : y.completion s = (y s : S₀) := by simp
theorem w297096 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (x : S →L[ℂ] S) (u : Completion S₀) : (v978183 e e' x).completion u = e.completion (x.completion (e'.completion u)) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a => simp [v978183]
theorem push {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} {y y' : S →L[ℂ] S₀} (h : ∀ s, y (X s) = X₀ (y' s)) {u a : Completion S} (l : w977758 X u a) :
    w977758 X₀ (y'.completion u) (y.completion a) := by
  obtain ⟨s, p, q⟩ := l
  exact ⟨fun j => y' (s j), ((y'.completion.continuous.tendsto _).comp p).congr fun j => w260805 _ _,
    ((y.completion.continuous.tendsto _).comp q).congr fun j => (w260805 _ _).trans (congrArg _ (h _))⟩
theorem w157419 {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} {y y' : S →L[ℂ] S₀} (h : ∀ s, y (X s) = X₀ (y' s)) {u : Completion S} (l : w977758 X u 0) :
    w977758 X₀ (y'.completion u) 0 := map_zero y.completion ▸ push h l
theorem w065835 {X X' : Module.End ℂ S} (ad : v393366 X X') {u : Completion S} (l : w977758 X u 0) : w280460 X' u := fun t => by
  obtain ⟨s, p, q⟩ := l
  refine (tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) p) (((tendsto_const_nhds (x := (t : Completion S))).inner (𝕜 := ℂ) q).congr fun j => ?_)).trans
    (inner_zero_right _)
  rw [Completion.inner_coe, Completion.inner_coe, ad.symm]

variable (k : w085210) (st : v190684) (w415444 : w115054) (w222759 : w990077) {P : w189363 S} {P₀ : w189363 S₀} (p : P.w652286) (p₀ : P₀.w652286)
  {r r₀ : ℕ} {b : Fin r → Completion S} {b₀ : Fin r₀ → Completion S₀} (f : P.w012146 b) (f₀ : P₀.w012146 b₀)
include st p in
theorem w870350 {u : Completion S} (m : u ∈ P.w712746) : w977758 P.w199037 u 0 := (((st S P p).1 u).1.1 m).imp fun _ a =>
  ⟨a.1, ((Completion.continuous_coe S).tendsto' 0 0 Completion.coe_zero).comp (a.2 _ (by simp))⟩
include k st w415444 w222759 p p₀ f f₀
theorem v500975 {y y' : S →L[ℂ] S₀} (h : ∀ s, y (P.w199037 s) = P₀.w199037 (y' s)) {u : Completion S} (l : w977758 P.w199037 u 0) : co b₀ (y.completion u) = w127261 b₀ b y *ᵥ co b u := by
  have ad := (k S P p.1).1.adj
  have m : ∑ i, co b u i • b i ∈ P.w712746 := f.2 ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨w, -, lw⟩ := w415444 S P p (u - ∑ i, co b u i • b i) (((w222759 S P p r b f).2.2.2.2.2.2.2.1 _).2.2.1 (funext fun i => by
    rw [co, inner_sub_right, f.1.inner_right_fintype]; exact sub_self _)) (P.w199037, P.w277698) (by simp) fun t => by
    rw [inner_sub_right, w065835 ad l t, w065835 ad (w870350 st p m) t, sub_self]
  obtain ⟨s, -, q⟩ := push h lw
  funext i
  have z := tendsto_nhds_unique ((tendsto_const_nhds (x := b₀ i)).inner (𝕜 := ℂ) q)
    (tendsto_const_nhds.congr fun j => (congrFun (((w222759 S₀ P₀ p₀ r₀ b₀ f₀).2.2.2.2.2.2.2.2.2.1 P₀.w199037 (by simp)).1 (s j)) i).symm)
  rw [map_sub, inner_sub_right, Pi.zero_apply, sub_eq_zero, map_sum, inner_sum] at z
  refine z.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, inner_smul_right, mul_comm]
  rfl

theorem w668957 {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (h : ∀ s, e (P.w199037 s) = P₀.w199037 (e s)) (h' : ∀ s, e' (P₀.w199037 s) = P.w199037 (e' s)) {x x' x'' : S →L[ℂ] S}
    (a : ∀ s, x (P.w199037 s) = P.w199037 (x' s)) (a' : ∀ s, x'' (P.w199037 s) = P.w199037 (x s)) : w127261 b₀ b e * w718061 b x * w127261 b b₀ e' = w718061 b₀ (v978183 e e' x) := by
  ext i j
  have l := w157419 h' (w870350 st p₀ (f₀.2.le (Submodule.subset_span ⟨j, rfl⟩)))
  have := v500975 k st w415444 w222759 p p₀ f f₀ h (w157419 a' l)
  rw [v500975 k st w415444 w222759 p p f f a l, ← w297096, mulVec_mulVec] at this
  exact (congrFun this i).symm
end w455145
open w455145

theorem w796608 : w580170 → w085210 → v190684 → w115054 → w990077 → v652689 → v687229 := by
  intro pl k st w415444 w222759 tr S _ _ P S₀ _ _ P₀ e e' r r₀ b b₀ p p₀ io f f₀ hN
  have n : ∀ s, e (P.N s) = P₀.N (e s) := fun s => by simp [← hN, v978183, io.left]
  have h : ∀ s, e (P.w199037 s) = P₀.w199037 (e s) := fun s => by simp [w189363.w199037, w189363.w685942, n, io.d]
  have h' : ∀ s, e' (P₀.w199037 s) = P.w199037 (e' s) := fun s => by rw [← io.left (P.w199037 _), h, io.right]
  have w : ∀ s, P.N (P.w199037 s) = P.w199037 (P.N s) - P.w199037 s := fun s => by
    have := LinearMap.congr_fun (k S P p.1).2.2.2.2.2.2.2.2.1 s
    rw [neg_one_smul] at this
    exact (eq_add_of_sub_eq' this).trans (sub_eq_add_neg _ _).symm
  have w240417 : w127261 b₀ b e * w718061 b P.N * w127261 b b₀ e' = w718061 b₀ P₀.N :=
    hN ▸ w668957 k st w415444 w222759 p p₀ f f₀ h h' (x' := P.N - 1) (x'' := P.N + 1) (fun s => by simp [w]) fun s => by simp [w]
  refine ⟨w240417, fun x c => w668957 k st w415444 w222759 p p₀ f f₀ h h' (LinearMap.congr_fun c.eq) (LinearMap.congr_fun c.eq), fun s z => ?_, fun w110838 => ?_⟩
  · rw [← w260805]
    exact v500975 k st w415444 w222759 p p₀ f f₀ h ⟨fun _ => s, tendsto_const_nhds, by simp only [z, Completion.coe_zero]; exact tendsto_const_nhds⟩
  obtain ⟨rfl, -, i, q, -, -, -, t⟩ := tr S P S₀ P₀ e e' r r₀ b b₀ p p₀ io f f₀
  obtain ⟨eL, w768235⟩ := t w110838
  obtain ⟨-, -, -, -, g, s, -⟩ := w222759 S P p r b f
  obtain ⟨-, -, -, -, -, s₀, -⟩ := w222759 S₀ P₀ p₀ r b₀ f₀
  have eT : w718061 b₀ P₀.T * w127261 b₀ b e = w127261 b₀ b e * w718061 b P.T := by
    simp only [w189363.T, map_add, map_smul, map_sub, ← w240417, ← eL, ← w768235, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, i, mul_one]
  have c := ((pl _ P.n _).1 _ _ eT).2
  have o := ((pl _ P.n _).2.2.1 g).2.2.2.2.1
  rw [← s] at c o
  rw [io.n_eq, ← s₀, ← q, mul_assoc, i, mul_one] at c
  have := congrArg (· * w718061 b P.σ) c
  simp only [mul_assoc, o, mul_one] at this
  rw [← this, conjTranspose_conjTranspose]
end w675311.w776185
