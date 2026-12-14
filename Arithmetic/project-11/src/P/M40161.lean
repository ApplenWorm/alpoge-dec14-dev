import P.M96521
import P.M18100

open scoped NNReal
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466

namespace w444176
variable {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n}
  {σ : Type} [Fintype σ] [DecidableEq σ]


private theorem w862573 : w982958.w968059 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := w982958.w485728; exact h

private theorem w288858 : w982958.w457088 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      w982958.w485728; exact h

private theorem w092577 : w982958.w315028 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      w982958.w485728; exact h

private theorem w731038 : w982958.w095378 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := w982958.w485728; exact h

private theorem w998335 : w982958.w922123 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      w982958.w485728
  exact h

private theorem w584752 : w982958.w916049 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    w982958.w485728
  exact h

private theorem w037477 : w982958.w864876 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    w982958.w485728
  exact h

private theorem w887519 : w982958.w206932 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    w982958.w485728
  exact h

private theorem w497044 : w982958.w681433 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    w982958.w485728
  exact h

private theorem w750385 : w982958.w935447 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    h, -⟩ := w982958.w485728
  exact h

private theorem w301989 : w982958.w617480 :=
    w982958.w485728.1

private theorem w548700 : v288354.w708055 := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := v288354.w819794 w776761 w464206
      w982958.w485728; exact h

private theorem w590140 {S : w361980 d n} {Z : σ → w226370} {p p' m : ℝ} (w512847 :
    w982958.w505523 S Z p m)
    (hp : p ≤ p') : w982958.w505523 S Z p' m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w546358, -⟩ :=
    w776761
  obtain ⟨B, hB, hW⟩ := w512847
  exact ⟨B, hB, fun P hP w982678 => (hW P hP w982678).imp fun E hE => w546358 _ Z E p p' hE hp⟩

private theorem w518773 {S : w361980 d n} {Z : σ → w226370} {p m : ℝ} (w512847 :
    w982958.w505523 S Z p m)
    (hL : ∀ α, Loc (Z α)) (g : w354531) : w982958.w505523 S (w982874 g Z) p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w975856, -⟩ := w776761
  obtain ⟨B, hB, hW⟩ := w512847
  exact ⟨B, hB, fun P hP w982678 => (hW P hP w982678).elim fun E hE => ⟨_, w975856 _ Z E p hE hL g⟩⟩

private theorem w443697 {S : w361980 d n} {Z Z' : σ → w226370} {p m π : ℝ} (w512847 :
    w982958.w505523 S Z p m)
    (hZ' : w587580 Z Z' π) : w982958.w505523 S Z' (p + π) m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w479898, -⟩ := w776761
  obtain ⟨B, hB, hW⟩ := w512847
  exact ⟨B, hB, fun P hP w982678 => (hW P hP w982678).imp fun E hE => w479898 _ Z Z' E p π hE hZ'⟩

private theorem w660423 (S : w361980 d n) (Z : σ → w226370) (p m : ℝ) (hm : 0 ≤ m) :
    w982958.w660772 S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.w026591 P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, w903466.zero_smul'] at hζ
  have hr := v746865.w817772 P (0 : ℝ≥0) (0 : A.M.F)
  simp only [w903466.zero_smul'] at hr
  simp [hζ, hr]

theorem w876224.mono (h : K.w919035) {Z : σ → w226370} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' : ℝ} {i i' c c' : ℕ} (hy : K.w876224 Z a y e i c) (he : e ≤ e') (hi : i' ≤ i)
    (hc : c ≤ c') : K.w876224 Z a y e' i' c' :=
  ⟨hy.1.mono h hc, w862573 _ _ _ _ _ _ _ _ _ _ hy.2 he
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.w987722.1.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.w837146)⟩

theorem w876224.smul (h : K.w919035) {Z : σ → w226370} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (g : w354531) (w512847 : ∀ α, Loc (Z α)) (hy : K.w876224 Z a y e i c) :
    K.w876224 (w982874 g Z) a (g • y) e i c :=
  ⟨hy.1.smul h g, w288858 _ _ _ _ _ _ _ g hy.2 (w731038 K.level a).1 w512847⟩

theorem w876224.w606910 (h : K.w919035) {Z Z' : σ → w226370} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i c : ℕ} (w512847 : w587580 Z Z' K.π) (hy : K.w876224 Z a y e (i + 1) c) :
    K.w876224 Z' a y e i c := by
  refine ⟨hy.1, ?_⟩
  have h' := w092577 _ _ _ _ _ _ _ Z' K.π hy.2 w512847
  rwa [Nat.cast_succ, add_one_mul, add_sub_cancel_right] at h'

theorem w876224.w502595 (h : K.w919035) {Z : σ → w226370} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i c c' : ℕ} (hy : K.w876224 Z a y e i c)
    (hy' : K.w876224 Z b y' e' i c') (hc : c + c' ≤ K.Q ^ 60) :
    K.w876224 Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1) := by
  have w800715 := hy.1.low h ((Nat.le_add_right c c').trans hc)
  have w130709 := hy'.1.low h ((Nat.le_add_left c' c).trans hc)
  refine ⟨hy.1.w502595 h hy'.1 hc, w862573 _ _ _ _ _ _ _ _ _ _
    (w584752 _ _ _ _ _ _ _ _ _ _ _ hy.2 hy'.2 w800715 w130709) ?_ le_rfl ?_⟩
  · linarith [h.w742002]
  · push_cast
    linarith [h.w456622.2.1]

theorem w876224.v246168 (h : K.w919035) {Z : σ → w226370} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (N : ℕ) (hy : K.w876224 Z a y e i c) :
    K.w876224 Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c) := by
  have hrep := w037477 _ _ _ _ _ _ _ (N : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  refine ⟨(hy.1.v246168 h N).mono h (Nat.mul_le_mul_right c N.le_succ),
    w862573 _ _ _ _ _ _ _ _ _ _ hrep le_rfl le_rfl ?_⟩
  have := mul_nonneg (mul_nonneg N.cast_nonneg c.cast_nonneg) h.w837146
  push_cast
  linarith

theorem w876224.w087583 (h : K.w919035) {Z : σ → w226370} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i : ℕ} (hs : K.w077889 y) (hy : K.w876224 Z a y e i 1) :
    K.w876224 Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1 := by
  have hrep := w037477 _ _ _ _ _ _ _ (K.k : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  exact ⟨hs.w883480 h hy.1.1, hrep⟩

theorem w009787 (h : K.w919035) (Z : σ → w226370) (i : ℕ) : K.w876224 Z 0 0 0 i 0 :=
  ⟨w434151 h, w660423 _ _ _ _ (by simp)⟩

theorem w876224.v290810 (h : K.w919035) {τ : Type} [Fintype τ] [DecidableEq τ] {f : τ → σ}
    {Z : σ → w226370} {a : σ × Fin n → ℝ≥0} {b : τ × Fin n → ℝ≥0} {y : A.M.F} {e : ℝ} {i c : ℕ}
    (hf : Function.Injective f) (hab : ∀ β j, a (f β, j) = b (β, j))
    (ha : ∀ x, x.1 ∉ Set.range f → a x = 0) (hy : K.w876224 (Z ∘ f) b y e i c) :
    K.w876224 Z a y e i c := by
  have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
  refine ⟨hy.1, w998335 _ ⟨f, hf⟩ _ _ _ _ _ _ ?_ ha⟩
  change w982958.w660772 K.level (Z ∘ f)
      (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
  rw [hb]
  exact hy.2

theorem w876224.w130928 (h : K.w919035) {Z : σ → w226370} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (hy : K.w876224 Z a y e i c) :
    v288354.w836350 K.level Z y e (i * K.π) (c * K.μ) := by
  have hs := w548700 K.level Z Z _ y e _ _ 0 (fun _ => AddMonoidHom.id _) hy.2
    (w731038 K.level a).1 ⟨∅, by simp, fun _ _ _ => ⟨fun x => ⟨x, rfl⟩, fun _ => rfl⟩⟩
  rwa [add_zero] at hs

theorem w977628 (h : K.w919035) {Z Z' : σ → w226370} {z : σ → ℝ} (g : w354531)
    (w512847 : w265253 Z z 0) (hz : ∀ α, K.w544112 ≤ z α) (hcard : Fintype.card σ ≤ K.Q ^ 15) :
    w982958.w505523 K.level Z K.π 0 ∧ w982958.w505523 K.level Z (10 * K.π) 0 ∧
      (w587580 (w982874 g Z) Z' K.π → w982958.w505523 K.level Z' (10 * K.π) 0) := by
  have hsum : ∑ α, 2 * Real.exp (n * K.level.w768481 - z α) ≤ K.π := calc
    _ ≤ ∑ _α : σ, 2 * Real.exp (n * K.level.w768481 - K.w544112) :=
        Finset.sum_le_sum fun α _ => by have := hz α; gcongr
    _ = Fintype.card σ * (2 * Real.exp (n * K.level.w768481 - K.w544112)) := by simp
    _ ≤ 100 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.level.w768481 - K.w544112) := by
        have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
        nlinarith [Real.exp_pos (n * K.level.w768481 - K.w544112), h.w108856 15]
    _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.w768481 - K.w544112) := by
        gcongr; exact h.w473987 (by norm_num)
    _ ≤ K.π := h.w987722.2.2
  have hπ := h.w987722.1
  have h₁ : w982958.w505523 K.level Z K.π 0 := w590140 (w301989 K.level Z z 0
      w512847) (by linarith)
  exact ⟨h₁, w590140 h₁ (by linarith),
    fun hZ' => w590140 (w443697 (w518773 h₁ w512847.1 g) hZ') (by linarith)⟩

theorem w876224.w890664 (h : K.w919035) {Z : σ → w226370} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i i' c c' : ℕ} (w512847 : w982958.w505523 K.level Z (10 * K.π) 0)
    (hy : K.w876224 Z a y e i c) (hy' : K.w876224 Z b y' e' i' c') (hi : 10 ≤ i)
    (hi' : 10 ≤ i') (hc : c + c' ≤ K.Q ^ 59) :
    |dist y y' - w982958.w530450 K.level a b| ≤ e + e' + 1 ∧
      |w530770 y.w219048 y'.w219048 - w982958.w028521 K.level (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
        e * w982958.w530450 K.level b 0 + e' * (w982958.w530450 K.level a 0 + 2 *
            e) + 1 ∧
      |w225675 y.w219048 - w982958.w530450 K.level a 0| ≤ e ∧ |y.v463997| ≤ e ∧
          w982958.w530450 K.level a a = 0 := by
  have hμ := h.w837146
  have w755268 : c + c' ≤ K.Q ^ 60 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [h.w118401]) (by norm_num))
  have w080981 : (c : ℝ) * K.μ + c' * K.μ + 0 + K.level.w068945 < K.level.w473136.card := by
    refine h.w580372 ?_
    have w652731 : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have hQ := h.w473987 (i := 59) (j := 60) (by norm_num)
    push_cast at w652731
    nlinarith [h.w456622.2.1, h.w429866 59]
  have w609235 : (c : ℝ) * K.μ + 0 < K.level.w473136.card := by
    nlinarith [h.w456622.1, c'.cast_nonneg (α := ℝ)]
  have w432224 : (c' : ℝ) * K.μ + 0 < K.level.w473136.card := by
    nlinarith [h.w456622.1, c.cast_nonneg (α := ℝ)]
  have w800715 := hy.1.low h ((Nat.le_add_right c c').trans w755268)
  have w130709 := hy'.1.low h ((Nat.le_add_left c' c).trans w755268)
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ j * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.w987722.1.le
  have r : w982958.w660772 K.level Z a y e (10 * K.π) (c * K.μ) :=
    w862573 _ _ _ _ _ _ _ _ _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : w982958.w660772 K.level Z b y' e' (10 * K.π) (c' * K.μ) :=
    w862573 _ _ _ _ _ _ _ _ _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := w887519 _ _ _ _ _ _ _ _ _ _ _ _ r r' w800715 w130709 w512847 w080981
  have hI := w750385 _ _ _ _ _ _ _ _ _ _ _ _ r r' w800715 w130709 w512847 w080981
  have hN := w497044 _ _ _ _ _ _ _ _ r w512847 w609235
  have hN' := w497044 _ _ _ _ _ _ _ _ r' w512847 w432224
  have w592256 := h.w742002
  have w194377 : 0 ≤ K.level.w675907 := Real.sqrt_nonneg _
  have w681963 : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : w225675 y ≤ w982958.w530450 K.level a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans
      (by linarith), hI.trans ?_, hN.2.1, hN.2.2,
      by simp [w982958.w530450, w982958.w028521]⟩
  nlinarith [mul_le_mul_of_nonneg_left hny w681963]

end w444176

end w403962.w816080
