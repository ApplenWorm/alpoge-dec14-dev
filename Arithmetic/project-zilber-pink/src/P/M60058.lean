import P.M14452

set_option autoImplicit false
noncomputable section
namespace w175273.T
open MvPolynomial w581521 w581521.w234091 w581521.w234091.w544874
open Finsupp (mapDomain)
open w810138 (w300491 w478944)
open w810138.F (v556251 w357546)
open w228282.C (w097175 w678438)
variable {A κ κ' ι : Type} {X W : Set A} {φ : A → κ → ℂ} {φ' : A → κ' → ℂ} {ψ : A → ι → ℂ}

theorem lift (c : v556251 X (w357546 φ) W) (h : ∀ p ∈ X, ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial κ' ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * φ q i) : v556251 X (w357546 φ') W := w844588.2 ⟨(w844588.1 c).1, fun p a b => by
  obtain ⟨n, P, hP, z, z0⟩ := (w844588.1 c).2 p a b
  obtain ⟨m, μ, m0, k⟩ := h p a
  choose Q hQ w137746 using k
  have e : ∀ q ∈ X, eval (φ' q) (bind₁ Q P) = μ q ^ n * eval (φ q) P := fun q u => by
    rw [w228282.w979088, ← w406886.w145791 hP]
    exact congrArg (eval · P) (funext fun i => w137746 i q u)
  exact ⟨_, bind₁ Q P, hP.aeval _ hQ, fun q w => by rw [e q ((w844588.1 c).1 w), z q w, mul_zero],
    (e p a).trans_ne (mul_ne_zero (pow_ne_zero _ m0) z0)⟩⟩
theorem w451419 (c : v556251 X (w357546 fun p => w504903 (φ p) (ψ p)) W) (h : ∀ p ∈ X, φ' p ≠ 0 ∧ ψ p ≠ 0 ∧ ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧
    ∀ i, ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * φ q i) :
    v556251 X (w357546 fun p => w504903 (φ' p) (ψ p)) W := lift c fun p a => by
  obtain ⟨u, v, m, μ, m0, k⟩ := h p a
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  obtain ⟨j, v⟩ := Function.ne_iff.1 v
  refine ⟨m + 1, fun q => ψ q j ^ m * φ' q i ^ 1 * μ q, mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)) m0, fun t => ?_⟩
  obtain ⟨Q, hQ, w137746⟩ := k t.1
  obtain ⟨G, hG, e⟩ := v758983 {()} (fun _ => Q) (fun _ => MvPolynomial.X t.2) (fun _ _ => ⟨hQ, isHomogeneous_X _ _⟩) i j
  exact ⟨G, hG, fun q w => by rw [e, Finset.sum_singleton, w137746 q w, eval_X, w504903]; ring⟩
theorem w341567 (c : v556251 X (w357546 φ) W) (h : ∀ p ∈ X, ψ p ≠ 0) : v556251 X (w357546 fun p => w504903 (φ p) (ψ p)) W := lift c fun p a =>
  let ⟨j, v⟩ := Function.ne_iff.1 (h p a)
  ⟨1, fun q => ψ q j, v, fun i => ⟨MvPolynomial.X (i, j), isHomogeneous_X _ _, fun _ _ => (eval_X _).trans (mul_comm _ _)⟩⟩
theorem w475768 {v : κ → ℂ} (c : v556251 X (w357546 fun p => w504903 v (ψ p)) W) : v556251 X (w357546 ψ) W := lift c fun _ _ =>
  ⟨1, 1, one_ne_zero, fun i => ⟨C (v i.1) * MvPolynomial.X i.2, isHomogeneous_C_mul_X _ _, fun _ _ => by simp⟩⟩
theorem v500975 {v : κ → ℂ} (v0 : v ≠ 0) (h : ∀ p ∈ X, φ p ≠ 0) : v556251 X (w357546 φ) {p ∈ X | w478944 v (φ p)} :=
  w844588.2 ⟨fun _ h => h.1, fun p a b => by_contra fun c => by
    obtain ⟨i, u⟩ := Function.ne_iff.1 v0
    have e : φ p = (φ p i / v i) • v := _root_.funext fun j => by_contra fun n => c ⟨1, C (v i) * MvPolynomial.X j - C (v j) * MvPolynomial.X i,
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), fun q ⟨_, s, _, w⟩ => by
        simp only [w, map_sub, map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul]; ring, fun z => n (by
        simp only [map_sub, map_mul, eval_C, eval_X] at z
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff u]
        linear_combination z)⟩
    exact b ⟨a, _, fun z => h p a (by rw [e, z, zero_smul]), e⟩⟩
theorem w576349 (c : v556251 X (w357546 φ) W) {p q : A} (m : p ∈ W) (a : q ∈ X) (h : w478944 (φ p) (φ q)) : q ∈ W := by
  obtain ⟨T, s, rfl⟩ := c
  exact ⟨a, fun f u => (w228282.w858241 (s u) h).2 (m.2 f u)⟩
theorem w885962 {g r M : ℕ} {𝔲 : w228282.Sub r} (D : w228282.v974137 g r M 𝔲) (t : A → w300491 (g + r)) (h : ∀ p ∈ X, w228282.co M (t p) ≠ 0 ∧ ψ p ≠ 0)
    (c : v556251 X (w357546 fun p => w504903 (D.θ (t p)) (ψ p)) W) : v556251 X (w357546 fun p => w504903 (w228282.co M (t p)) (ψ p)) W :=
  let ⟨N, hN⟩ := w228282.C.w995024 D
  w451419 c fun p a => ⟨(h p a).1, (h p a).2, N, 1, one_ne_zero, fun i =>
    ⟨monomial (D.α i) 1, isHomogeneous_monomial _ (hN i), fun _ _ => w678438 _ _ _⟩⟩
variable (x : w037870) {D E : w063846} {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : w028215 e) {M : ℕ} (w894543 : 3 ∣ M)
include x h w894543
theorem w951748 {w : ℕ} {f f' : w295602 D.n ℝ → ℂ} (u : D.w387038 M w f) (u' : D.w387038 M w f') :
    E.w387038 M w fun z => f (fun i => z (e (.inl i))) * f' fun i => z (e (.inr i)) :=
  ⟨w964983.P.w887782 ((w964983.P.w902096 E).mul_mem (x := fun z => f fun i => z (e (.inl i))) (y := fun z => f' fun i => z (e (.inr i)))
    (w397338 h x.ch u.1) (w971959 h x.ch u'.1)) fun _ _ => rfl, fun γ g z b => by
    obtain ⟨α, a, β, a', rfl⟩ := (w005403 h x.lv w894543 γ).1 g
    obtain ⟨y, y', rfl⟩ := w133794 e z
    obtain ⟨c, c'⟩ := (w719340 h y y').1 b
    dsimp only
    rw [w055416, w243096, w878830, w243096, w878830, w957479, w649772 h x.ch c c', u.2 α a y c, u'.2 β a' y' c']
    ring⟩
theorem w157556 [Fintype κ] [Fintype κ'] {θ : w295602 D.n ℝ → κ → ℂ} {Θ : w295602 E.n ℝ → κ' → ℂ} {𝒯 𝒮} (B : D.Base M θ 𝒯) (B₂ : E.Base M Θ 𝒮)
    (y y' : A → w295602 D.n ℝ) (hy : ∀ p ∈ X, y p ∈ D.X ∧ y' p ∈ D.X ∧ ψ p ≠ 0)
    (c : v556251 X (w357546 fun p => w504903 (w504903 (θ (y p)) (θ (y' p))) (ψ p)) W) : v556251 X (w357546 fun p => w504903 (Θ (w426023 e (y p) (y' p))) (ψ p)) W := by
  obtain ⟨s, c⟩ := w844588.1 c
  obtain ⟨k, -, w338389⟩ := B.full
  obtain ⟨l, w702372, w864189⟩ := B₂.full
  have m := fun p a => (w719340 h _ _).2 ⟨(hy p a).1, (hy p a).2.1⟩
  refine v121055 (fun p => w504903 (θ (y p)) (θ (y' p))) s fun p a b => ?_
  obtain ⟨j, P, hP, z, z0⟩ := c p a b
  refine ⟨B₂.model.ne _ (m p a), (hy p a).2.2, (P ^ l).support, fun d => (P ^ l).coeff d, j * l, k * j, 1, one_ne_zero,
    fun d w => ⟨w655513 (hP.pow _) w, ?_⟩, fun q w => by rw [← w967485, map_pow, z q w, zero_pow w702372.ne'],
    by rw [← w967485, map_pow]; exact pow_ne_zero _ z0⟩
  have f : ∀ π : κ × κ → κ, D.w387038 M (k * (j * l)) fun u => w097175 (θ u) (mapDomain π (mapDomain Prod.fst d)) := fun π => (w338389 _ _).2
    ⟨_, isHomogeneous_monomial 1 ((w504205 _ _).trans ((w504205 _ d).trans (w655513 (hP.pow _) w))), fun _ _ => by rw [w678438, one_mul]⟩
  have f := w951748 x h w894543 (f Prod.fst) (f Prod.snd)
  rw [show k * (j * l) = l * (k * j) by ring] at f
  obtain ⟨Q, hQ, w137746⟩ := (w864189 _ _).1 f
  exact ⟨Q, hQ, fun q w => by rw [← w137746 _ (m q w), w243096, w878830, w327021, Pi.one_apply, one_mul]⟩
end w175273.T
