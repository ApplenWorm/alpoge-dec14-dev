import P.M35156
import P.M85523
import P.M93542

set_option autoImplicit false
noncomputable section
namespace w175273.T
open MvPolynomial w581521 w581521.w234091 w581521.w234091.w544874
open Finsupp (degree mapDomain)
open w810138 (w300491 w478944)
open w810138.F (v556251 w357546)
open w228282.C (w097175 w568339 w154265 w678438 v034202)
variable {A A' κ κ' ι : Type} {X W : Set A}

abbrev w504903 (a : κ → ℂ) (b : ι → ℂ) (i : κ × ι) : ℂ := a i.1 * b i.2
theorem w016688 {a : κ → ℂ} {b : ι → ℂ} (u : a ≠ 0) (v : b ≠ 0) : w504903 a b ≠ 0 :=
  let ⟨i, u⟩ := Function.ne_iff.1 u
  let ⟨j, v⟩ := Function.ne_iff.1 v
  Function.ne_iff.2 ⟨(i, j), mul_ne_zero u v⟩
theorem w390009 {a a' : κ → ℂ} {b b' : ι → ℂ} : w478944 a a' → w478944 b b' → w478944 (w504903 a b) (w504903 a' b') := by
  rintro ⟨s, u, rfl⟩ ⟨t, v, rfl⟩
  exact ⟨s * t, mul_ne_zero u v, funext fun _ => mul_mul_mul_comm _ _ _ _⟩
theorem w006063 {K : Subfield ℂ} {a : κ → ℂ} {b : ι → ℂ} (u : ∀ i j, a i / a j ∈ K) (v : ∀ i j, b i / b j ∈ K) (i j) :
    w504903 a b i / w504903 a b j ∈ K := by
  rw [w504903, w504903, mul_div_mul_comm]
  exact mul_mem (u _ _) (v _ _)
theorem w327021 (a : κ → ℂ) (b : ι → ℂ) (d : κ × ι →₀ ℕ) :
    w097175 (w504903 a b) d = w097175 a (mapDomain Prod.fst d) * w097175 b (mapDomain Prod.snd d) := by rw [w154265, w154265, ← w568339]
theorem w504205 (f : κ → ι) (d : κ →₀ ℕ) : degree (mapDomain f d) = degree d := by
  induction d using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
  | add a b u v => rw [Finsupp.mapDomain_add, map_add, map_add, u, v]
  | single k e => simp
theorem w655513 {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) {d} (a : d ∈ P.support) : degree d = n :=
  by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n)
theorem w844588 {θ : A → κ → ℂ} : v556251 X (w357546 θ) W ↔ W ⊆ X ∧ ∀ p ∈ X, p ∉ W →
    ∃ (n : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous n ∧ (∀ q ∈ W, eval (θ q) P = 0) ∧ eval (θ p) P ≠ 0 := by
  refine ⟨?_, fun ⟨s, h⟩ => ⟨{f ∈ w357546 θ | ∀ q ∈ W, f q = 0}, fun _ h => h.1, subset_antisymm (fun q m => ⟨s m, fun f a => a.2 q m⟩)
    fun p m => by_contra fun n => let ⟨k, P, a, b, c⟩ := h p m.1 n; c (m.2 _ ⟨⟨k, P, a, fun _ => trivial, rfl⟩, b⟩)⟩⟩
  rintro ⟨T, s, rfl⟩
  refine ⟨fun _ h => h.1, fun p m n => by_contra fun c => n ⟨m, fun f a => by_contra fun z => c ?_⟩⟩
  obtain ⟨k, P, u, -, rfl⟩ := s a
  exact ⟨k, P, u, fun q h => h.2 _ a, z⟩
theorem w876644 {X' S : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} (c : v556251 X' (w357546 θ') S) (J : A → A') (f : κ' → κ) (s : W ⊆ X)
    (h : ∀ p ∈ X, J p ∈ X' ∧ (∀ i, θ p (f i) = θ' (J p) i) ∧ (p ∈ W ↔ J p ∈ S)) : v556251 X (w357546 θ) W := w844588.2 ⟨s, fun p m n => by
  obtain ⟨k, P, u, v, w⟩ := (w844588.1 c).2 _ (h p m).1 (mt (h p m).2.2.2 n)
  have e : ∀ q ∈ X, eval (θ q) (rename f P) = eval (θ' (J q)) P := fun q a =>
    (eval_rename _ _ _).trans (congrArg (eval · P) (funext (h q a).2.1))
  exact ⟨k, _, u.rename_isHomogeneous, fun q a => (e q (s a)).trans (v _ ((h q (s a)).2.2.1 a)), (e p m).trans_ne w⟩⟩
theorem w003400 {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (c : v556251 X (w357546 θ') W) (f : κ' → κ) (h : ∀ p i, θ p (f i) = θ' p i) :
    v556251 X (w357546 θ) W := w876644 c id f (w844588.1 c).1 fun p m => ⟨m, h p, Iff.rfl⟩
theorem v758983 {τ : Type} (s : Finset τ) (Q : τ → MvPolynomial κ ℂ) (R : τ → MvPolynomial ι ℂ) {m n : ℕ}
    (h : ∀ t ∈ s, (Q t).IsHomogeneous m ∧ (R t).IsHomogeneous n) (i : κ) (j : ι) : ∃ G : MvPolynomial (κ × ι) ℂ,
    G.IsHomogeneous (m + n) ∧ ∀ a b, eval (w504903 a b) G = b j ^ m * a i ^ n * ∑ t ∈ s, eval a (Q t) * eval b (R t) := by
  refine ⟨∑ t ∈ s, rename (·, j) (Q t) * rename (i, ·) (R t), IsHomogeneous.sum _ _ _ fun t a =>
    (h t a).1.rename_isHomogeneous.mul (h t a).2.rename_isHomogeneous, fun a b => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t u => ?_
  rw [map_mul, eval_rename, eval_rename, show (w504903 a b ∘ (·, j)) = b j • a from funext fun _ => mul_comm _ _,
    show (w504903 a b ∘ (i, ·)) = a i • b from rfl, w406886.w145791 (h t u).1, w406886.w145791 (h t u).2]
  ring
theorem v121055 (φ : A → κ → ℂ) {φ' : A → κ' → ℂ} {ψ : A → ι → ℂ} (s : W ⊆ X) (h : ∀ p ∈ X, p ∉ W → φ' p ≠ 0 ∧ ψ p ≠ 0 ∧
    ∃ (t : Finset (κ × ι →₀ ℕ)) (c : (κ × ι →₀ ℕ) → ℂ) (n m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ (∀ d ∈ t, degree d = n ∧
      ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * w097175 (φ q) (mapDomain Prod.fst d)) ∧
      (∀ q ∈ W, ∑ d ∈ t, c d * w097175 (w504903 (φ q) (ψ q)) d = 0) ∧ ∑ d ∈ t, c d * w097175 (w504903 (φ p) (ψ p)) d ≠ 0) :
    v556251 X (w357546 fun p => w504903 (φ' p) (ψ p)) W := w844588.2 ⟨s, fun p a b => by
  obtain ⟨u, v, t, c, n, m, μ, m0, k, z, z0⟩ := h p a b
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  obtain ⟨j, v⟩ := Function.ne_iff.1 v
  choose! k Q hQ w137746 using k
  obtain ⟨G, hG, e⟩ := v758983 t Q (fun d => monomial (mapDomain Prod.snd d) (c d))
    (fun d a => ⟨hQ d a, isHomogeneous_monomial _ ((w504205 _ d).trans (k d a))⟩) i j
  have e' : ∀ q ∈ X, eval (w504903 (φ' q) (ψ q)) G = ψ q j ^ m * φ' q i ^ n * (μ q * ∑ d ∈ t, c d * w097175 (w504903 (φ q) (ψ q)) d) := fun q a => by
    rw [e, Finset.mul_sum _ _ (μ q)]
    exact congrArg _ (Finset.sum_congr rfl fun d b => by rw [w137746 d b q a, w678438, w327021]; ring)
  exact ⟨_, G, hG, fun q w => by rw [e' q (s w), z q w, mul_zero, mul_zero],
    (e' p a).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)) (mul_ne_zero m0 z0))⟩⟩
theorem w967485 (y : κ → ℂ) (P : MvPolynomial κ ℂ) : eval y P = ∑ d ∈ P.support, P.coeff d * w097175 y d := eval_eq _ _

theorem v467982 (l : w228282.w326116) (w747348 : w228282.w971503) {g r M : ℕ} {𝔲 : w228282.Sub r} (D : w228282.v974137 g r M 𝔲) (t : A → w300491 (g + r)) {ψ : A → ι → ℂ}
    (ht : ∀ p ∈ X, t p ∈ w228282.w982834 g r ∧ ψ p ≠ 0) (st : ∀ p ∈ W, ∀ T ∈ w228282.v460018 (w228282.v482476 g 𝔲) (t p), ∃ q ∈ W, t q = T ∧ ψ q = ψ p)
    (c : v556251 X (w357546 fun p => w504903 (w228282.co M (t p)) (ψ p)) W) : v556251 X (w357546 fun p => w504903 (D.θ (t p)) (ψ p)) W := by
  classical
  obtain ⟨s, c⟩ := w844588.1 c
  refine v121055 (fun p => w228282.co M (t p)) s fun p a b => ⟨D.model.ne _ (ht p a).1, (ht p a).2, ?_⟩
  obtain ⟨n, P, hP, z, z0⟩ := c p a b
  rw [w967485, ← Finset.sum_fiberwise_of_maps_to fun d => Finset.mem_image_of_mem fun d => v034202 𝔲 (mapDomain Prod.fst d)] at z0
  obtain ⟨f, w187845, z0⟩ := Finset.exists_ne_zero_of_sum_ne_zero z0
  obtain ⟨δ, m, n0, hj⟩ := D.gen _ (ht p a).1 ((P.support.filter fun d => v034202 𝔲 (mapDomain Prod.fst d) = f).image (mapDomain Prod.fst)) (by
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    exact fun d u d' u' => w228282.C.w437471 (by rw [w504205, w504205, w655513 hP u.1, w655513 hP u'.1]) (u.2.trans u'.2.symm))
  refine ⟨_, _, n, m, fun q => w097175 (w228282.co M (t q)) δ, w228282.C.w646339.2 n0, fun d u => ⟨w655513 hP (Finset.mem_filter.1 u).1, ?_⟩,
    fun q w => w228282.C.w348061 _ _ _ (fun S => ?_) f w187845, z0⟩
  · obtain ⟨j, hj⟩ := hj _ (Finset.mem_image_of_mem _ u)
    refine ⟨∏ i, .X (j i), by
      simpa using IsHomogeneous.prod Finset.univ (fun i => .X (j i)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _, fun q _ => ?_⟩
    rw [mul_comm, ← w228282.C.w127881, hj, w228282.C.w017025, map_prod]
    simp only [eval_X]; rfl
  · have m := (ht q (s w)).1
    obtain ⟨q', w', e1, e2⟩ := st q w _ ((w228282.C.w251867 l D.symm m).ge ⟨_, S.toAdd.2, rfl⟩)
    rw [← z q' w', w967485, e1, e2]
    exact Finset.sum_congr rfl fun d _ => by
      rw [w327021, w327021, w228282.C.w494767 l w747348 m (w228282.C.w173464 D.symm S.toAdd.2), mul_assoc, mul_assoc (w810138.ex _), mul_comm (_ * _)]; rfl

theorem w736605 (x : w037870) {D D' E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : w028215 e) {M : ℕ} (w894543 : 3 ∣ M) {κ₂ : Type} [Fintype κ]
    [Fintype κ'] [Fintype κ₂] {θ : w295602 D.n ℝ → κ → ℂ} {θ' : w295602 D'.n ℝ → κ' → ℂ} {Θ : w295602 E.n ℝ → κ₂ → ℂ} {𝒯 w942810 𝒮} (B : D.Base M θ 𝒯)
    (B' : D'.Base M θ' w942810) (B₂ : E.Base M Θ 𝒮) (y : A → w295602 D.n ℝ) (y' : A → w295602 D'.n ℝ) {ψ : A → ι → ℂ}
    (hy : ∀ p ∈ X, y p ∈ D.X ∧ y' p ∈ D'.X ∧ ψ p ≠ 0) (c : v556251 X (w357546 fun p => w504903 (Θ (w426023 e (y p) (y' p))) (ψ p)) W) :
    v556251 X (w357546 fun p => w504903 (w504903 (θ (y p)) (θ' (y' p))) (ψ p)) W := by
  obtain ⟨s, c⟩ := w844588.1 c
  obtain ⟨k, w450000, w338389⟩ := B.full
  obtain ⟨k', w805103, w202373⟩ := B'.full
  obtain ⟨l, -, w864189⟩ := B₂.full
  refine v121055 (fun p => Θ (w426023 e (y p) (y' p))) s fun p a b => ?_
  have u := B.model.ne _ (hy p a).1
  have u' := B'.model.ne _ (hy p a).2.1
  obtain ⟨j, P, hP, z, z0⟩ := c p a b
  obtain ⟨i, v⟩ := Function.ne_iff.1 u
  obtain ⟨i', v'⟩ := Function.ne_iff.1 u'
  refine ⟨w016688 u u', (hy p a).2.2, (P ^ (k * k')).support, fun d => (P ^ (k * k')).coeff d, j * (k * k'), l * j * k' + l * j * k,
    fun q => θ' (y' q) i' ^ (l * j * k') * θ (y q) i ^ (l * j * k), mul_ne_zero (pow_ne_zero _ v') (pow_ne_zero _ v),
    fun d w => ⟨w655513 (hP.pow _) w, ?_⟩, fun q w => by rw [← w967485, map_pow, z q w, zero_pow (mul_pos w450000 w805103).ne'],
    by rw [← w967485, map_pow]; exact pow_ne_zero _ z0⟩
  have f1 : E.w387038 M (l * (j * (k * k'))) fun u => w097175 (Θ u) (mapDomain Prod.fst d) := (w864189 _ _).2 ⟨_, isHomogeneous_monomial 1
    ((w504205 _ d).trans (w655513 (hP.pow _) w)), fun _ _ => by rw [w678438, one_mul]⟩
  have f2 := f1
  rw [show l * (j * (k * k')) = k * (l * j * k') by ring] at f1
  rw [show l * (j * (k * k')) = k' * (l * j * k) by ring] at f2
  obtain ⟨N, Q, R, ho, q⟩ := w406886.w597172 D.X D'.X θ θ' (fun p q => w097175 (Θ (w426023 e p q)) (mapDomain Prod.fst d)) _ _
    (fun q hq => (w338389 _ _).1 (w720207 h x.ch x.lv w894543 f1 x.cone hq)) fun p hp => (w202373 _ _).1 (w008843 h x.ch x.lv w894543 f2 x.cone hp)
  obtain ⟨G, hG, w659517⟩ := v758983 Finset.univ Q R (fun t _ => ho t) i i'
  exact ⟨G, hG, fun t w => (w659517 _ _).trans (congrArg _ (q _ (hy t w).1 _ (hy t w).2.1).symm)⟩
end w175273.T
