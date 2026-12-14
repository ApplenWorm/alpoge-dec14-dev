module
public import P.M12791
import P.M71644
import P.M35996
import P.M76217

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v131027
open w351061 Module w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w564828.v786994
open w439130.V.w564828.v131027 (v485645 w110534)
open w439130.V.w564828.v131027.w950587 (w314856 w768656 w800737
  w800270 w179055 w315724 w327282 w285252
  w404738 w959428)
open w439130.v262029.w374723.w374404 (v767216 v511997 v854966 v939105 v701206 v082918 v834441
  w722807)

section w991617

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem w568469 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {g : ℕ}
    (hg : 1 ≤ g) : w854558 g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using Nat.one_le_two_pow

variable {G : ℕ → ℕ}

private theorem w325815 (w496484 : v074912.w353828 G) (E : w198150) {i h : ℕ} {a b : E.K}
    (ha : w854558 (G^[i] h) E.y a) (hb : w854558 (G^[i] h) E.y b) :
    w854558 (G^[i + 1] h) E.y (a + b) ∧ w854558 (G^[i + 1] h) E.y (a * b) ∧
      w854558 (G^[i + 1] h) E.y (-a) ∧ w854558 (G^[i + 1] h) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  obtain ⟨h1, h2, h3, h4, -⟩ := w496484 E _ a b ha hb
  exact ⟨h1, h2, h3, h4⟩

private theorem w037179 (hG : w767388 G) {τ K : Type} [CommRing K] {y : τ → K} {x : K} {i j h : ℕ}
    (hij : i ≤ j) (hx : w854558 (G^[i] h) y x) : w854558 (G^[j] h) y x :=
  w968506 (hG.w324033 hij le_rfl) hx

private theorem w288379 (hG : w767388 G) (w496484 : v074912.w353828 G) (E : w198150) (h : ℕ) (m : ℤ)
    (hm : m.natAbs ≤ 1) : w854558 (G^[2] h) E.y (m : E.K) := by
  have h0 : w854558 (G^[1] h) E.y (0 : E.K) :=
    w568469 E.y ((Nat.le_add_left 1 h).trans (hG.w877084 1 h))
  have := (w496484 E (G^[1] h) 0 0 h0 h0).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow)
  rwa [← Function.iterate_succ_apply' G 1 h] at this

private theorem w634242 (hG : w767388 G) (w727006 : v074912.v602443 G) (E : w198150) {n h : ℕ} (hn : n ≤ h)
    (a : Fin n → E.K) (ha : ∀ i, w854558 h E.y (a i)) : w854558 (G^[5] h) E.y (∑ i, a i) := by
  classical
  have ha' : ∀ i, w854558 (G^[2] h) E.y (a i) := fun i =>
    w968506 (hG.w016201 2 h) (ha i)
  have h1 : w854558 (G^[2] h) E.y (1 : E.K) := by
    simpa using w288379 hG w727006.1 E h 1 (by norm_num)
  have hm1 : w854558 (G^[2] h) E.y (-1 : E.K) := by
    simpa using w288379 hG w727006.1 E h (-1) (by norm_num)
  set M : Matrix (Fin n) (Fin n) E.K :=
    1 + Matrix.replicateCol Unit (fun _ => (1 : E.K)) * Matrix.replicateRow Unit a with w357003
  have hM : ∀ i j, w854558 (G^[3] h) E.y (M i j) := by
    intro i j
    have e : M i j = (if i = j then 1 else 0) + a j := by
      simp [w357003, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol,
        Matrix.replicateRow]
    rw [e]
    split_ifs
    · exact (w325815 w727006.1 E h1 (ha' j)).1
    · rw [zero_add]; exact w037179 hG (by norm_num) (ha' j)
  have w557112 : w854558 (G^[4] h) E.y M.det := by
    have := (w727006.2.1 E (G^[3] h) (Fin n)).2 M (by simpa using hn.trans (hG.w016201 3 h)) hM
    rwa [← Function.iterate_succ_apply' G 3 h] at this
  have w107972 : M.det = 1 + ∑ i, a i := by
    rw [w357003, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct]
  have hs : ∑ i, a i = M.det + -1 := by rw [w107972]; ring
  rw [hs]
  exact (w325815 w727006.1 E w557112 (w037179 hG (by norm_num) hm1)).1

end w991617

section w874488
variable {G : ℕ → ℕ}

private abbrev w328027 (X : w289150) {g : ℕ} (hX : X.v074912 g) : w198150 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX.indep

private theorem w552000 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w666759 (X : w289150) {g g' : ℕ} (h : g ≤ g') (hX : X.v074912 g) : X.v074912 g' :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans h, fun j => w968506 h (hX.size.1 j),
    fun l => w968506 h (hX.size.2.1 l), fun i => w968506 h (hX.size.2.2 i)⟩

private theorem w594278 (X : w289150) {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.w131981 g e J) : X.w131981 g' e' J := by
  obtain ⟨hs, ⟨hw, hT⟩, ⟨w513829, hc⟩, hgen⟩ := hX
  have w632629 : 0 ≤ J := (Nat.cast_nonneg _).trans w513829
  have hgg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) w632629
  have hee : (e' : ℝ) ≤ e := by exact_mod_cast he
  exact ⟨w666759 X hg hs, ⟨fun l => (hw l).trans hgg, fun i => (hT i).trans hgg⟩,
    ⟨hee.trans w513829, fun k => (mul_le_mul_of_nonneg_right hee (w552000 _)).trans (hc k)⟩,
    fun f hf => hgen f (w968506 he hf)⟩

private theorem w293963 (X : w289150) {g : ℕ} {κ κ' : Type} {v : κ → Derivation ℚ X.K X.K}
    (w573381 : X.w026923 g v) {e : κ' → κ} (he : Function.Injective e) : X.w026923 g (fun x => v (e x)) :=
  ⟨fun a => w573381.1 (e a), w573381.2.1.comp e he, fun a i => w573381.2.2 (e a) i⟩

private theorem w959367 (hG : w767388 G) (w727006 : v074912.v602443 G) (X : w289150) {g n : ℕ}
    (hX : X.v074912 g) (hn : n ≤ g) (D : Derivation ℚ X.K X.K) (f γ : Fin n → X.K)
    (hf : ∀ i, w854558 g X.y (f i))
    (hγ : ∀ i, w854558 g X.y (γ i)) (hD : ∀ i, w854558 (G g) X.y (D (f i))) :
    w854558 (G^[8] g) X.y (w563317 f γ D) := by
  have w220495 : ∀ i, w854558 (G^[3] g) X.y (γ i * (D (f i) / f i)) := by
    intro i
    have hinv := (w325815 (i := 0) w727006.1 (w328027 X hX) (hf i) (hf i)).2.2.2
    have hq := (w325815 (i := 1) w727006.1 (w328027 X hX) (hD i) hinv).2.1
    rw [div_eq_mul_inv]
    exact (w325815 (i := 2) w727006.1 (w328027 X hX) (w037179 hG (i := 0) (by norm_num) (hγ i)) hq).2.1
  have := w634242 hG w727006 (w328027 X hX) (hn.trans (hG.w016201 3 g)) _ w220495
  rwa [← Function.iterate_add_apply] at this

private theorem w034034 (hG : w767388 G) (w727006 : v074912.v602443 G) (X : w289150) {g n : ℕ}
    (hX : X.v074912 g) (hn : n ≤ g) (x y : Derivation ℚ X.K X.K) (f γ : Fin n → X.K)
    (hf : ∀ i, w854558 g X.y (f i))
    (hx : ∀ i, w854558 (G g) X.y (x (f i)) ∧ w854558 (G g) X.y (x (γ i)))
    (hy : ∀ i, w854558 (G g) X.y (y (f i)) ∧ w854558 (G g) X.y (y (γ i))) :
    w854558 (G^[10] g) X.y (w893584 f γ x y) := by
  have w220495 : ∀ i,
      w854558 (G^[5] g) X.y (y (γ i) * (x (f i) / f i) - x (γ i) * (y (f i) / f i)) := by
    intro i
    have hinv := (w325815 (i := 0) w727006.1 (w328027 X hX) (hf i) (hf i)).2.2.2
    have w255491 := (w325815 (i := 1) w727006.1 (w328027 X hX) (hx i).1 hinv).2.1
    have w566506 := (w325815 (i := 1) w727006.1 (w328027 X hX) (hy i).1 hinv).2.1
    have hp := (w325815 (i := 2) w727006.1 (w328027 X hX)
      (w037179 hG (i := 1) (by norm_num) (hy i).2) w255491).2.1
    have hp' := (w325815 (i := 2) w727006.1 (w328027 X hX)
      (w037179 hG (i := 1) (by norm_num) (hx i).2) w566506).2.1
    have hn' := (w325815 (i := 3) w727006.1 (w328027 X hX) hp' hp').2.2.1
    rw [div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg]
    exact (w325815 (i := 4) w727006.1 (w328027 X hX) (w037179 hG (by norm_num) hp) hn').1
  have := w634242 hG w727006 (w328027 X hX) (hn.trans (hG.w016201 5 g)) _ w220495
  rwa [← Function.iterate_add_apply] at this

open Classical in
private def w281534 (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type}
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : Φ → κ → ℚ :=
  fun f => if X.w806907 E w f then X.row v f else 0

private theorem w323791 (X : w289150) {E : Finset Nat.Primes} {Φ : Finset X.K}
    {κ : Type} {v : κ → Derivation ℚ X.K X.K} {w : Option Nat.Primes} {f : X.K} (hf : f ∈ Φ)
    (h : X.w806907 E w f) (a : κ) : w281534 X E Φ v w ⟨f, hf⟩ a = X.z.val (v a f / f) := by
  simp [w281534, h, w289150.row]

private theorem w618740 (X : w289150) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ κ' : Type}
    [Fintype κ'] [DecidableEq κ'] (v : κ → Derivation ℚ X.K X.K) (e : κ' → κ)
    (w : Option Nat.Primes) :
    X.w497895 E Φ (fun x => v (e x)) w =
      v542752 (v485645 w) (fun f => w281534 X E Φ v w f ∘ e) := by
  unfold w289150.w497895
  congr 1
  funext f
  unfold w281534
  split_ifs <;> rfl

private theorem w206409 {K : Type} [Field K] (z : v294081 K ℚ) {n : ℕ}
    (a p q p' q' : Fin n → K) (ha : ∀ k, a k ∈ z.A) (hp : ∀ k, p k ∈ z.A) (hq : ∀ k, q k ∈ z.A)
    (hp' : ∀ k, p' k ∈ z.A)
    (hq' : ∀ k, q' k ∈ z.A) :
    z.val (∑ k, a k * (p k * q k - p' k * q' k)) =
      ∑ k, z.val (a k) * (z.val (p k) * z.val (q k) - z.val (p' k) * z.val (q' k)) := by
  have hm : ∀ k, p k * q k ∈ z.A := fun k => z.A.mul_mem (hp k) (hq k)
  have hm' : ∀ k, p' k * q' k ∈ z.A := fun k => z.A.mul_mem (hp' k) (hq' k)
  rw [v082918 z _ _ fun k _ => z.A.mul_mem (ha k) (z.A.sub_mem (hm k) (hm' k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [v939105 z (ha k) (z.A.sub_mem (hm k) (hm' k)), v701206 z (hm k) (hm' k),
    v939105 z (hp k) (hq k), v939105 z (hp' k) (hq' k)]

end w874488

theorem w899826 : w864908 := by
  intro w683356 w743221 bracket G G' hGG' w727006 values w406510 w412403 w382262 w507665 X E Φ g n r c
    f₀ γ₀ b t Λ J w262821 hΦ hb hn hsize w846707 hinv w441061 hlast w062432 w557112 hloc
  classical
  have hG : w767388 G := hGG'.1
  obtain ⟨w618899, hnon, -⟩ := w683356
  have w240261 : X.v074912 g := w262821.1
  have w441847 : ∀ k, k ≤ 98 → G (G^[k] g) ≤ G' g := fun k hk =>
    hGG'.le (i := k + 1) (by rw [Function.iterate_succ_apply']) (by omega)
  have mem : ∀ k, k ≤ 98 → ∀ x, w854558 (G^[k] g) X.y x → x ∈ X.z.A := fun k hk x hx =>
    w262821.2.2.2 x (w968506 ((hG.v269580 _).le.trans (w441847 k hk)) hx)
  have nz : ∀ k, k ≤ 98 → ∀ x, w854558 (G^[k] g) X.y x → x ≠ 0 → X.z.val x ≠ 0 :=
    fun k hk x hx hx0 =>
      ((values X (G^[k] g) J).2 (w594278 X (hG.w016201 k g) (w441847 k hk) w262821) x hx).1 hx0
  have hR : X.w131981 g (G g) J := w594278 X le_rfl (w441847 0 (by norm_num)) w262821
  have hD := w406510 X g _ b w240261 hb
  have hcard : r + c + 1 ≤ g := by
    have h1 := hD.1
    have h2 := w240261.card_le
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1
    omega
  have w292343 : ∀ z x, w854558 g X.y x → w854558 (G g) X.y (b z x) := hD.2.1
  have w392263 : ∀ f ∈ Φ, w854558 g X.y f := hΦ.1.2
  have hq : ∀ z f, f ∈ Φ → b z f / f ∈ X.z.A := fun z f hf =>
    (v834441 X.z X.isLocal (mem 1 (by norm_num) _ (w292343 z f (w392263 f hf)))
      (mem 0 (by norm_num) _ (w392263 f hf)) (nz 0 (by norm_num) _ (w392263 f hf) (hΦ.2.1 f hf))).1
  have hb₁ : X.w026923 g fun x : Fin r ⊕ Fin c => b (.inl x) := w293963 X hb Sum.inl_injective
  have hu : X.w026923 g fun a : Fin r => b (.inl (.inl a)) :=
    w293963 X hb (Sum.inl_injective.comp Sum.inl_injective)
  have w151294 := w412403 X E Φ g _ b J hR hΦ hb
  have V₁ := w412403 X E Φ g _ (fun x : Fin r ⊕ Fin c => b (.inl x)) J hR hΦ hb₁
  have V₀ := w412403 X E Φ g _ (fun a : Fin r => b (.inl (.inl a))) J hR hΦ hu
  set N₁ : ℝ := ((G (Fintype.card Φ + Fintype.card (Fin r ⊕ Fin c) + Fintype.card Unit +
    Fintype.card (Fin n)) : ℕ) : ℝ) with hN₁
  set N₂ : ℝ := ((G (Fintype.card Φ + Fintype.card (Fin r) + Fintype.card (Fin c) +
    Fintype.card (Fin n ⊕ Fin n)) : ℕ) : ℝ) with hN₂
  have hy₁ : t * X.z.val (w563317 f₀ γ₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero w846707 (nz 8 (by norm_num) _ (w959367 hG w727006 X w240261 hn _ f₀ γ₀
      (fun i => (hsize i).1) (fun i => (hsize i).2) fun i => w292343 _ _ (hsize i).1) hlast)
  set M : Matrix (Fin c) (Fin c) X.K :=
    Matrix.of fun a a' => w563317 f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆ with w357003
  have w180726 : ∀ a a', w854558 (G^[10] g) X.y (M a a') := by
    intro a a'
    rw [w357003, Matrix.of_apply, bracket _ _ f₀ γ₀ _ _ (w441061 (.inr a)) (w441061 (.inr a'))]
    exact w034034 hG w727006 X w240261 hn _ _ f₀ γ₀ (fun i => (hsize i).1)
      (fun i => ⟨w292343 _ _ (hsize i).1, w292343 _ _ (hsize i).2⟩)
      (fun i => ⟨w292343 _ _ (hsize i).1, w292343 _ _ (hsize i).2⟩)
  have hMdet : w854558 (G^[11] g) X.y M.det := by
    have := (w727006.2.1 (w328027 X w240261) (G^[10] g) (Fin c)).2 M
      (by simpa using (show c ≤ g by omega).trans (hG.w016201 10 g)) w180726
    rwa [← Function.iterate_succ_apply' G 10 g] at this
  have w573474 : X.z.val M.det = (M.map X.z.val).det :=
    w722807 X.z M fun a a' => mem 10 (by norm_num) _ (w180726 a a')
  have hy₂ : t ^ c * (M.map X.z.val).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ w846707) (w573474 ▸ nz 11 (by norm_num) _ hMdet w557112)
  have w025473 : ∀ w, ∃ f γ : Fin n → X.K, (∀ x, w563317 f γ (b x) = w563317 f₀ γ₀ (b x)) ∧
      (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
      (∀ k, f k ∈ Φ ∧ X.w806907 E w (f k) ∧ γ k ∈ X.z.A) ∧ ∃ l, γ l ≠ 0 ∧ X.z.val (γ l) ≠ 0 ∧
        t * X.z.val (γ l) ≠ 0 ∧ v485645 w (t * X.z.val (γ l)) ≤ bound (-Λ) w ∧
        ∀ k, v485645 w (t * X.z.val (γ k)) ≤ v485645 w (t * X.z.val (γ l)) := by
    intro w
    obtain ⟨f, γ, w535100, w775088, w683248⟩ := hloc w
    obtain ⟨k₀, hk₀⟩ : ∃ k, γ k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hlast
      rw [← w535100]
      simp [w563317, hcon]
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun k => v485645 w (t * X.z.val (γ k)))
      ⟨k₀, Finset.mem_univ _⟩
    have hle : ∀ k, v485645 w (t * X.z.val (γ k)) ≤ v485645 w (t * X.z.val (γ l)) := fun k =>
      hl k (Finset.mem_univ _)
    have hρ : t * X.z.val (γ l) ≠ 0 := by
      intro h0
      have h := hle k₀
      rw [h0, map_zero] at h
      exact mul_ne_zero w846707 (nz 0 (by norm_num) _ (w683248 k₀).2.2.1 hk₀)
        ((v485645 w).eq_zero.1 (le_antisymm h ((v485645 w).nonneg _)))
    have w718564 : γ l ≠ 0 := fun h0 => hρ (by rw [h0, v767216, mul_zero])
    exact ⟨f, γ, w535100, w775088, fun k => ⟨(w683248 k).1, (w683248 k).2.1, mem 0 (by norm_num) _ (w683248 k).2.2.1⟩,
      l, w718564, nz 0 (by norm_num) _ (w683248 l).2.2.1 w718564, hρ, by rw [w618899]; exact (w683248 l).2.2.2, hle⟩
  have w013658 : ∀ w, w440787 w (t * X.z.val (w563317 f₀ γ₀ (b (.inr ())))) *
      X.w497895 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ≤
        w542240 (v485645 w) N₁ * bound (-Λ) w ^ 1 * X.w497895 E Φ b w := by
    intro w
    obtain ⟨f, γ, w535100, -, w683248, l, -, -, hρ, w759598, hle⟩ := w025473 w
    have hsum : ∀ z, ∑ k, t * X.z.val (γ k) * w281534 X E Φ b w ⟨f k, (w683248 k).1⟩ z =
        t * X.z.val (w563317 f₀ γ₀ (b z)) := by
      intro z
      rw [← w535100 z, w563317, v082918 X.z _ _ fun k _ => X.z.A.mul_mem (w683248 k).2.2 (hq z _ (w683248 k).1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [w323791 X (w683248 k).1 (w683248 k).2.1,
        v939105 X.z (w683248 k).2.2 (hq z _ (w683248 k).1)]
      ring
    have h := w314856 (v485645 w) N₁
      (fun A c' l' => w382262 Φ (Fin r ⊕ Fin c) Unit (Fin n) ℚ (v485645 w) A c' l')
      (w281534 X E Φ b w) (fun k => t * X.z.val (γ k)) (fun k => ⟨f k, (w683248 k).1⟩) _ _
      (w151294.1 w).1 hρ hle w759598 (fun a => (hsum (.inl a)).trans (by rw [w441061 a, v767216, mul_zero]))
    rw [hsum (.inr ())] at h
    have e₁ : X.w497895 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w =
        v542752 (v485645 w) (fun α => w281534 X E Φ b w α ∘ Sum.inl) :=
      w618740 X E Φ b Sum.inl w
    rw [pow_one, ← w618899, e₁]
    exact h
  have w301583 : ∀ w, w440787 w (t ^ c * (M.map X.z.val).det) *
      X.w497895 E Φ (fun a : Fin r => b (.inl (.inl a))) w ^ 2 ≤
        w542240 (v485645 w) N₂ * bound (-Λ) w ^ c *
          X.w497895 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ^ 2 := by
    intro w
    obtain ⟨f, γ, w535100, w775088, w683248, l, w718564, w013595, hρ, w759598, hle⟩ := w025473 w
    have w083854 : 0 < v485645 w (t * X.z.val (γ l)) := (v485645 w).pos hρ
    set R := w281534 X E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w with w726349
    have w867506 : ∀ k, γ k / γ l ∈ X.z.A ∧ X.z.val (γ k / γ l) = X.z.val (γ k) / X.z.val (γ l) :=
      fun k => v834441 X.z X.isLocal (w683248 k).2.2 (w683248 l).2.2 w013595
    have w944098 : ∀ k, 1 + γ k / γ l ∈ X.z.A ∧ X.z.val (1 + γ k / γ l) = 1 + X.z.val (γ k / γ l) :=
      fun k => ⟨X.z.A.add_mem X.z.A.one_mem (w867506 k).1,
        by rw [v854966 X.z X.z.A.one_mem (w867506 k).1, v511997]⟩
    have w009678 : ∀ k, ¬ X.w806907 E w (γ k / γ l) → (∃ q, w = some q) ∧ 1 + γ k / γ l ∈ Φ ∧
        X.w806907 E w (1 + γ k / γ l) ∧ 1 + γ k / γ l ≠ 0 := by
      intro k hna
      simp only [w289150.w806907, not_forall] at hna
      obtain ⟨q, hwq, -, hne1⟩ := hna
      subst hwq
      have e : t * X.z.val (γ k) = t * X.z.val (γ l) * X.z.val (γ k / γ l) := by
        rw [(w867506 k).2]; field_simp
      have hg1 : v485645 (some q) (X.z.val (γ k / γ l)) ≤ 1 := by
        have h := hle k
        rw [e, map_mul] at h
        exact (mul_le_iff_le_one_right w083854).1 h
      have hlt : v485645 (some q) (X.z.val (γ k / γ l)) < 1 :=
        lt_of_le_of_ne hg1 (by rw [w618899]; exact hne1)
      have h1 : v485645 (some q) (X.z.val (1 + γ k / γ l)) = 1 := by
        rw [(w944098 k).2]; exact w404738 (hnon q) hlt
      have w183632 : 1 + γ k / γ l ≠ 0 := by
        intro h0; rw [h0, v767216, map_zero] at h1; exact zero_ne_one h1
      refine ⟨⟨q, rfl⟩, ((w775088 k l).2.resolve_left w183632), ?_, w183632⟩
      intro q' hq' _
      cases hq'
      rw [← w618899]; exact h1
    obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → Fin 3, χ = fun k =>
        if γ k / γ l = 0 then 0 else if X.w806907 E w (γ k / γ l) then 1 else 2 := ⟨_, rfl⟩
    have w869464 : ∀ k, (χ k = 0 ∧ γ k / γ l = 0) ∨
        (χ k = 1 ∧ γ k / γ l ≠ 0 ∧ X.w806907 E w (γ k / γ l)) ∨
        (χ k = 2 ∧ γ k / γ l ≠ 0 ∧ ¬ X.w806907 E w (γ k / γ l)) := by
      intro k; subst hχ
      by_cases h0 : γ k / γ l = 0
      · exact Or.inl ⟨by simp [h0], h0⟩
      · by_cases h1 : X.w806907 E w (γ k / γ l)
        · exact Or.inr (Or.inl ⟨by simp [h0, h1], h0, h1⟩)
        · exact Or.inr (Or.inr ⟨by simp [h0, h1], h0, h1⟩)
    have ex := fun k => w285252 f (fun k => γ k / γ l) χ k
    set e := w179055 (fun k => γ k / γ l) χ with w768611
    set φ := w315724 f (fun k => γ k / γ l) χ with w121837
    have h0 : ∀ k, χ k = 0 → γ k / γ l = 0 := fun k h => by
      rcases w869464 k with ⟨_, hg⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · exact hg
      · exact absurd (h.symm.trans h') (by decide)
      · exact absurd (h.symm.trans h') (by decide)
    have h1 : ∀ k, χ k = 1 → γ k / γ l ≠ 0 := fun k h => by
      rcases w869464 k with ⟨h', -⟩ | ⟨_, hg, -⟩ | ⟨h', -⟩
      · exact absurd (h.symm.trans h') (by decide)
      · exact hg
      · exact absurd (h.symm.trans h') (by decide)
    have h2 : ∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + γ k / γ l ≠ 0 := fun k c0 c1 => by
      rcases w869464 k with ⟨h', -⟩ | ⟨h', -⟩ | ⟨_, -, hna⟩
      · exact absurd h' c0
      · exact absurd h' c1
      · exact (w009678 k hna).2.2.2
    have hφ' : ∀ k, φ k ∈ Φ ∧ X.w806907 E w (φ k) := by
      intro k
      rcases w869464 k with ⟨h, -⟩ | ⟨h, hg, ha⟩ | ⟨h, -, hna⟩
      · rw [((ex k).1 h).2]; exact ⟨(w683248 k).1, (w683248 k).2.1⟩
      · rw [((ex k).2.1 h).2]; exact ⟨(w775088 k l).1.resolve_left hg, ha⟩
      · rw [((ex k).2.2 h).2]; exact ⟨(w009678 k hna).2.1, (w009678 k hna).2.2.1⟩
    have w703266 : ∀ k, e k ∈ X.z.A := by
      intro k
      rcases w869464 k with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [((ex k).1 h).1]; exact X.z.A.zero_mem
      · rw [((ex k).2.1 h).1]; exact (w867506 k).1
      · rw [((ex k).2.2 h).1]; exact (w944098 k).1
    have w772803 : ∀ k, γ l * e k ∈ X.z.A := fun k => X.z.A.mul_mem (w683248 l).2.2 (w703266 k)
    have w579527 : ∀ k, v485645 w (t * X.z.val (γ l * e k)) ≤ v485645 w (t * X.z.val (γ l)) := by
      intro k
      rcases w869464 k with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, -, hna⟩
      · rw [((ex k).1 h).1, mul_zero, v767216, mul_zero, map_zero]; exact w083854.le
      · rw [((ex k).2.1 h).1, mul_div_cancel₀ _ w718564]; exact hle k
      · obtain ⟨⟨q, hq'⟩, -⟩ := w009678 k hna
        rw [((ex k).2.2 h).1, mul_add, mul_one, mul_div_cancel₀ _ w718564,
          v854966 X.z (w683248 l).2.2 (w683248 k).2.2, mul_add]
        subst hq'
        exact ((hnon q) _ _).trans (max_le le_rfl (hle k))
    have he : ∀ k (D : Derivation ℚ X.K X.K), D (γ k / γ l) = e k * (D (φ k) / φ k) := fun k D =>
      w327282 f (fun k => γ k / γ l) χ k (h0 k) (h1 k) (h2 k) D
    have hmem : ∀ x y : Fin r ⊕ Fin c,
        ⁅b (.inl x), b (.inl y)⁆ ∈ Submodule.span X.K (Set.range b) := fun x y =>
      hinv _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
    have w878407 : ∀ x, w563317 f γ (b (.inl x)) = 0 := fun x => (w535100 _).trans (w441061 x)
    have w897961 : ∀ k x, R ⟨f k, (w683248 k).1⟩ x = X.z.val (b (.inl x) (f k) / f k) := fun k x =>
      w323791 X (w683248 k).1 (w683248 k).2.1 x
    have w486851 : ∀ k x, R ⟨φ k, (hφ' k).1⟩ x = X.z.val (b (.inl x) (φ k) / φ k) := fun k x =>
      w323791 X (hφ' k).1 (hφ' k).2 x
    have hB : ∀ x y : Fin r ⊕ Fin c,
        ∑ k, (t * X.z.val (γ l * e k) * R ⟨f k, (w683248 k).1⟩ x * R ⟨φ k, (hφ' k).1⟩ y -
          t * X.z.val (γ l * e k) * R ⟨φ k, (hφ' k).1⟩ x * R ⟨f k, (w683248 k).1⟩ y) =
        t * X.z.val (w563317 f₀ γ₀ ⁅b (.inl x), b (.inl y)⁆) := by
      intro x y
      rw [← w800737 w535100 (hmem x y),
        w800270 bracket f γ e φ w718564 he _ _ (w878407 x) (w878407 y),
        w206409 X.z _ _ _ _ _ w772803 (fun k => hq _ _ (w683248 k).1) (fun k => hq _ _ (hφ' k).1)
          (fun k => hq _ _ (hφ' k).1) (fun k => hq _ _ (w683248 k).1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [w897961, w897961, w486851, w486851]
      ring
    have h := w768656 (v485645 w) N₂
      (fun A c' l' r' => w507665 Φ (Fin r) (Fin c) (Fin n ⊕ Fin n) ℚ (v485645 w) A c' l' r')
      R (fun k => t * X.z.val (γ l * e k)) (fun k => ⟨f k, (w683248 k).1⟩) (fun k => ⟨φ k, (hφ' k).1⟩)
      _ _ (V₁.1 w).1 hρ w579527 w759598
      (fun a x => ⟨(hB (.inl a) x).trans (by rw [w062432 a x, v767216, mul_zero]),
        (hB x (.inl a)).trans
          (by rw [← lie_skew, w959428, w062432 a x, neg_zero, v767216, mul_zero])⟩)
    have w841431 : (Matrix.of fun a a' : Fin c =>
        ∑ k, (t * X.z.val (γ l * e k) * R ⟨f k, (w683248 k).1⟩ (.inr a) * R ⟨φ k, (hφ' k).1⟩ (.inr a') -
          t * X.z.val (γ l * e k) * R ⟨φ k, (hφ' k).1⟩ (.inr a) * R ⟨f k, (w683248 k).1⟩ (.inr a'))) =
        t • M.map X.z.val := by
      ext a a'
      rw [Matrix.of_apply, hB (.inr a) (.inr a')]
      rfl
    rw [w841431, Matrix.det_smul, Fintype.card_fin] at h
    have e₀ : X.w497895 E Φ (fun a : Fin r => b (.inl (.inl a))) w =
        v542752 (v485645 w) (fun α => R α ∘ Sum.inl) :=
      w618740 X E Φ (fun x => b (.inl x)) Sum.inl w
    rw [← w618899, e₀]
    exact h
  have lin := w743221 (fun w => X.w497895 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w)
    (fun w => X.w497895 E Φ b w) (-Λ) N₁ 1 _ hy₁ V₁.2.1 w151294.2.1
    fun w => ⟨(V₁.1 w).1, (w151294.1 w).1, w013658 w⟩
  have w747341 := w743221 (fun w => X.w497895 E Φ (fun a : Fin r => b (.inl (.inl a))) w ^ 2)
    (fun w => X.w497895 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ^ 2) (-Λ) N₂ c _ hy₂
    (V₀.2.1.subset fun w hw =>
      right_ne_zero_of_mul (by rwa [Function.mem_support, Real.log_pow] at hw))
    (V₁.2.1.subset fun w hw =>
      right_ne_zero_of_mul (by rwa [Function.mem_support, Real.log_pow] at hw))
    fun w => ⟨pow_pos (V₀.1 w).1 2, pow_pos (V₁.1 w).1 2, w301583 w⟩
  simp only [Real.log_pow] at w747341
  rw [← mul_finsum, ← mul_finsum] at w747341
  have h4 : 4 * g ≤ G^[2] g := by
    have h1 : g + g ≤ G^[1] g := hG.v707039 (i := 0) le_rfl le_rfl
    have h2 : g + g + (g + g) ≤ G^[2] g := hG.v707039 (i := 1) h1 h1
    omega
  have w140745 : Fintype.card Φ ≤ g := by rw [Fintype.card_coe]; exact hΦ.1.1
  have hN : 2 * N₁ + N₂ ≤ G' g := by
    have a₁ : G (Fintype.card Φ + Fintype.card (Fin r ⊕ Fin c) + Fintype.card Unit +
        Fintype.card (Fin n)) ≤ G^[3] g := hG.v073861 (i := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    have a₂ : G (Fintype.card Φ + Fintype.card (Fin r) + Fintype.card (Fin c) +
        Fintype.card (Fin n ⊕ Fin n)) ≤ G^[3] g := hG.v073861 (i := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    have s₁ := hG.v707039 a₁ a₁
    have s₂ := hG.v707039 (i := 4) s₁ (hG.up a₂ (by norm_num))
    have := hGG'.le s₂ (by norm_num)
    rw [hN₁, hN₂]
    exact_mod_cast (show 2 * _ + _ ≤ G' g by omega)
  unfold w289150.w907786
  push_cast at lin w747341
  linarith

end w439130.V.w214750.v131027
