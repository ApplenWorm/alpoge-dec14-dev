module
public import P.M37561
public import P.M72239
public import P.M06366

@[expose] public section

noncomputable section
namespace w439130.w329409.w461013
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328
open w439130.w056610 w439130.w056610.w752253

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {a : K} {g g' : ℕ}
    (h : w854558 g y a) (hg : g ≤ g') : w854558 g' y a := by
  obtain ⟨H, hH, ⟨h₁, h₂⟩, hz⟩ := h
  exact ⟨H, hH, ⟨h₁.trans hg, h₂.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem w306198 {σ K : Type} [Field K] {p : MvPolynomial σ ℤ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : K) (x : σ → K) :
    aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have w795580 := hp (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hd : ∑ i ∈ s.support, s i = d := by
    rw [← w795580]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hd]
  ring

theorem w154850 (P : Pair) (b : Fin (P.M + 1)) (j : Fin P.r) :
    aeval (fun i => P.x i / P.x b) (P.g j) = (P.x b)⁻¹ ^ P.deg j * aeval P.x (P.g j) := by
  rw [← w306198 (P.homogeneous j)]
  simp only [div_eq_inv_mul]

theorem w770396 (P : Pair) {g : ℕ} (hg : 1 ≤ g) (i b : Fin (P.M + 1)) :
    w913216 g P.x (P.x i / P.x b) := by
  have hX : ∀ l : Fin (P.M + 1), v992012 g (X l : MvPolynomial (Fin (P.M + 1)) ℤ) := fun l =>
    ⟨by simpa using hg, by simp [support_X, coeff_X, Nat.one_le_two_pow]⟩
  exact ⟨X i, X b, hX i, hX b, by simpa using P.x_ne b, by simp [mul_div_cancel₀ _ (P.x_ne b)]⟩

theorem w968304 (P : Pair) {g : ℕ} (b : Fin (P.M + 1)) {j : Fin P.r}
    (hj : v992012 g (P.g j)) (w713276 : aeval P.x (P.g j) ≠ 0) :
    w913216 g P.x (aeval (fun i => P.x i / P.x b) (P.g j)) := by
  have w795580 : P.deg j ≤ g := by
    rw [← (P.homogeneous j).totalDegree fun h => w713276 (by simp [h])]
    exact hj.1
  refine ⟨P.g j, X b ^ P.deg j, hj, ⟨by simpa using w795580, ?_⟩,
    by simpa using pow_ne_zero _ (P.x_ne b), ?_⟩
  · simp [X_pow_eq_monomial, support_monomial, Nat.one_le_two_pow]
  · rw [w154850, map_pow, aeval_X, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (P.x_ne b)), one_mul]

theorem w405140 {G : ℕ → ℕ} (hG : w767388 G) (w727006 : v074912.v602443 G)
    (alg : w281902 G) (unit : w219635 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) (O : ValuationSubring P.K)
    (b : Fin (P.M + 1)) (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O)
    (q : PrimeSpectrum (P.w667821 b))
    (hq : ∀ s : P.w667821 b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1)
    (v : Fin P.n → P.K) (w573381 : P.w965591 v ≠ 0)
    (hbound : ∀ i a, w854558 (G (G (G g))) (P.x ∘ T) a → w586702 P v i a / a ∈ O)
    (w : Fin P.n → P.K) (hw : ∀ l, P.w000290 b q (w l)) :
    P.w965591 w / P.w965591 v ∈ O := by
  classical
  let φ : P.K →ₐ[ℚ] AlgebraicClosure P.K := IsScalarTower.toAlgHom ℚ P.K (AlgebraicClosure P.K)
  obtain ⟨O', w494166⟩ := w909166 O
  have w703352 := w828921 hP
  let E : w198150 := ⟨AlgebraicClosure P.K, Fin P.n, algebraMap P.K _ ∘ P.x ∘ T, w703352.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  let E₀ : w198150 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  obtain ⟨j₀, w095346⟩ := P.proper
  have hr : 1 ≤ P.r := Fin.pos j₀
  have hM : P.M + 1 ≤ g := by have := hP.1; omega
  have hn : P.n ≤ g := by
    have hinj : Function.Injective T := fun a c h => hP.2.1.injective (by simp [h])
    have := Fintype.card_le_of_injective T hinj
    simp only [Fintype.card_fin] at this
    omega
  have hg₁ : g ≤ G g := (hG.v269580 g).le
  have hg₂ : G g ≤ G (G g) := hG.1 hg₁
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = algebraMap P.K _ q from (map_ratCast _ q).symm, w494166]
    exact hQ q
  have hsize : ∀ a, w913216 g P.x a → w854558 (G g) E.y (algebraMap P.K _ a) := fun a ha =>
    (w851692 _ _ _).2 ((w727006.2.1 E₀ g (Fin (P.M + 1))).1 P.x a hP.2.2.1 ha)
  have w977455 : E.w889322 (G (G g)) (algebraMap P.K E.K ∘ P.x) := by
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩
    exact (w851692 _ _ _).2 (w968506 (hP.2.2.1 l) (hg₁.trans hg₂))
  let A : Set E.K := Set.range fun i => algebraMap P.K _ (P.x i / P.x b)
  let h₀ : P.K := aeval (fun i => P.x i / P.x b) (P.g j₀)
  have hA : ∀ c ∈ P.w667821 b, algebraMap P.K E.K c ∈ Algebra.adjoin ℚ A := by
    intro c hc
    have : Algebra.adjoin ℚ A = (P.w667821 b).map φ := by
      rw [Pair.w667821, AlgHom.map_adjoin, ← Set.range_comp]
      rfl
    rw [this]
    exact Subalgebra.mem_map.2 ⟨c, hc, rfl⟩
  have hh₀ : h₀ ∈ P.w667821 b := by
    change aeval _ (P.g j₀) ∈ _
    induction P.g j₀ using MvPolynomial.induction_on with
    | C a => simp
    | add p p' hp hp' => simp only [map_add]; exact add_mem hp hp'
    | mul_X p i hp => simpa using mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w318764 : ∀ a ∈ insert (algebraMap P.K E.K h₀) A, w854558 (G g) E.y a ∧ a ∈ O' := by
    rintro a (rfl | ⟨i, rfl⟩)
    · exact ⟨hsize _ (w968304 P b (hP.2.2.2 j₀) w095346),
        (w494166 _).2 (w764936 P O b hQ hx hh₀)⟩
    · exact ⟨hsize _ (w770396 P (by omega) i b), (w494166 _).2 (hx i)⟩
  have w713276 : algebraMap P.K E.K h₀ ≠ 0 := by
    rw [ne_eq, map_eq_zero, show h₀ = _ from w154850 P b j₀]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (P.x_ne b))) w095346
  have key : ∀ l i, w586702 P v i (w l) / w l ∈ O := by
    intro l i
    obtain ⟨D, hD⟩ := w125230 (w586702 P v i)
    have w028606 : w014991 E O' False D (gen (algebraMap P.K E.K ∘ P.x)) (G (G (G g))) := by
      intro a ha hs
      obtain ⟨a₀, rfl⟩ := w317250 P ha
      refine ⟨?_, fun h => h.elim⟩
      rw [hD, ← map_div₀, O'.valuation_le_one_iff, w494166]
      exact hbound i a₀ ((w851692 _ _ _).1 hs)
    have hB₂ : w014991 E O' False D Set.univ (G (G g)) := fun a _ ha =>
      alg E O' (G (G g)) (Fin (P.M + 1)) (algebraMap P.K E.K ∘ P.x) hQ' w977455 False D w028606 a
        (w705369 P a) ha
    obtain ⟨N, ⟨s, hs, w221939⟩, ⟨s', hs', w585332⟩⟩ := (hw l).2 j₀
    have hu := unit E O' (G g) A (algebraMap P.K E.K h₀) (algebraMap P.K E.K (w l))
      (algebraMap P.K E.K s) (algebraMap P.K E.K s') N D hQ' w703352
      (by simp only [E, Fintype.card_fin]; omega) w318764 w713276
      (w667350 w494166 (hq s hs))
      (w667350 w494166 (hq s' hs')) ?_ hB₂
    · rwa [hD, ← map_div₀, w494166] at hu
    · rintro a (rfl | rfl | rfl | rfl)
      · exact hA _ s.2
      · exact hA _ s'.2
      · rw [← map_pow, ← map_mul, ← map_mul]
        exact hA _ w221939
      · rw [← map_inv₀, ← map_pow, ← map_mul, ← map_mul]
        exact hA _ w585332
  rw [w568049 P v w573381 w, mul_div_assoc, div_self w573381, mul_one]
  let B : Matrix (Fin P.n) (Fin P.n) O := Matrix.of fun l i => ⟨_, key l i⟩
  have hB : (Matrix.of fun l i => w586702 P v i (w l) / w l) = O.subtype.mapMatrix B := by
    ext l i
    rfl
  rw [hB, ← RingHom.map_det]
  exact (Matrix.det B).2

end w439130.w329409.w461013
