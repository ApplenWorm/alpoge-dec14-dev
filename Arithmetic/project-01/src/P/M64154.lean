import P.M61882
import P.M62269
import P.M92043
import P.M14004
import P.M82381

namespace w595962

open CategoryTheory AlgebraicGeometry MvPolynomial Matrix w242173.K

section
open w123946 w217432 v790910

private theorem w925521 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] {e : w340002 →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ} (h : v261831 e Λ f) (y : ι → w340002) :
    ∃ (K : w870640) (_ : NumberField K) (A : w589644 K) (c u : _), (∀ i, y i ∈ K) ∧ w874003 e A c Λ f u := by
  classical
  obtain ⟨s, hs⟩ := w160996 (w371194 h)
  let S : Set w340002 := (s ∪ Finset.univ.image y : Finset w340002)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  obtain ⟨A, c, u, hu⟩ := h.w493826 (IntermediateField.adjoin ℚ S) fun σ hσ => by
    have key : ∀ z z', ∃ w w', w717140 f σ z w ∧ w717140 f σ z' w' ∧ w717140 f σ (z + z') (w + w') := fun z z' => by
      obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ (by simp [S, hx]))) (z, z')
      simp only [map_prod] at k
      have := (w618979 (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
        h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
      exact ⟨_, _, this 0, this 1, this 2⟩
    refine w518172 h (Q := w717140 f σ) (fun z => (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_)
      fun _ _ => id
    obtain ⟨v, v', a', b', k⟩ := key z z'
    rw [w164218 h k, add_sub_add_comm]
    exact add_mem ((w164218 h a').1 a) ((w164218 h b').1 b)
  exact ⟨_, {}, A, c, u, fun i => IntermediateField.subset_adjoin _ _ (by simp [S]), hu⟩

private theorem v623826 {K E ι : Type} [Field K] {Y : Over (Spec (.of K))} [LocallyOfFiniteType Y.hom]
    (c : v209447 Y ι) {σ : K →+* ℂ} {u : E → (spec σ ⟶ Y)} (w069986 : Function.Surjective u) {f : E → ι → ℂ}
    (co : ∀ w, c.w588642 (u w).left (f w)) {z : ℕ → E} (dense : ∀ (Q : MvPolynomial ι ℂ) n, Q.IsHomogeneous n →
      (∀ j, eval (f (z j)) Q = 0) → ∀ w, eval (f w) Q = 0) {O : Y.left.Opens} (w848696 : (O : Set Y.left).Nonempty) :
    ∃ j, ⊤ ≤ (u (z j)).left ⁻¹ᵁ O := by
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ := v896483 σ Y Set.univ O isClosed_univ O.2 (by simpa using w848696)
  obtain ⟨w, rfl⟩ := w069986 P
  obtain ⟨b, hb, unit, -⟩ := co w
  obtain ⟨s, le, hs⟩ := (c.w255389 b).exists_basicOpen_le ⟨_, (hP ⟨default, rfl⟩).2⟩ (hb (Set.mem_univ default))
  obtain ⟨p, hp⟩ := c.gen b s
  let d := (map σ p).totalDegree
  let Q : MvPolynomial ι ℂ := X b * ∑ i ∈ Finset.range (d + 1), X b ^ (d - i) * homogeneousComponent i (map σ p)
  have hQ : Q.IsHomogeneous (1 + d) := (isHomogeneous_X _ b).mul (.sum _ _ _ fun i hi => by
    have := (isHomogeneous_X_pow (R := ℂ) b (d - i)).mul (homogeneousComponent_isHomogeneous i (map σ p))
    rwa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi)] at this)
  have value (v) (k : f v b ≠ 0) : ⊤ ≤ (u v).left ⁻¹ᵁ c.U b ∧
      eval (f v) Q = f v b ^ (1 + d) * ev (u v).left (c.U b) s := by
    obtain ⟨k₁, k₂⟩ := v209447.w588642.w667821 c (co v) b
    refine ⟨k₁.2 k.isUnit, ?_⟩
    have one := (mul_eq_left₀ k).1 (k₂ k.isUnit b).symm
    rw [hp ℂ σ _ (k₁.2 k.isUnit), ← MvPolynomial.eval_map]
    refine (congrArg (eval · Q) (funext (k₂ k.isUnit))).trans ((w310208 hQ _ _).trans ?_)
    conv_rhs => rw [← sum_homogeneousComponent (map σ p)]
    simp only [Q, d, map_mul, map_sum, map_pow, eval_X, one, one_pow, one_mul]
  by_contra! none
  have zero := dense Q _ hQ (fun j => by
    by_cases k : f (z j) b = 0
    · simp [Q, k]
    · rw [(value _ k).2, of_not_not (mt (v838904.w584159 (value _ k).1 s).2 fun m => none j fun y t => le (m t)), mul_zero]) w
  rw [(value w unit.ne_zero).2] at zero
  exact mul_ne_zero (pow_ne_zero _ unit.ne_zero) ((v838904.w584159 hb s).1 fun y _ => Subsingleton.elim default y ▸ hs) zero

end

open w807688

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem w497477 (h : w421579 Ω) {a : V (Fin g)} (k : w443008 Ω a ∈ v610481 Ω) : ∃ l, a = w502884 l := by
  obtain ⟨P, hP⟩ := h.w867373
  obtain ⟨v, w573381⟩ := k
  refine ⟨(v ∘ Sum.inl, v ∘ Sum.inr), P.injective ?_⟩
  rw [hP, ← w573381]
  funext i
  change (fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ fun i => (v i : ℂ)) i = _
  simp [w443008, w502884, w040329, mulVec, dotProduct, one_apply]

private theorem w915747 (h : w421579 Ω) (a : V (Fin g)) : v821038 N Ω a = v779970 N Ω ((N : ℝ) • a) :=
  funext fun b => (w791820 h _ b).symm

private theorem w131862 (h : w421579 Ω) (N₀ : N ≠ 0) (hN : 8 ∣ N) (e : w340002 →+* ℂ) {L : Type} [Field L] [NumberField L]
    {i : L →+* ℂ} {y : w529675 (Fin g) N → L} (hy : v760179 i y (v779970 N Ω 0)) : w123946.v261831 e (v610481 Ω) (w619250 N Ω) := by
  have two : 2 ∣ N := .trans (by decide) hN
  have E := w037338 h (even_iff_two_dvd.2 two) N₀
  obtain ⟨P, hP⟩ := h.w867373
  obtain ⟨κ, w568087, hκ⟩ := hy
  refine ⟨E.1, E.2, E.4, E.3, E.5, fun z n n₀ k => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP] at k
  obtain ⟨l, hl⟩ := w497477 h k
  have alg (b : w529675 (Fin g) 8) : IsAlgebraic ℚ (w071700 8 Ω b / κ) := by
    obtain ⟨m, rfl⟩ := hN
    have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
    let b' : w529675 (Fin g) (8 * m) := (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
      fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩)
    have e₁ : v749107 b' = v749107 b := by
      ext i <;> simp only [b', v749107, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 m₀.ne' : (m : ℝ) ≠ 0)]
    have e₂ : w071700 8 Ω b = κ * i (y b') :=
      Eq.trans (by simp [w791820 h, w071700, v159054, sym, ex, e₁]) (congrFun hκ b')
    rw [e₂, mul_div_cancel_left₀ _ w568087]
    exact (Algebra.IsAlgebraic.isAlgebraic (y b')).algHom i.toRatAlgHom
  choose x hx using fun b => w673185 e (w571688 h w568087 alg (mul_ne_zero N₀ n₀)
    (two.mul_right n) (dvd_mul_right N n) ((N ^ 2 : ℤ) • l) b)
  have e₁ : v422919 (N * n) ((N ^ 2 : ℤ) • l) = (N : ℝ) • a := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
    rw [v422919, w561525.w586524, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp
  refine ⟨(ex (N ^ 2 * (w040329 a.1 ⬝ᵥ w443008 Ω a)))⁻¹ * κ, x, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ (w561525.w714227 _), hP, ← h.w176660, w915747 h, ← e₁]
  exact funext fun b => by rw [Pi.smul_apply, hx, smul_eq_mul, mul_div_cancel₀ _ w568087]

private theorem w867674.w465219 {L : Type} [Field L] [NumberField L] (o : w867674 g N L) (N₀ : N ≠ 0)
    (hN : 8 ∣ N) : ∃ (K : w870640) (_ : NumberField K) (A : w589644 K) (σ : _) (m : ℕ)
      (_ : w095571 A σ g 1 N m) (P : w300491 A (RingHom.id K)), w127876 P := by
  have h := o.w499241
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) hN)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : w340002 →+* ℂ := (IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ)
  have tor := w131862 h N₀ hN e (by simpa using o.w799957 0)
  choose y hy using fun b => w673185 e
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (o.y 1 b)).algHom o.i.toRatAlgHom)
  obtain ⟨K, _, A, c, u, mem, hu⟩ := w925521 tor y
  obtain rfl : dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := w939134 ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.exp tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  obtain ⟨P, hP⟩ := h.w867373
  have rep (v) : w (LinearMap.toMatrix' T.symm.toLinearMap *ᵥ v) = u v := (hT _).trans (congrArg u (by
    rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _))
  have ker (v) : u v = 0 ↔ v ∈ v610481 o.Ω := SetLike.ext_iff.1 hu.ker v
  have co (x) : c.w588642 (u (w443008 o.Ω x)).v207258 (v821038 N o.Ω x) :=
    (hu.co _).smul.2 ⟨Units.mk0 _ (w561525.w714227 _), h.w176660 N x⟩
  have w256622 (j : ℕ) : v821038 N o.Ω (j • (N : ℝ)⁻¹ • o.a) = v779970 N o.Ω (j • o.a) := by
    rw [w915747 h, smul_comm, smul_inv_smul₀ N₁]
  obtain ⟨κ, w568087, hκ⟩ := o.w799957 1
  obtain ⟨Q, -, hQ⟩ := w123946.v209447.w588642.v478784 c (RingHom.id K) (e.comp (algebraMap K w340002))
    (P := (u (w443008 o.Ω ((N : ℝ)⁻¹ • o.a))).hom) (x := fun b => ⟨y b, mem b⟩) ((co _).smul.2 ⟨(Units.mk0 κ w568087)⁻¹, by
      rw [eq_inv_smul_iff, ← one_nsmul ((N : ℝ)⁻¹ • o.a), w256622, hκ]
      exact congrArg (κ • ·) (funext hy)⟩)
  let r := (Fintype.equivFin (w529675 (Fin (dim ⟨A.X, A.grp, A.proper, A.integral⟩)) N)).symm
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, _, ⟨U, t, w, o.Ω, LinearMap.toMatrix' T.symm.toLinearMap,
    ⟨fun j => c.U (r j), fun j i => c.t (r j) (r i), fun j => c.w255389 _, r.iSup_comp.trans c.cover, fun j => c.one _,
      fun i j => c.inf _ _, fun R _ P i j k => c.mul R P _ _ _, fun j s => ?_⟩, fun l x => v821038 N o.Ω x (r l), rfl, hw, h,
    ?_, one_ne_zero, fun v k => (ker v).1 ((rep v).symm.trans k),
    fun v k => (one_nsmul _).trans ((rep v).trans ((ker v).2 k)), fun l => ?_, fun l x k => ?_, fun b => ?_,
    fun x => ?_⟩, Q, fun O w848696 => ?_⟩
  · obtain ⟨p, hp⟩ := c.gen (r j) s
    refine ⟨rename r.symm p, fun R _ e P k => (hp R e P k).trans ?_⟩
    rw [eval₂_rename]
    exact congrArg (eval₂ e · p) (funext fun i => by rw [Function.comp_apply, r.apply_symm_apply]; rfl)
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  · exact ⟨_, differentiable_pi.1 tor.diff (r l), fun a => by
      rw [Nat.cast_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
      exact congrFun (h.w176660 N a) _⟩
  · obtain ⟨n, rfl⟩ := w497477 h ((ker _).1 ((rep _).symm.trans k))
    funext a
    rw [v159054, h.w520184 even, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← w561525.w958366, w561525.w129431]
    convert one_mul _
    convert w561525.w287139
    push_cast
    ring
  · exact Submodule.subset_span ⟨r.symm b, funext fun x => by simp only [r.apply_symm_apply, w915747 h]⟩
  · obtain ⟨j, k₁, k₂, k₃⟩ := co x
    obtain ⟨j, rfl⟩ := r.surjective j
    rw [rep]
    exact ⟨j, k₁, k₂, fun i => k₃ _⟩
  obtain ⟨j, hj⟩ := v623826 c (u := fun x => (u (w443008 o.Ω x)).hom) (fun S => by
      obtain ⟨z, hz⟩ := hu.surj S
      obtain ⟨x, rfl⟩ := P.surjective z
      exact ⟨x, hP ▸ hz⟩) co (z := fun j => j • (N : ℝ)⁻¹ • o.a)
    (fun G n hG k x => w915747 h x ▸ o.dense G n hG (fun j => w256622 j ▸ k j) _) w848696
  have e₁ : v790910.w300491.map A (e.comp (algebraMap K w340002)) (RingHom.comp_id _) Q = u (w443008 o.Ω ((N : ℝ)⁻¹ • o.a)) :=
    v790910.w300491.ext hQ
  rw [← hP, map_nsmul, map_nsmul, hP, ← e₁, ← (v790910.w300491.map A _ (RingHom.comp_id _)).map_nsmul j Q] at hj
  exact ⟨j, fun x _ => Subsingleton.elim (w756521 (e.comp (algebraMap K w340002)) default) x ▸
    hj (Set.mem_univ (default : Spec (.of ℂ)))⟩

theorem w926980 : w947550 := by
  intro N N₀ hN
  have w376869 : 8 ∣ N := .trans (by decide) hN
  obtain ⟨L, _, _, ⟨o⟩⟩ := w110346 N₀ w376869
  exact o.w465219 N₀ w376869

end w595962
