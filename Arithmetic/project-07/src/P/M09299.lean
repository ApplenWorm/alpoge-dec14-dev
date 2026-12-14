module
public import P.M00728
public import P.M59784
public import P.M35996
public import P.M76217

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open w351061 Module Matrix w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828 w439130.V.w214750
open w439130.V.w564828.w772755.w063982

private theorem w586498 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

private theorem w806271 (X : w289150) {g g' : ℕ} (h : g ≤ g') (hX : X.v074912 g) : X.v074912 g' := by
  have hX' : v686540 g X.tov386368 X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h,
    ⟨fun j => w968506 h (hX'.size.1 j), fun l => w968506 h (hX'.size.2.1 l),
      fun i => w968506 h (hX'.size.2.2 i)⟩⟩

private theorem w445737 (X : w289150) {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.w131981 g e J) : X.w131981 g' e' J := by
  obtain ⟨hS, ⟨hT₁, hT₂⟩, ⟨hL₁, hL₂⟩, hG⟩ := hX
  have w513829 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hL₁
  have hgg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) w513829
  refine ⟨w806271 X hg hS, ⟨fun l => (hT₁ l).trans hgg, fun i => (hT₂ i).trans hgg⟩,
    ⟨le_trans (by exact_mod_cast he) hL₁, fun k => ?_⟩, fun f hf => hG f (w968506 he hf)⟩
  rcases le_or_gt 0 (ht (X.z.val (X.c k))) with h0 | h0
  · exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) h0) (hL₂ k)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0.le) w513829

private def w356545 (X : w289150) (hy : AlgebraicIndependent ℚ X.y) : w198150 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hy }

private theorem w742494 {K : Type} [Field K] [CharZero K] {r : ℕ} (A : Matrix (Fin r) (Fin r) K)
    (v : Fin r → Derivation ℚ K K) (b : Fin r) (x : K) :
    v279246 A⁻¹ v b x = (A.det)⁻¹ * (A.updateCol b fun c => v c x).det := by
  rw [w947504, Matrix.inv_def, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Ring.inverse_eq_inv', Finset.mul_sum, mul_assoc]

private theorem w603751 {G : ℕ → ℕ} (hS : v074912.v602443 G) (hG : w767388 G) (E : w198150) {r h : ℕ}
    (A : Matrix (Fin r) (Fin r) E.K) (v : Fin r → Derivation ℚ E.K E.K) (b : Fin r) (x : E.K) (hr : r ≤ h)
    (hA : ∀ c d, w854558 h E.y (A c d)) (hx : ∀ c, w854558 h E.y (v c x)) :
    w854558 (G^[3] h) E.y (v279246 A⁻¹ v b x) := by
  classical
  rw [w742494]
  have hcard : Fintype.card (Fin r) ≤ h := by simpa using hr
  have w557112 : w854558 (G h) E.y A.det := (hS.2.1 E h (Fin r)).2 A hcard hA
  have w500772 : w854558 (G h) E.y (A.updateCol b fun c => v c x).det := by
    refine (hS.2.1 E h (Fin r)).2 _ hcard fun c d => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hx c
    · exact hA c d
  have hinv : w854558 (G (G h)) E.y (A.det)⁻¹ := (hS.1 E (G h) _ _ w557112 w557112).2.2.2.1
  have w777040 : w854558 (G (G h)) E.y (A.updateCol b fun c => v c x).det :=
    w968506 (hG.v269580 (G h)).le w500772
  exact (hS.1 E (G (G h)) _ _ hinv w777040).2.1

theorem w721970 : w181169 := by
  intro expansion G G' hL hS hV hD X r g e v J w112245 hR w573381
  classical
  obtain ⟨⟨hκ, hli, w240261⟩, w751357⟩ := w573381
  have w864562 : w767388 G := hL.1
  have hXs : X.v074912 g := hR.1
  have w984083 : v686540 g X.tov386368 X.y X.c X.w := hXs
  let E : w198150 := w356545 X w984083.indep
  have hr : r ≤ g := by
    have h1 := (hD X g (Fin r) v hXs ⟨hκ, hli, w240261⟩).1
    have h2 := w984083.card_le
    rw [Fintype.card_fin] at h1
    omega
  have w637352 : w850248.w101243 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  let M : Matrix (Fin X.s) (Fin r) X.K := Matrix.of fun j a => v a (X.T j)
  have hM : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    let D : Derivation ℚ X.K X.K := ∑ a, x a • v a
    have w606282 : ∀ y, D y = ∑ a, x a * v a y := fun y => by
      simp only [D, w910200, Derivation.smul_apply, smul_eq_mul]
    have w225853 : ∀ y ∈ X.κ, D y = 0 := fun y hy => by
      rw [w606282]
      exact Finset.sum_eq_zero fun a _ => by rw [hκ a y hy, mul_zero]
    have hD0 : D = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis w637352 D w225853]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hx j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
      rw [w606282, show ∑ a, x a * v a (X.T j) = ∑ a, v a (X.T j) * x a from
        Finset.sum_congr rfl fun a _ => mul_comm _ _, hj, zero_smul]
    funext a
    exact Fintype.linearIndependent_iff.1 hli x hD0 a
  obtain ⟨f, hf⟩ := w101943 M hM
  let A : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a b => v a (X.T (f b))
  have hA : IsUnit A.det := by
    have w571516 : A = (M.submatrix f id)ᵀ := by
      ext a b
      rfl
    rw [w571516, det_transpose]
    exact isUnit_iff_ne_zero.2 hf
  have w137796 : ∀ c d, w854558 g X.y (A c d) := fun c d => w240261 c (f d)
  let v' := v279246 A⁻¹ v
  have w202720 : ∀ a b, v' a (X.T (f b)) = if a = b then 1 else 0 := by
    intro a b
    rw [w947504]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have w639332 : ∀ (β : Fin r → X.K) b, (∑ c, β c • v' c) (X.T (f b)) = β b := by
    intro β b
    simp only [w910200, Derivation.smul_apply, smul_eq_mul, w202720, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have w477261 : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) :=
    w406195 A A⁻¹ (Matrix.mul_nonsing_inv A hA) v
  have w579418 : ∀ D ∈ Submodule.span X.K (Set.range v'), (∀ b, D (X.T (f b)) = 0) → D = 0 := by
    intro D hD hT
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hD
    have hβ : β = 0 := funext fun b => (w639332 β b).symm.trans (hT b)
    simp [hβ]
  have hmem : ∀ a, v' a ∈ Submodule.span X.K (Set.range v) := fun a =>
    w477261 ▸ Submodule.subset_span ⟨a, rfl⟩
  have w266882 : v279246 A v' = v := by
    rw [w243571, Matrix.mul_nonsing_inv A hA, w227449]
  refine ⟨v', ⟨fun a x hx => ?_, ?_, fun a i => ?_⟩, w477261, fun a b => w579418 _ ?_ fun d => ?_, ?_⟩
  · rw [w947504]
    exact Finset.sum_eq_zero fun c _ => by rw [hκ c x hx, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro β hβ b
    rw [← w639332 β b, hβ, Derivation.zero_apply]
  · have h3 : w854558 (G^[3] g) X.y (v' a (X.T i)) :=
      w603751 hS w864562 E A v a (X.T i) hr w137796 fun c => w240261 c i
    exact w968506 (hL.le (i := 3) le_rfl (by norm_num)) h3
  · rw [w477261]
    exact w014086 v w751357 (hmem a) (hmem b)
  · rw [Derivation.commutator_apply, w202720, w202720]
    split_ifs <;> simp
  · intro E₀ Φ Λ hΦ w968821
    obtain ⟨e₀, he₀, hs⟩ := w968821
    have hgen := hR.2.2.2
    have w415612 : ∀ x, w854558 (G^[6] e) X.y x → x ∈ X.z.A := fun x hx =>
      hgen x (w968506 (hL.le (i := 6) le_rfl (by norm_num)) hx)
    have w915905 : ∀ c d, A c d ∈ X.z.A := fun c d =>
      w415612 _ (w968506 (w112245.trans (w864562.w016201 6 e)) (w137796 c d))
    have w732176 : w854558 (G g) X.y A.det :=
      (hS.2.1 E g (Fin r)).2 A (by simpa using hr) w137796
    have w073579 : X.w131981 (G g) (G (G g)) J :=
      w445737 X (w864562.v269580 g).le (hL.le (x := G (G g)) (i := 2) (b := e)
        (w864562.w324033 (i := 2) (j := 2) le_rfl w112245) (by norm_num)) hR
    have w135205 : X.z.val A.det ≠ 0 := ((hV X (G g) J).2 w073579 A.det w732176).1 hA.ne_zero
    have hXe : X.v074912 e := w806271 X w112245 hXs
    have w559697 : X.w026923 e v := ⟨hκ, hli, fun a i => w968506 w112245 (w240261 a i)⟩
    have hq : ∀ x ∈ Φ, ∀ b, v' b x / x ∈ X.z.A := by
      intro x hx b
      have hxe : w854558 e X.y x := hΦ.1.2 x hx
      have hvx : ∀ c, w854558 (G e) X.y (v c x) := fun c => (hD X e (Fin r) v hXe w559697).2.1 c x hxe
      have hle : e ≤ G e := (w864562.v269580 e).le
      have h3 : w854558 (G^[3] (G e)) X.y (v' b x) :=
        w603751 hS w864562 E A v b x (hr.trans (w112245.trans hle))
          (fun c d => w968506 (w112245.trans hle) (w137796 c d)) hvx
      have h4 : e ≤ G^[3] (G e) := w864562.w016201 4 e
      have w852013 := (hS.1 E (G^[3] (G e)) _ _ (w968506 h4 hxe) (w968506 h4 hxe)).2.2.2.1
      have w977972 := w968506 (w864562.v269580 _).le h3
      have w911673 := (hS.1 E (G (G^[3] (G e))) _ _ w977972 w852013).2.1
      rw [div_eq_mul_inv]
      refine w415612 _ (w968506 ?_ w911673)
      simp only [← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply G]
      exact le_rfl
    have w908846 : ∀ x ∈ Φ, X.row v x = (A.map X.z.val) *ᵥ X.row v' x := by
      intro x hx
      funext c
      have hvc : v c x / x = ∑ b, A c b * (v' b x / x) := by
        rw [← w266882, w947504, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => mul_div_assoc _ _ _
      simp only [w289150.row, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [hvc, w439130.v262029.w374723.w374404.v082918 X.z _ _ fun b _ => X.z.A.mul_mem (w915905 c b) (hq x hx b)]
      exact Finset.sum_congr rfl fun b _ =>
        w439130.v262029.w374723.w374404.v939105 X.z (w915905 c b) (hq x hx b)
    refine ⟨e₀ * A.map X.z.val, ?_, fun w x hx hw a => ?_⟩
    · rw [det_mul, ← w439130.v262029.w374723.w374404.w722807 X.z A w915905]
      exact mul_ne_zero he₀ w135205
    · rw [← Matrix.mulVec_mulVec, ← w908846 x hx]
      exact hs w x hx hw a

end w439130.V.w214750.w772755
