module
public import P.M48503
public import P.M40829
public import P.M84330

@[expose] public section

noncomputable section
namespace w387988.w430892.w147652
open MvPolynomial w439130.V.w618655

private theorem w129167 {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have w728137 : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans (Finset.sum_mul _ _ _).symm.le)
  have := le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact w728137.trans (Nat.mul_le_mul_right D this)

private theorem w975055 {k E T : Type} [Field k] [Field E] [Algebra k E] [CommRing T] [Algebra k T]
    [Algebra E T] [IsScalarTower k E T] {r : ℕ} (c : Fin (r + 1) → E) (t : Fin (r + 1) → T)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => algebraMap E T (c m)) p := by
  have := w883088.w075495 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have w990265 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => algebraMap E T (c m) := by
    funext s
    cases s <;> simp
  rw [w990265, AlgHom.restrictScalars_apply] at this
  exact this.symm

private theorem w396784 (S : w192698) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] {b : Fin (S.r + 1)} {v : Fin (S.r + 1) → L} (w573381 : S.ω.w402805 b v)
    (R : MvPolynomial (Fin (S.r + 1)) S.E) (hR : aeval v R ≠ 0) :
    ∃ c : Fin (S.r + 1) → S.E, S.ω.w402805 b c ∧ aeval c R ≠ 0 ∧ w309589 S.E v c := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let A := (aeval v : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let vA : Fin (S.r + 1) → A := fun l => ⟨v l, X l, aeval_X v l⟩
  have w252994 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.E, ((aeval vA p : A) : L) = aeval v p := fun p =>
    (w883088.w075495 A.val vA p).symm
  haveI : Algebra.FiniteType S.E A := Algebra.FiniteType.of_surjective
    (aeval v : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).rangeRestrict (AlgHom.rangeRestrict_surjective _)
  have hRA : aeval vA R ≠ 0 := fun h0 => hR (by rw [← w252994, h0]; rfl)
  obtain ⟨φ, hφ⟩ := w736352.w854602 (E := S.E) hRA
  have w217862 : w309589 S.E v fun l => φ (vA l) := by
    intro p hp
    have h1 : aeval vA p = 0 := Subtype.val_injective (by rw [w252994, hp]; rfl)
    rw [w883088.w075495 φ vA p, h1, map_zero]
  refine ⟨fun l => φ (vA l), ⟨w573381.1, ?_, fun i => ?_⟩, by rwa [w883088.w075495], w217862⟩
  · have : vA b = 1 := Subtype.ext w573381.2.1
    simp [this]
  · have h := w217862 (map (algebraMap S.k S.E) (S.ρ i)) (by rw [aeval_map_algebraMap]; exact w573381.2.2 i)
    rwa [aeval_map_algebraMap] at h

private theorem w104839 (S : w192698) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.v294081 K₀} (hloc : S.w213036 Z = Set.univ) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (δ : S.G.v294081 L) : Z.w440010 S.E δ := by
  intro Q e hQ h0
  by_contra w713276
  obtain ⟨b, v, w573381, w527969⟩ := w473788.v294081.w940428 S.homogeneous δ
  obtain ⟨c, hc, w645461, -⟩ := w396784 S w573381 Q
    (w736352.w072865 (w473788.v294081.w627354 δ) w527969 hQ w713276)
  obtain ⟨p, hp⟩ := w473788.v294081.w345183 (ω := S.ω) S.homogeneous hc.2.2
    ⟨b, hc.1, by rw [hc.2.1]; exact one_ne_zero⟩
  have w253622 : Z.w440010 S.E p := by
    have : p ∈ S.w213036 Z := hloc ▸ Set.mem_univ p
    exact this
  exact w736352.w072865 hp (w473788.v294081.w627354 p) hQ w645461 (w253622 Q e hQ h0)

theorem w763709 (S : w192698) {g : ℕ} {θ : S.k} (hS : S.w534570 g θ) {K₀ : Type} [Field K₀]
    [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.v294081 K₀} {w737203 : Fin (S.r + 1)}
    {ζ : Fin (S.r + 1) → K₀} (hζ : S.ω.w402805 w737203 ζ) (w146146 : Z.v753664 ζ) (hloc : S.w213036 Z = Set.univ)
    {q : MvPolynomial (Fin (S.r + 1)) ℤ} (hq : v992012 g q) (w024234 : aeval ζ q ≠ 0) {M : Type} [Field M]
    [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (Y : S.G.v294081 M) :
    ∃ P : MvPolynomial (Fin (S.r + 1)) S.E, P.totalDegree ≤ (g + 1) * (g + 1) ∧ aeval ζ P ≠ 0 ∧
      ∀ (s : S.G.v294081 S.E) (y : Fin (S.r + 1) → S.E), s.v753664 y → y w737203 = 1 → aeval y P ≠ 0 →
        ∃ x, (Y - S.const M s).v753664 x ∧ x w737203 = 1 ∧ aeval x q ≠ 0 := by
  classical
  obtain ⟨_, -, w947525⟩ := hS
  set w770846 : MvPolynomial (Fin (S.r + 1)) S.E := map (algebraMap ℤ S.E) q with w880555
  have w159958 : ∀ {R : Type} [CommRing R] [Algebra S.E R] (y : Fin (S.r + 1) → R), aeval y w770846 = aeval y q :=
    fun y => aeval_map_algebraMap _ _ _
  have w577688 : w770846.totalDegree ≤ g := (Finset.sup_mono (support_map_subset _ q)).trans hq.1
  obtain ⟨w626589, w348626, w969426⟩ := w810767 w770846 w737203 w770846.totalDegree le_rfl
  set Q : MvPolynomial (Fin (S.r + 1)) S.E := X w737203 * w626589 with w880091
  have hQ : Q.IsHomogeneous (1 + w770846.totalDegree) := (isHomogeneous_X S.E w737203).mul w348626
  have w146387 : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y w737203 = 1 → aeval y Q = aeval y q := by
    intro R _ _ y hy
    rw [w880091, map_mul, aeval_X, hy, one_mul, w969426 R y hy, w159958]
  have w307765 : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y w737203 = 0 → aeval y Q = 0 := by
    intro R _ _ y hy
    rw [w880091, map_mul, aeval_X, hy, zero_mul]
  have hQs : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y w737203 ≠ 0 →
      aeval y Q = y w737203 ^ (1 + w770846.totalDegree) * aeval ((y w737203)⁻¹ • y) q := by
    intro R _ _ y hy
    rw [← w146387 _ (by simp [hy]), w883088.w465852 hQ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, one_mul]
  obtain ⟨o, x, hxc, w495200⟩ := w473788.v294081.w940428 S.homogeneous Y
  obtain ⟨x₀, w678193, -, hxx₀⟩ := w396784 S hxc 1 (by simp)
  obtain ⟨X₀, w640087⟩ := w473788.v294081.w345183 (ω := S.ω) S.homogeneous w678193.2.2
    ⟨o, w678193.1, by rw [w678193.2.1]; exact one_ne_zero⟩
  set W : S.G.v294081 K₀ := S.const K₀ X₀ - Z with hW
  have hZW : Z.w440010 S.E W := w104839 S hloc W
  obtain ⟨b, v, hvc, w133151⟩ := w473788.v294081.w940428 S.homogeneous W
  have w543378 : ζ b ≠ 0 := hZW.v915263 w146146 w133151 (by rw [hvc.2.1]; exact one_ne_zero)
  have w001197 : Z.v753664 ((ζ b)⁻¹ • ζ) := w146146.smul (inv_ne_zero w543378)
  have w183472 : ((ζ b)⁻¹ • ζ) b = 1 := by simp [w543378]
  have hsub : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) X₀ - W).v753664 ((ζ b)⁻¹ • ζ) := by
    change (S.const K₀ X₀ - (S.const K₀ X₀ - Z)).v753664 _
    rw [sub_sub_cancel]
    exact w001197
  have w067157 : W.w440010 S.E Z := hZW.w025440 w001197 w133151 w183472 hvc.2.1
    (w736352.w488274 S.G S.homogeneous w133151 X₀ hsub w183472)
  have w692474 : aeval Z.1.rep Q ≠ 0 := w736352.w072865 w146146 (w473788.v294081.w627354 Z) hQ
    (by rw [w146387 ζ hζ.2.1]; exact w024234)
  have hQW : aeval W.1.rep Q ≠ 0 := fun h0 => w692474 (w067157 Q _ hQ h0)
  have w737752 : (S.const K₀ X₀).v753664 fun l => algebraMap S.E K₀ (x₀ l) :=
    S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) w640087
  obtain ⟨j, w702372, hjl⟩ := S.G.complete K₀ (S.const K₀ X₀) Z _ _ w737752 w146146
  have w361782 := S.G.sound K₀ (S.const K₀ X₀) Z _ _ w737752 w146146 j w702372 hjl
  have hT : aeval (fun l => aeval (Sum.elim (fun m => algebraMap S.E K₀ (x₀ m)) ζ) (S.G.law j l)) Q ≠ 0 :=
    w736352.w072865 (w473788.v294081.w627354 W) w361782 hQ hQW
  let w355979 : MvPolynomial (Fin (S.r + 1)) S.E :=
    bind₁ (fun l => (aeval (Sum.elim (fun m => C (x₀ m)) X) (S.G.law j l) : MvPolynomial (Fin (S.r + 1)) S.E)) Q
  have w414016 : ∀ {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (t : Fin (S.r + 1) → R),
      aeval t w355979 = aeval (fun l => aeval (Sum.elim (fun m => algebraMap S.E R (x₀ m)) t) (S.G.law j l)) Q := by
    intro R _ _ _ _ t
    simp only [w355979, aeval_bind₁, w736352.w712733]
  obtain ⟨y₀, w276531, w889835, w025553⟩ := w396784 S hζ w355979 (by rw [w414016]; exact hT)
  rw [w414016] at w889835
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at w889835
  let w492462 : MvPolynomial (Fin (S.r + 1)) S.E :=
    bind₁ (fun l => (aeval (Sum.elim X fun m => C (y₀ m)) (S.G.law j l) : MvPolynomial (Fin (S.r + 1)) S.E)) Q
  have w181890 : ∀ {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (t : Fin (S.r + 1) → R),
      aeval t w492462 = aeval (fun l => aeval (Sum.elim t fun m => algebraMap S.E R (y₀ m)) (S.G.law j l)) Q := by
    intro R _ _ _ _ t
    simp only [w492462, aeval_bind₁, w975055]
  have w818687 : aeval x w492462 ≠ 0 := by
    intro h0
    have h1 := hxx₀ w492462 h0
    rw [w181890] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact w889835 h1
  let f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) M := fun l =>
    aeval (Sum.elim (fun m => C (x m)) X) (S.G.law j l)
  let F : MvPolynomial (Fin (S.r + 1)) M := aeval f Q
  have hF : ∀ t : Fin (S.r + 1) → M, aeval t F = aeval (fun l => aeval (Sum.elim x t) (S.G.law j l)) Q := by
    intro t
    have h1 := congrArg (fun φ => φ Q) (comp_aeval (R := S.E) (f := f)
      ((aeval t : MvPolynomial (Fin (S.r + 1)) M →ₐ[M] M).restrictScalars S.E))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h1
    rw [h1]
    congr 2
    funext l
    simp only [f, w736352.w712733, Algebra.algebraMap_self, RingHom.id_apply]
  have w519810 : aeval (fun l => algebraMap S.E M (y₀ l)) F ≠ 0 := by
    rw [hF]; rw [w181890] at w818687; exact w818687
  obtain ⟨lam, w605702⟩ : ∃ lam : Module.Dual S.E M, lam (aeval (fun l => algebraMap S.E M (y₀ l)) F) ≠ 0 := by
    by_contra! h
    exact w519810 ((Module.forall_dual_apply_eq_zero_iff S.E _).1 h)
  let P : MvPolynomial (Fin (S.r + 1)) S.E := ∑ d ∈ F.support, monomial d (lam (F.coeff d))
  have hP : ∀ y : Fin (S.r + 1) → S.E, aeval y P = lam (aeval (fun l => algebraMap S.E M (y l)) F) := by
    intro y
    conv_rhs => rw [F.as_sum]
    simp only [P, map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    have w728137 : (d.prod fun i k => algebraMap S.E M (y i) ^ k) = algebraMap S.E M (d.prod fun i k => y i ^ k) := by
      simp only [Finsupp.prod, map_prod, map_pow]
    rw [w728137, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]
    exact mul_comm _ _
  have hPdeg : P.totalDegree ≤ F.totalDegree := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)
  have w169822 : ∀ l, (S.G.law j l).totalDegree ≤ g := by
    intro l
    obtain ⟨ql, w329053, w835276⟩ := w947525 j l
    rw [← w835276]
    refine (w129167 (D := 1) _ (fun o => ?_) ql).trans (by simpa using w329053.1)
    rcases o with _ | i
    · simp
    · simp [totalDegree_X]
  have w547617 : ∀ l, (f l).totalDegree ≤ g := by
    intro l
    refine (w129167 (D := 1) _ (fun i => ?_) _).trans (by simpa using w169822 l)
    rcases i with i | i
    · simp
    · simp [totalDegree_X]
  have w591794 : F.totalDegree ≤ (g + 1) * (g + 1) := by
    refine (w129167 f w547617 Q).trans ?_
    have w308868 := hQ.totalDegree_le
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨P, hPdeg.trans w591794, fun h0 => w605702 (by rw [← hP]; exact w025553 P h0), ?_⟩
  intro s y hs hy1 w595624
  rw [hP, hF] at w595624
  set w340883 : Fin (S.r + 1) → M := fun l => aeval (Sum.elim x fun m => algebraMap S.E M (y m)) (S.G.law j l) with w920957
  have w715335 : aeval w340883 Q ≠ 0 := fun h0 => w595624 (by rw [h0, map_zero])
  have w961853 : w340883 w737203 ≠ 0 := fun h0 => w715335 (w307765 w340883 h0)
  have w630804 : (S.const M s).v753664 fun l => algebraMap S.E M (y l) :=
    S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E M) hs
  have hXs : (Y - S.const M s).v753664 w340883 := S.G.sound M Y (S.const M s) _ _ w495200 w630804 j w737203 w961853
  refine ⟨(w340883 w737203)⁻¹ • w340883, hXs.smul (inv_ne_zero w961853), by simp [w961853], ?_⟩
  rw [hQs w340883 w961853] at w715335
  exact right_ne_zero_of_mul w715335

end w387988.w430892.w147652
