module
public import P.M45519
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892.w642734
open MvPolynomial w439130.V.w618655

private theorem w406987 {S : w192698} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    {A B : Set (S.G.v294081 S.E)} (hAB : A ⊆ B) {δ : S.G.v294081 K} (h : S.w785189 A δ) :
    S.w785189 B δ :=
  fun q e hq h0 => h q e hq fun p hp => h0 p (hAB hp)

theorem w472954 (w678242 : w578328) {G : ℕ → ℕ} (hG : w767388 G) (w420806 : w660701 G)
    (w247499 : w116109 G) (S : w192698) (g : ℕ) (θ : S.k) (hS : S.w534570 g θ) {Ω : Type} [Field Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.v294081 Ω}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} (Ψ : S.w101886 g P o ξ T)
    {Ω₁ : Type} [Field Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁]
    {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι) (w698149 : ι → S.E) (m : ℕ)
    (hind : AlgebraicIndependent S.E fun t : T' => W t) (hsize : ∀ i, w854558 m (fun t : T' => W t) (W i))
    (hspec : w309589 S.E W w698149)
    (w132038 : ∀ h : MvPolynomial ι ℤ, v992012 (G^[50] m) h → aeval W h ≠ 0 → aeval w698149 h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) {N : ℕ} (hN : N ≤ m) (w300491 : Fin (N + 1) → S.G.v294081 Ω₁)
    (pt : Fin (N + 1) → S.G.v294081 S.E) (w238639 : Fin (N + 1) → Fin (S.r + 1) → ι)
    (w462405 : ∀ i, (w300491 i).v753664 fun l => W (w238639 i l)) (w167635 : ∀ i, (pt i).v753664 fun l => w698149 (w238639 i l))
    (c : Fin (N + 1) → ℤ) (hc : ∀ i, (c i).natAbs ≤ m) (w359596 : ∑ i, c i • pt i ∈ Ψ.H)
    (D : Derivation S.E Ω₁ Ω₁) (b : Fin Ψ.p) :
    ∑ i, (c i : Ω₁) * ∑ a, Ψ.lam b a • S.w911943 D (w300491 i) a = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := w883088.w116598 (E := S.E) W w698149 hspec
  obtain ⟨J, w513829, -⟩ := S.w255103 (K := Ω₁) (L := S.E)
    (aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).range.val Subtype.val_injective φ
  have w125346 : ∀ q : MvPolynomial ι S.E, φ ((aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).rangeRestrict q) = aeval w698149 q := by
    intro q
    have h : φ.comp (aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).rangeRestrict = aeval w698149 := by
      refine MvPolynomial.algHom_ext fun l => ?_
      rw [AlgHom.comp_apply, aeval_X, ← hφ l]
      congr 1
      exact Subtype.ext (by simp)
    exact AlgHom.congr_fun h q
  have hmem : ∀ i, (w300491 i, pt i) ∈ J := by
    intro i
    refine (w513829 _ _).2 ⟨fun l => ⟨W (w238639 i l), X (w238639 i l), aeval_X W _⟩, w462405 i, ?_⟩
    convert w167635 i using 2 with l
    exact hφ _
  set δ := ∑ i, c i • w300491 i with hδ
  set y := ∑ i, c i • pt i with hy
  have w479870 : (δ, y) ∈ J := by
    have e : (δ, y) = ∑ i, c i • (w300491 i, pt i) := Prod.ext (by simp [δ, Prod.fst_sum]) (by simp [y, Prod.snd_sum])
    rw [e]
    exact J.sum_mem fun i _ => J.zsmul_mem (hmem i) _
  obtain ⟨z, w761285, hzy⟩ := (w513829 δ y).1 w479870
  choose q hq using fun l => (AlgHom.mem_range _).1 (z l).2
  have w633439 : δ.v753664 fun l => aeval W (q l) := by
    convert w761285 using 2 with l
    exact hq l
  have w793224 : y.v753664 fun l => aeval w698149 (q l) := by
    convert hzy using 2 with l
    rw [← w125346]
    congr 1
    exact Subtype.ext (by simp [hq])
  have w304552 : m ≤ 2 * m := by omega
  have w236722 : Fintype.card T' + N ≤ 2 * m := by
    have : Fintype.card T' ≤ Fintype.card ι := by rw [Fintype.card_coe]; exact Finset.card_le_univ T'
    omega
  obtain ⟨-, b₁, -, w016309, hb₁⟩ := w247499 S (2 * m) θ (hS.mono (by omega)) Ω₁ T' (fun t : T' => W t) N w300491
    (fun i l => W (w238639 i l)) c w236722 hind fun i =>
      ⟨w462405 i, (hc i).trans w304552, fun l => (hsize (w238639 i l)).mono w304552⟩
  have w271595 : 2 * m ≤ G^[1] m := hG.v707039 (i := 0) (le_refl m) (le_refl m) |>.trans_eq' (by ring)
  have hg₁ : G (2 * m) ≤ G^[2] m := hG.v073861 w271595
  have hgg : G (G (2 * m)) ≤ G^[50] m := hG.up (hG.v073861 hg₁) (by norm_num)
  have w575453 : 2 * m ≤ G (2 * m) := (hG.v269580 _).le
  obtain ⟨o', b', T'', w240261⟩ := Ψ.w736259
  have hr : S.r + 1 ≤ G (2 * m) := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1.trans (by omega)
  have hgen : w206673 (G (G (2 * m))) W T' w698149 :=
    w645572 hspec hind fun h hb h0 =>
      w132038 h ⟨hb.1.trans hgg, hb.2.trans (Nat.pow_le_pow_right two_pos hgg)⟩ h0
  have w379464 : y ∈ S.w213036 (P - Ψ.Q) := by
    rw [Ψ.w535131]
    exact w359596
  have w213149 : (P - Ψ.Q).w440010 S.E δ :=
    w420806 S (G (2 * m)) Ω Ω₁ (P - Ψ.Q) o' b' T'' hr (w240261.mono (by omega)) ι W T' w698149 (hcard.trans (by omega)) hind
      hgen δ y q b₁ w633439 w793224 w016309 hb₁ w379464
  have w005232 : S.w785189 (S.w885065 P : Set (S.G.v294081 S.E)) δ := by
    have h := (S.w223748 _ _).2 w213149
    rw [Ψ.w535131] at h
    exact w406987 (fun x hx => Ψ.le hx) h
  obtain ⟨K₀, P₀, w822623, hP₀⟩ := S.w057218 P
  have hloc : S.w213036 P = S.w213036 P₀ := by rw [← hP₀, S.w052213]
  have hstab : S.w885065 P = S.w885065 P₀ := by
    unfold w192698.w885065
    rw [hloc]
  have w789970 : S.w788159 P₀ δ := w678242 S K₀ Ω₁ P₀ δ w822623 (hstab ▸ w005232)
  have hsum := w789970 (Ψ.lam b) (fun v w573381 => by
    have h1 := (S.w791428 K₀.val P₀ v).2 w573381
    rw [hP₀] at h1
    exact (Ψ.frame v).2 h1 b) D
  have w573381 : ∀ a, S.w911943 D δ a = ∑ i, (c i : Ω₁) * S.w911943 D (w300491 i) a := by
    intro a
    simp only [δ, w192698.w911943, map_sum, map_zsmul, zsmul_eq_mul]
  rw [← hsum]
  simp only [w573381, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Algebra.smul_def]
  ring

end w387988.w430892.w642734
