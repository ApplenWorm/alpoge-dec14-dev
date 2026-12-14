import P.M13331

noncomputable section

namespace w439130.w902588.w647378.w552940

open w439130.w902588

section Ext

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] [Field k'] [Field F']
  [Algebra k' F']

omit [w030724 k F] in
theorem w747352 (j : F →+* F') (P : w877358 k F) (P' : w877358 k' F')
    (hP : ∀ f, P'.v121985 (j f) = P.v121985 f) (n : ℤ) (f : F) : P'.v494659 n (j f) ↔ P.v494659 n f := by
  unfold w877358.v494659
  rw [hP, map_eq_zero_iff j j.injective]

theorem w249862 [w030724 k' F'] (hL : w325526) (i : k →+* k') (j : F →+* F')
    (hc : ∀ c, j (algebraMap k F c) = algebraMap k' F' (i c)) (P : w877358 k F) (P' : w877358 k' F')
    (hP : ∀ f, P'.v121985 (j f) = P.v121985 f) {z : F} (hz : P.v121985 z = 1) (f : F) (l : ℤ) :
    P'.v010477 (j z) l (j f) = i (P.v010477 z l f) := by
  by_cases hl : l < P.v121985 f
  · have hl' : l < P'.v121985 (j f) := by rwa [hP]
    simp [w877358.v010477, hl, hl']
  have hz' : P'.v121985 (j z) = 1 := by rw [hP, hz]
  have he := congrArg j (w104813 P hz f ((l - P.v121985 f).toNat + 1))
  simp only [map_add, map_sum, map_mul, map_zpow₀, hc] at he
  have hg := (w747352 j P P' hP 0 _).mpr (w362696 hL P hz f ((l - P.v121985 f).toNat + 1))
  exact (hL.w368870 k' F' P' (j z) (j f) _ (P.v121985 f) _ (fun l => i (P.v010477 z l f)) hz' hg
    (by omega) he).2 l (by simp only [Finset.mem_Ico]; omega)

end Ext

theorem w855387 (hL : w325526) (hA : w707138) (hB : w747674) : w858723 := by
  intro k F k' F' _ _ _ _ _ _ _ _ i j hE d a d' a' hl hl' hc
  obtain ⟨w539097, -, -, -, w618899, hex, -, -⟩ := hA k F k' F' i j hE
  have hgen : ∀ P' : w877358 k' F', (∀ f, P'.v494659 0 (j f)) → ∀ z, P'.v121985 z = 1 → P'.v494659 0 (a' z) := by
    intro P' hP' z hz
    refine w927801 hL P' d' a' hl' (Algebra.adjoin k' (Set.range j)).toSubring ?_ ?_ ?_ hz
    · intro f hf
      refine Algebra.adjoin_induction (p := fun x _ => a' x ∈ Algebra.adjoin k' (Set.range j))
        ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨g, rfl⟩
        rw [hc]
        exact Algebra.subset_adjoin ⟨a g, rfl⟩
      · intro c
        rw [hl' c]
        exact Subalgebra.algebraMap_mem _ _
      · intro x y _ _ hx hy
        rw [map_add]
        exact add_mem hx hy
      · intro x y hx hy hx' hy'
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx hy') (mul_mem hy hx')
    · intro f hf
      refine (hL.w130204 k' F' P' f).mp ?_
      refine Algebra.adjoin_induction (p := fun x _ => x ∈ P'.R) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨g, rfl⟩
        exact (hL.w130204 k' F' P' _).mpr (hP' g)
      · exact P'.w329091
      · intro x y _ _ hx hy
        exact add_mem hx hy
      · intro x y _ _ hx hy
        exact mul_mem hx hy
    · intro y
      have hy : y ∈ IntermediateField.adjoin k' (Set.range j) := by rw [hE.gen]; trivial
      exact IntermediateField.mem_adjoin_iff_div.mp hy
  refine ⟨⟨fun hF P' => ?_, fun hF' P => ?_⟩, ?_⟩
  · rcases w618899 P' with ⟨P, hP⟩ | hg
    · have hz := P.w768506 hL.w477299
      have hz' : P'.v121985 (j P.v901826) = 1 := by rw [hP, hz]
      have h1 : P'.v494659 0 (a' (j P.v901826)) := by
        rw [hc]
        exact (w747352 j P P' hP 0 _).mpr (hF P)
      exact w990904 hL P' d' a' hl' hz' (P'.w768506 hL.w477299) h1
    · exact hgen P' hg _ (P'.w768506 hL.w477299)
  · obtain ⟨P', hP', -⟩ := hex P
    have hz' : P'.v121985 (j P.v901826) = 1 := by rw [hP', P.w768506 hL.w477299]
    have h1 := w990904 hL P' d' a' hl' (P'.w768506 hL.w477299) hz' (hF' P')
    rw [hc] at h1
    exact (w747352 j P P' hP' 0 _).mp h1
  intro X X' hx q hq
  obtain ⟨X'', hx'', w431364, hR''⟩ := hB k F k' F' i j hE X
  have w477127 : X' = X'' := by
    have hD := hL.w302471 k' F' X''.D X'.D X''.x X''.hD
    rw [hx'', ← hx, X'.hD, one_smul] at hD
    have hxx : X'.x = X''.x := by rw [hx, hx'']
    cases X'
    cases X''
    simp only [Frame.mk.injEq]
    exact ⟨hxx, hD⟩
  subst w477127
  have hq' : j q ∈ X'.R 2 0 := by
    rw [hR'' 2]
    exact Submodule.subset_span ⟨q, hq, rfl⟩
  let φ : w877358 k F → w877358 k' F' := fun P => (hex P).exists.choose
  have hφ : ∀ P f, (φ P).v121985 (j f) = P.v121985 f := fun P => (hex P).exists.choose_spec
  have hinj : Function.Injective φ := by
    intro P Q h
    have hPQ : ∀ f, P.v121985 f = Q.v121985 f := fun f => by rw [← hφ P f, ← hφ Q f, h]
    apply w877358.w906786
    ext f
    rw [hL.w130204 k F P f, hL.w130204 k F Q f]
    unfold w877358.v494659
    rw [hPQ]
  have hsub : ∀ P' ∈ Function.support
      (fun P' : w877358 k' F' => X'.v163401 P' (j q * a' P'.v901826 / X'.D P'.v901826)),
      P' ∈ Set.range φ := by
    intro P' w713276
    rcases w618899 P' with ⟨P, hP⟩ | hg
    · exact ⟨P, (hex P).unique (hφ P) hP⟩
    · exact absurd (w032015 hL X' a' hq' P' (P'.w768506 hL.w477299)
        (hgen P' hg _ (P'.w768506 hL.w477299))) w713276
  have w220495 : ∀ P : w877358 k F, X'.v163401 (φ P) (j q * a' (φ P).v901826 / X'.D (φ P).v901826) =
      i (X.v163401 P (q * a P.v901826 / X.D P.v901826)) := by
    intro P
    have hz := P.w768506 hL.w477299
    have hw : (φ P).v121985 (j P.v901826) = 1 := by rw [hφ, hz]
    have hz' := (φ P).w768506 hL.w477299
    rw [w517896 hL X' d' a' hl' hq' (φ P) hz' hw]
    unfold Frame.v163401
    rw [hL.w250432 k' F' X' (φ P) _ _ _ hz' hw, hc, w431364, ← map_mul, ← map_div₀, ← map_div₀]
    exact w249862 hL i j hE.comm P (φ P) (hφ P) hz _ _
  unfold w076561
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ Set.univ (Set.range φ)
    (fun P' hP' => ⟨fun _ => hsub P' hP', fun _ => trivial⟩), finsum_mem_range hinj,
    finsum_congr w220495]
  exact (i.toAddMonoidHom.map_finsum_of_injective i.injective _).symm

end w439130.w902588.w647378.w552940

namespace w439130.w902588.w647378

theorem w801989 : w749943 := fun hL hA hB => w552940.w855387 hL hA hB

end w439130.w902588.w647378
