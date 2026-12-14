import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w773854

theorem w816803 {K : Type} [Field K] [Algebra ℂ K] (X : w439130.V.w052580.v827334 ℂ K) (hV : w189488)
    {n : ℕ} (y : Fin (X.M + 1) → ℂ) (b : Fin (X.M + 1)) (hy : w405265 X y) (hb : y b ≠ 0)
    (M : Fin n → Fin n → K) (A : Fin n → Fin n → ℂ) (hM : ∀ i l, w271602 X (M i l) y (A i l)) :
    w271602 X (Matrix.of M).det y (Matrix.of A).det := by
  obtain ⟨q, ev, -, w000881⟩ := hV ℂ K X y b hy hb
  choose hm he using fun i l => (w000881 (M i l) (A i l)).1 (hM i l)
  let N : Matrix (Fin n) (Fin n) (v807956 q) := Matrix.of fun i l => ⟨M i l, hm i l⟩
  have h1 : (v807956 q).val N.det = (Matrix.of M).det := by
    rw [AlgHom.map_det]
    congr 1
  have h2 : ev N.det = (Matrix.of A).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i l
    exact he i l
  rw [← h1]
  exact (w000881 _ _).2 ⟨N.det.2, h2⟩

end w773854

theorem w773854 : w506598 := by
  intro hV hS w634210 K _ _ X n b b' D D' z z' U U' W W' ψ ψ' hc hc'
  classical
  have hcont : ContinuousOn ψ U := hc.smooth.continuousOn
  have h1 : ContinuousOn (fun w => ψ w b') U := (continuous_apply b').comp_continuousOn hcont
  have w721042 : IsOpen (U ∩ (fun w => ψ w b') ⁻¹' {0}ᶜ) :=
    h1.isOpen_inter_preimage hc.isOpen.1 isOpen_compl_singleton
  have h2 : ContinuousOn (fun w => (ψ w b')⁻¹ • ψ w) (U ∩ (fun w => ψ w b') ⁻¹' {0}ᶜ) :=
    ((h1.mono Set.inter_subset_left).inv₀ fun w hw => hw.2).smul (hcont.mono Set.inter_subset_left)
  have hSo : IsOpen {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} := by
    have := h2.isOpen_inter_preimage w721042 hc'.isOpen.2
    convert this using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_singleton_iff]
    tauto
  refine ⟨hSo, ?_⟩
  set S := {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} with w677583
  have hex : ∀ w, ∃ v, w ∈ S → v ∈ U' ∧ ψ' v = (ψ w b')⁻¹ • ψ w := by
    intro w
    by_cases hw : w ∈ S
    · obtain ⟨w616946, hb', hW'⟩ := hw
      obtain ⟨w167635, -, -⟩ := hc.point w w616946
      obtain ⟨v, w573381, w536362⟩ := hc'.w069986 _ hW' ((hS ℂ K X _ _ (inv_ne_zero hb')).1 w167635)
        (by simp [hb'])
      exact ⟨v, fun _ => ⟨w573381, w536362⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose T hT using hex
  have w107972 : ∀ w ∈ S, ∀ l, w271602 X (z' l) (ψ w) (T w l) := by
    intro w hw l
    have h := hc'.value (T w) (hT w hw).1 l
    rw [(hT w hw).2] at h
    have h' := (hS ℂ K X _ (ψ w b') hw.2.1).2 _ _ h
    rwa [smul_inv_smul₀ hw.2.1] at h'
  have w144612 := fun l => w634210 K X n b D z U W ψ S (z' l) (fun w => T w l) hc hSo
    (fun w hw => hw.1) (fun w hw => w107972 w hw l)
  have hdiff : ∀ l, ∀ w ∈ S, DifferentiableAt ℂ (fun w => T w l) w := fun l w hw =>
    ((w144612 l).1.differentiableOn one_ne_zero).differentiableAt (hSo.mem_nhds hw)
  have hcomp : ∀ w ∈ S, ∀ v l, fderiv ℂ T w v l = fderiv ℂ (fun w => T w l) w v := by
    intro w hw v l
    have := fderiv_pi (φ := fun l x => T x l) (x := w) (fun l => hdiff l w hw)
    exact congrArg (fun f => f v l) this
  refine ⟨T, ?_⟩
  intro w w616946 hb' hW'
  have hw : w ∈ S := ⟨w616946, hb', hW'⟩
  obtain ⟨w167635, hb1, -⟩ := hc.point w w616946
  have hA : ∀ i l, w271602 X (D i (z' l)) (ψ w) (fderiv ℂ T w (Pi.single i 1) l) := by
    intro i l
    rw [hcomp w hw]
    exact (w144612 l).2 w hw i
  refine ⟨(hT w hw).1, (hT w hw).2, differentiableAt_pi.2 fun l => hdiff l w hw, ?_, hA⟩
  have hd := w773854.w816803 X hV (ψ w) b w167635 (by rw [hb1]; exact one_ne_zero)
    (fun i l => D i (z' l)) (fun i l => fderiv ℂ T w (Pi.single i 1) l) hA
  have w557112 : (fderiv ℂ T w).det = (Matrix.of fun i l => fderiv ℂ T w (Pi.single i 1) l).det := by
    change LinearMap.det (fderiv ℂ T w : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = _
    rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose]
    congr 1
  rw [w557112]
  exact hd

end w439130.w691679
