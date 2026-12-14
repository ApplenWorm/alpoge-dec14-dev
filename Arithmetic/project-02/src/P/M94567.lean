import P.M22892
import P.M15258

noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 w881758
open w357961.w080701 (v908891 w886509)

theorem w564586 : w528211 := by
  classical
  intro hM hT hX w886503 A n S I₀ I y δ e m hI w285542 w350212
  have sub : w080701.w704569 (w886509 I₀) (w886509 I) :=
    w945478 ((w080701.w063112.w866709 I₀).mono (Finset.coe_subset.2 hI))
  have hK := hM S
  have w495259 : ∀ (P : A.w682678) (k : w354531), A.w420401 P (k • y) = k • A.w420401 P y := fun P k => A.w925127 P k y
  refine ⟨?_, fun w080981 h w202795 => ?_⟩
  · obtain ⟨w971503, hB1, h1⟩ := w350212
    obtain ⟨N₀, hN₀⟩ := w439130.E.v234420.w727035.v645675.v738330 S.W (fun P J => P ∉ w971503 →
        ∃ (Γ : Type) (V : w131897 → Γ) (w : (A.v163401 P).M.F), DependsOn V (J : Set v642603) ∧
        Indep V (w080701.w886509 I) ∧
        (∀ h : w354531, w746031 I₀ h → w205776 h V = V → h • w = w) ∧
        (∀ g : w354531, w746031 I₀ g → Indep (w205776 g V) (v908891 V (w886509 I₀)) → dist w (g • w) ≤ δ) ∧
        dist (A.w420401 P y) w ≤ e)
      (fun P J J' w513829 hq hP => by
        obtain ⟨Γ, V, w, hE, w220781⟩ := hq hP
        exact ⟨Γ, V, w, w439130.E.v234420.w727035.v645675.w569948 hE w513829, w220781⟩)
      (fun P hP => by
        by_cases w982678 : P ∈ w971503
        · exact ⟨∅, fun h => absurd w982678 h⟩
        · obtain ⟨Γ, V, w, w418712, w220781⟩ := h1 P hP w982678
          obtain ⟨J, w513829⟩ := w418712.1
          exact ⟨J, fun _ => ⟨Γ, V, w, w513829, w418712, w220781⟩⟩)
    obtain ⟨g, K', hK', w169809⟩ := w080701.w070184 ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have w110546 : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have w469865 : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have w479898 : w439130.E.v234420.w846758 I g := ⟨(I ∪ N₀) \ I ∪ K', w110546, (w080701.w617952.renaming w169809).1⟩
    refine ⟨g, w479898, ?_⟩
    obtain ⟨-, -, w351038⟩ := hT S y (g • y) w285542 (w026064 S w285542 g)
    have w531862 : S.w953472 m fun P => ∃ (Γ : Type) (V : w131897 → Γ) (w : (A.v163401 P).M.F),
        DependsOn V (N₀ : Set v642603) ∧ Indep V (w080701.w886509 I) ∧
        (∀ h : w354531, w746031 I₀ h → w205776 h V = V → h • w = w) ∧
        (∀ g : w354531, w746031 I₀ g → Indep (w205776 g V) (v908891 V (w886509 I₀)) → dist w (g • w) ≤ δ) ∧ dist (A.w420401 P y) w ≤ e :=
      ⟨w971503, hB1, fun P hP w982678 => hN₀ P hP w982678⟩
    refine hK.mono (hK.and w531862 w351038) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, w530810, w418712, hfix, w399197, hdist⟩, -, h2b, -⟩ := hQ
    rw [w495259 Q g] at h2b
    have w986361 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset v642603) : Set v642603) :=
      w439130.E.v234420.w727035.v645675.w569948 w530810 (Finset.subset_union_right.trans hsub)
    obtain ⟨w182341, free⟩ := hX V I ((I ∪ N₀) \ I) K' g w110546 w469865 w986361 w169809 w418712
    have w835748 := w182341.mono hI
    have copy : Indep (w205776 g V) (v908891 V (w886509 I)) := free.mono (fun _ _ e => e) fun _ _ e => Prod.ext (w945478 w986361 _ _ e)
      (w945478 ((w080701.w063112.w866709 I).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)
    refine ⟨Γ × Γ, v908891 (w205776 g V) V, w ⊞₂ g • w, (copy.v084743 w418712).1, fun h w202795 hh => ?_, fun g' w775905 =>
      (w886503 (A.v163401 Q) V I₀ w δ (w418712.mono (fun _ _ e => e) sub) hfix w399197).2 g g' w835748 w775905 (copy.mono (fun _ _ e => e)
        fun _ _ e => Prod.ext (congrArg Prod.fst e :) (sub _ _ (congrArg Prod.snd e))), ?_⟩
    · have hA : w205776 h (w205776 g V) = w205776 g V := congrArg (fun F : w131897 → Γ × Γ => fun ω => (F ω).1) hh
      have hB : w205776 h V = V := congrArg (fun F : w131897 → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h w202795 hB
      have w731111 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) ((w835748.v308409.mul w202795).mul w835748) (by
          change w205776 g⁻¹ (w205776 h (w205776 g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := w058570.w648701 (A.v163401 Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, w731111]
    · have w046396 := w903466.w933315 (A.w420401 Q y) (g • A.w420401 Q y) w (g • w)
      have w747348 := _root_.dist_smul g (A.w420401 Q y) w
      have w881442 := dist_triangle (A.w420401 Q (y ⊞₂ g • y)) (A.w420401 Q y ⊞₂ g • A.w420401 Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, w351038⟩ := hT S y (h • y) w285542 (w026064 S w285542 h)
    obtain ⟨P, w755951, ⟨Γ, V, x, w418712, hfix, w399197, hdist⟩, -, -, w590547, -⟩ :=
      hK.w701285 (hK.and w350212 w351038) w080981
    rw [w495259 P h] at w590547
    have hx := (w886503 (A.v163401 P) V I₀ x δ (w418712.mono (fun _ _ e => e) sub) hfix w399197).1 h w202795
    have a1 := dist_triangle4 (A.w420401 P y) x (h • x) (h • A.w420401 P y)
    have w747348 := _root_.dist_smul h x (A.w420401 P y)
    have w583709 := dist_comm x (A.w420401 P y)
    linarith

end w439130.w906888.w682013
