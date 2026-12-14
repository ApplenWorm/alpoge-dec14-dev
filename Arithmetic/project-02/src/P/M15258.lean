import P.M26108
import P.M77512
import P.M84837
import P.M49337

noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 w439130.E
open w357961.w080701 (v908891 w886509)

theorem w945478 {Γ : Type} {E : w131897 → Γ} {I : Finset v642603} (h : DependsOn E (I : Set v642603)) : w080701.w704569 E (w886509 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem w746031.w238273 {Γ : Type} {E : w131897 → Γ} {I : Finset v642603} {g : w354531} (k : w746031 I g) (h : DependsOn E (I : Set v642603)) :
    w205776 g E = E := funext fun ω => w945478 h _ _ (congrFun k ω)

theorem w746031.mono {I I' : Finset v642603} {g : w354531} (k : w746031 I g) (h : I' ⊆ I) : w746031 I' g :=
  k.w238273 ((w080701.w063112.w866709 I').mono (Finset.coe_subset.2 h))

theorem w746031.mul {I : Finset v642603} {g h : w354531} (k : w746031 I g) (k' : w746031 I h) : w746031 I (g * h) :=
  (congrArg (w205776 g) k').trans k

theorem w746031.v308409 {I : Finset v642603} {g : w354531} (k : w746031 I g) : w746031 I g⁻¹ :=
  (congrArg (w205776 g⁻¹) k).symm.trans (funext fun ω => congrArg (w886509 I) (g.1.symm_apply_apply ω))

theorem w441317 : w942108 := by
  intro Γ E I K K' g hI hK dep w800454 ind
  have w175369 := w080701.w063112.w866709 I
  have keep : w746031 I g := w080701.Renaming.w238273 (w080701.w617952.renaming w800454).1 hI.symm w175369
  have w043798 : Indep (w205776 g E) (w886509 I) := keep ▸ ind.w205776 g
  have both : DependsOn (v908891 (w205776 g E) (w886509 I)) ((I ∪ K' : Finset v642603) : Set v642603) := fun _ _ e =>
    Prod.ext (w800454.v006956 hI dep e) (w175369 fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
  have w560302 := w080701.w188743 (w080701.w063112.w866709 K) both
    (Finset.disjoint_union_right.2 ⟨(hI.mono_right Finset.subset_union_left).symm, hK.symm⟩)
  refine ⟨keep, (w560302.v084743 w043798).2.mono (fun _ _ e => e) fun _ _ e => funext fun n => ?_⟩
  rcases Finset.mem_union.1 n.2 with h | h
  exacts [congrFun (congrArg Prod.snd e) ⟨n, h⟩, congrFun (congrArg Prod.fst e) ⟨n, h⟩]

theorem w175828 : w927243 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w650012, -⟩ := w730737
  intro σ _ _ q _ V I I' E₀ p w922893 w005810 w636585
  obtain ⟨⟨J, w513829⟩, -⟩ := w636585.1
  obtain ⟨g, K, hK, hex⟩ := w080701.w070184 (J \ I') (I ∪ I')
  have w994600 := (w080701.w617952.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : w060389 g V = V := funext fun α => w080701.Renaming.w238273 w994600 hdisj (w922893 α)
  have w441161 := w650012 q V E₀ p w636585 (fun α => ⟨I', w922893 α⟩) g
  rw [hfix] at w441161
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset v642603)) : Set v642603) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact w513829
  have w485398 : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have w528797 := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 w528797
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ w528797))
  have w578199 : DependsOn (fun ω α => w205776 g (E₀ α) ω) (((J ∩ I' ∪ K : Finset v642603)) : Set v642603) :=
    w080701.w617952.v006956 hex w485398 hJ'
  refine ⟨fun α => w205776 g (E₀ α), J ∩ I' ∪ K, w441161, ?_, fun α ω ω' e => congrFun (w578199 e) α⟩
  rw [Finset.disjoint_left] at hK w005810 ⊢
  intro x hxI hx
  rcases Finset.mem_union.1 hx with hx | hx
  · exact w005810 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

private theorem w225110 {K : Type} [Field K] (W : w058570 K) (g : w354531) (z : W.M.F) :
    w225675 (W.v481252 g z).w219048 = w225675 z.w219048 := by
  have e : (W.v481252 g z).w219048 = W.v481252 g z.w219048 := by rw [w560912.w219048, W.w882102]; rfl
  rw [e, w903466.w225675, w903466.w225675, ← (W.w342734 g).dist_eq z.w219048 0, W.w396783]

private theorem w969673 {K : Type} [Field K] (W : w058570 K) (g : w354531) (z : W.M.F) :
    dist z (W.v481252 g z) ≤ 2 * w225675 z.w219048 := by
  have e : dist z (W.v481252 g z) = dist z.w219048 (W.v481252 g z.w219048) := by
    rw [← w560912.w600814 z (W.v481252 g z) (-z.v463997)]
    rfl
  have e0 : dist 0 (W.v481252 g z.w219048) = w225675 z.w219048 := by
    rw [← W.w396783 g, (W.w342734 g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.w219048 (W.v481252 g z.w219048) ≤ dist z.w219048 0 + dist 0 (W.v481252 g z.w219048) := dist_triangle _ _ _
    _ = 2 * w225675 z.w219048 := by rw [e0, two_mul]; rfl

private theorem w962488 {A : v166225} (P : A.w682678) (y : A.M.F) :
    w225675 (A.w420401 P y).w219048 = w225675 y.w219048 := by
  change w225675 ((A.w420401 P y).v933416 (-(A.w420401 P y).v463997)) = w225675 (y.v933416 (-y.v463997))
  rw [v166225.w194888, ← v166225.w997375, v166225.w466093]

theorem w242960 : w985239 := by
  intro w072617 A n S 𝒜 _ _ F I₀ I g y e p m m' w130928 free
  refine (w072617 S).mono ((w072617 S).and w130928 free) le_rfl fun P _ ⟨hx, E, hE, Γ, V, hV, fix⟩ => ?_
  obtain ⟨x, hfix, hd⟩ := hx E hE
  have hr : A.w420401 P (g • y) = g • A.w420401 P y := v166225.w925127 P g y
  have hd' : dist (g • A.w420401 P y) (g • x) ≤ e := by rwa [_root_.dist_smul]
  refine ⟨Γ, V, g • x, hV, fun h k e => ?_, fun h _ _ => ?_, hr ▸ hd'⟩
  · have := hfix (g⁻¹ * h * g) fun α =>
      (congrArg (w205776 g⁻¹) (fix h k e α)).trans (funext fun ω => congrArg (E α) (g.1.symm_apply_apply ω))
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
  · have hz : dist (g • A.w420401 P y) (h • g • A.w420401 P y) ≤ _ := w969673 (A.v163401 P) h (g • A.w420401 P y)
    have hc : w225675 (g • A.w420401 P y).w219048 = w225675 y.w219048 := (w225110 (A.v163401 P) g (A.w420401 P y)).trans (w962488 P y)
    have h₁ := dist_triangle4 (g • x) (g • A.w420401 P y) (h • g • A.w420401 P y) (h • g • x)
    have h₂ : dist (h • g • A.w420401 P y) (h • g • x) ≤ e := by rwa [_root_.dist_smul]
    rw [dist_comm] at hd'
    linarith

end w439130.w906888.w682013
