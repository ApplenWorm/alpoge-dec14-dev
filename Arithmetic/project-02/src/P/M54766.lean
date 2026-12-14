import P.M14858
import P.M54676

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w345833 : w595859 := by
  intro hS hE hX hB hPa hC hL hK hR w924505 L _ S G e ζ lam D
  obtain ⟨hd, -, -, w965006, w357076, -, -⟩ := hS L S
  obtain ⟨w875864, w196122, -, w475049, w303567, w824431, w353047, -⟩ := hK L S G e ζ lam D
  obtain ⟨r1, -, w080042, w773159, w126696⟩ := hR L S G e ζ lam D
  obtain ⟨f, f1, f2, w207706, w816711⟩ := w924505 L S D.w093986
  have nn : ∀ {V : Type} [AddCommGroup V] [Module L V] (T : End L V) (W : Submodule L V), 0 ≤ v662275 e ζ T W :=
    fun T W => by unfold v662275; positivity
  obtain ⟨x1, -, w862646⟩ := hX L _ _ e ζ G.T (LinearMap.funLeft L L G.π.symm) _ f r1 fun q hq => by
    funext β
    obtain ⟨β, rfl⟩ := G.π.surjective β
    rw [LinearMap.funLeft_apply, Equiv.symm_apply_apply, f1 _ (r1.map q hq), f1 q hq]
    by_cases h : β ∈ S.w076362
    · rw [if_pos h, if_pos ((w475049 β).2.2 h), w126696 q hq β (mem_filter.1 h).1]
    · rw [if_neg h, if_neg fun h' => h ((w475049 β).2.1 h')]
  rw [f2] at x1
  rw [f2, w207706] at w862646
  have hA : G.A e ζ =
      v662275 e ζ G.T (⨆ i, v804236 S i) + v662275 e ζ (LinearMap.funLeft L L G.π.symm) (w140197 L S.w076362 S.w278090) := by
    simp only [v298013.A, v662275, w862646, Nat.cast_add, add_mul, sum_add_distrib]
  have hM : w754151 e ζ G.T (S.w380327 2 0) =
      w754151 e ζ G.T (⨆ i, v804236 S i) + w754151 e ζ (LinearMap.funLeft L L G.π.symm) (w140197 L S.w076362 S.w278090) := by
    simp only [w754151, w862646, Nat.cast_add, sum_add_distrib]
  obtain ⟨p1, p2⟩ := hPa L _ e ζ S.w076362 S.w278090 G.π D.pos D.prim w196122 fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (w357076 D.w093986 β hn).2 hβ
    ⟨(w475049 β).2.2 hβ, h.2, (w965006 β hn h.1).2.1, (w965006 β hn h.1).2.2.1, w303567 β hβ⟩
  have ind : iSupIndep (v804236 S) := fun i => by
    refine Submodule.disjoint_def.2 ?_
    rintro _ ⟨y, -, rfl⟩ h
    have : (⨆ j, ⨆ (_ : j ≠ i), v804236 S j) ≤ LinearMap.ker (LinearMap.proj i) := iSup₂_le fun j hj => by
      rintro _ ⟨z, -, rfl⟩
      simp [Pi.single_eq_of_ne hj.symm]
    have h0 : y = 0 := by simpa using this h
    rw [h0, map_zero]
  obtain ⟨B, w747348, w583709, w462446⟩ := hB L _ _ e ζ G.T (v804236 S) G.σ x1 w875864 ind w080042
  have hB0 : 0 ≤ 4 * B := le_trans (sum_nonneg fun i _ => Nat.cast_nonneg _) w462446
  have tr : ∀ i φ, G.w588642 1 i φ → 0 < S.d i →
      v662275 e ζ G.T (v804236 S i) = v662275 e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.w426872 i)) ∧
      w754151 e ζ G.T (v804236 S i) = w754151 e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.w426872 i)) := fun i φ h hi => by
    have := (hX L _ _ e ζ _ G.T _ (LinearMap.single L S.K i) (hC L _ _ _ φ e ζ _ _ ((w353047 1 i φ h).2.2 hi)).1
      fun v _ => (w773159 i φ h v).symm).2.2
    simp only [LinearMap.ker_single, inf_bot_eq, show ∀ j, v490912 ζ (pull (S.X i) φ) ⊥ j = 0 by simp [v490912],
      zero_add] at this
    simp only [v662275, w754151, this, v804236, and_self]
  have w389279 : ∀ i, G.σ i = i → v662275 e ζ G.T (v804236 S i) ≤ G.A e ζ := fun i hi => by
    have := single_le_sum (s := univ.filter fun i => G.σ i = i) (fun i _ => nn G.T (v804236 S i))
      (mem_filter.2 ⟨mem_univ i, hi⟩)
    have := nn (LinearMap.funLeft L L G.π.symm) (w140197 L S.w076362 S.w278090)
    linarith
  have s0 : 0 ≤ ∑ i with G.σ i = i, v662275 e ζ G.T (v804236 S i) := sum_nonneg fun i _ => nn _ _
  have w570428 := nn (LinearMap.funLeft L L G.π.symm) (w140197 L S.w076362 S.w278090)
  refine ⟨?_, fun i φ h hi => (tr i φ h hi).1 ▸ w389279 i h.1, fun i h hi => ?_, ?_⟩
  · have : ∑ i with G.σ i = i, w754151 e ζ G.T (v804236 S i) ≤ 2000 * ∑ i with G.σ i = i, v662275 e ζ G.T (v804236 S i) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rcases (D.w093986.1 i).1.eq_or_lt with h | h
      · rw [w816711 i h.symm]
        simp [w754151, v662275, show ∀ j, v490912 ζ G.T ⊥ j = 0 by simp [v490912]]
      · obtain ⟨φ, hφ⟩ := w824431 1 i (mem_filter.1 hi).2
        rw [(tr i φ hφ h).1, (tr i φ hφ h).2]
        exact (hL L _ _ _ φ e ζ _ _ ((w353047 1 i φ hφ).2.2 h)).1
    linarith
  · have h0 : 0 < S.d i := by omega
    by_cases hσ : G.σ i = i
    · obtain ⟨φ, hφ⟩ := w824431 1 i hσ
      refine le_trans ?_ (w389279 i hσ)
      rw [(tr i φ hφ h0).1]
      exact (hL L _ _ _ φ e ζ _ _ ((w353047 1 i φ hφ).2.2 h0)).2 (fun h' => h (by rwa [h'] at hφ)) (by omega)
    · obtain ⟨φ, hφ⟩ := w824431 0 i rfl
      have c2 := (hC L _ _ _ φ e ζ _ _ ((w353047 0 i φ hφ).2.2 h0)).2.1
      have w915672 : finrank L (v804236 S i) = finrank L ((S.X i).R 2 (S.w426872 i)) :=
        (Submodule.equivMapOfInjective _ (Pi.single_injective i) _).finrank_eq.symm
      have w905775 : (8 : ℝ) ≤ finrank L (v804236 S i) := by exact_mod_cast (by omega : 8 ≤ finrank L (v804236 S i))
      have := single_le_sum (s := univ.filter fun i => G.σ i ≠ i) (f := fun i => (finrank L (v804236 S i) : ℝ))
        (fun i _ => Nat.cast_nonneg _) (mem_filter.2 ⟨mem_univ i, hσ⟩)
      linarith
  · have : (G.w043798.card : ℝ) ≤ 8 * v662275 e ζ (LinearMap.funLeft L L G.π.symm) (w140197 L S.w076362 S.w278090) := by
      unfold v298013.w043798
      convert p2
    linarith

end w439130.w902588.w526801
