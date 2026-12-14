import Mathlib
import P.M10184

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Metric Set

theorem w186441.v569708 {X V : Type} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set X}
    {H : X → V} {v d : V} {a b c : ℝ} {σ σ' : ℝ → X} (h : Lift U H v d a b σ) (h' : Lift U H v d b c σ')
    (e : σ b = σ' b) : Lift U H v d a c fun t => if t ≤ b then σ t else σ' t :=
  ⟨((h.1.congr fun t ht => if_pos ht.2).union_of_isClosed (h'.1.congr fun t ht => by
      rcases ht.1.eq_or_lt with rfl | h1
      exacts [(if_pos le_rfl).trans e, if_neg h1.not_ge]) isClosed_Icc isClosed_Icc).mono
    Icc_subset_Icc_union_Icc, fun t ht => by
      beta_reduce
      split_ifs with h1
      exacts [h.2 t ⟨ht.1, h1⟩, h'.2 t ⟨le_of_not_ge h1, ht.2⟩]⟩

theorem w072058 : v575289 → w989819 → w053411 → w186441 := by
  classical
  intro w456038 w824431 w950748 X V _ _ _ _ _ _ C M b ξ F u E hN hC hF hL hE
  obtain ⟨ρ, r1, -, r2⟩ := hN.w749805
  have w080042 := (w456038 X C).1 hN.smooth ℝ M ρ (((w456038 X C).2.2.2.2.1 M ρ).2 r1)
  obtain ⟨w475049, -, w303567⟩ := w824431 X _ _ _ hL
  obtain ⟨ε, hε, hs⟩ := w303567 E E.finite_toSet.isCompact fun x hx => (hE x hx).1
  obtain ⟨R₀, hR₀⟩ := (E.finite_toSet.image ρ).bddAbove
  obtain ⟨R, -, -, h1⟩ := w950748 X _ _ _ ρ R₀ E Subtype.val (fun _ => (0, 1)) hL w080042 r2
    fun x => ⟨(hE x x.2).1, hR₀ ⟨x, x.2, rfl⟩, by simp⟩
  have h2 : ∀ x : E, ∃ c σ, u x < c ∧ Lift C.U (fun x => (F x, u x)) (0, 0) (0, 1) (u x - ε / 2) c σ ∧
      σ (u x) = x ∧ w199456 C.U (fun x => (F x, ρ x - R)) (σ c) := fun x => by
    obtain ⟨τ, σ, h2, h3, h4, h5, ζ, w911673, h7⟩ := h1 x
    obtain ⟨s, s1, s2, w624511⟩ := hs x x.2
    rw [(hE x x.2).2] at s1 s2 w624511 h3
    have w376869 : ∀ t ∈ Icc (u x - ε / 2) (u x), ((0, t) : V × ℝ) ∈ ball (0, u x) ε := fun t ht => by
      rw [mem_ball, dist_prod_same_left, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have w004267 : ∀ t ∈ Icc (u x) (u x + τ), t - u x ∈ Icc 0 τ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨u x + τ, _, by linarith, w186441.v569708 (σ := fun t => s (0, t)) (σ' := fun t => σ (t - u x))
      ⟨s1.comp (by fun_prop) w376869, fun t ht => by simpa using w624511 _ (w376869 t ht)⟩
      ⟨h3.1.comp (by fun_prop) w004267, fun t ht => by simpa using h3.2 _ (w004267 t ht)⟩ (by simp [s2, h4]),
      (if_pos le_rfl).trans s2, ?_⟩
    rw [if_neg (by linarith), add_sub_cancel_left]
    obtain ⟨w754179, w206190⟩ := h3.2 τ ⟨h2.le, le_rfl⟩
    have h12 := hL.1.mem_nhds w754179
    have h13 := hL.2.2 _ w754179
    refine ⟨w754179, Prod.ext (by simpa using congrArg Prod.fst w206190) (sub_eq_zero.2 h5), ?_⟩
    rw [(((hL.2.1.differentiableOn one_ne_zero).hasFDerivAt h12).fst.prodMk
      (((w080042.differentiableOn one_ne_zero).hasFDerivAt h12).sub_const R)).fderiv]
    generalize fderiv ℝ (fun x => (F x, u x)) (σ τ) = L at w911673 h13
    have w428469 : Function.Injective (((ContinuousLinearMap.fst ℝ V ℝ).comp L).prod (fderiv ℝ ρ (σ τ))) :=
      (injective_iff_map_eq_zero _).2 fun η h => by
        have w428469 : η = (L η).2 • ζ := h13.1 (Prod.ext (by simpa [w911673] using congrArg Prod.fst h) (by simp [w911673]))
        have w147580 : fderiv ℝ ρ (σ τ) η = 0 := congrArg Prod.snd h
        rw [w428469, map_smul, smul_eq_zero_iff_left h7] at w147580
        rw [w428469, w147580, zero_smul]
    exact ⟨w428469, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (LinearEquiv.ofBijective L.toLinearMap h13).finrank_eq (f := ContinuousLinearMap.toLinearMap _)).1 w428469⟩
  choose c σ h3 h4 h5 w911673 using h2
  let Z := Finset.univ.image fun x => σ x (c x)
  choose x x1 w838305 using fun z : Z => Finset.exists_min_image (Finset.univ.filter fun x => σ x (c x) = z)
    (fun x => u x) (by simpa [Z, Finset.filter_nonempty_iff] using Finset.mem_image.1 z.2)
  refine ⟨Z.card, _, _, fun j => σ (x (Z.equivFin.symm j)), hC _ _ (fun l => ?_) Z
    (Finset.forall_mem_image.2 fun x _ => w911673 x), fun j => h4 _, fun y hy => ?_⟩
  · refine .congr (fun y _ => ?_) ((hF (l.comp (.inl ℝ V ℝ))).add (zero_add M ▸ (w704041.const (l (0, 1))).mul
      (r1.add ((w704041.const (-R)).mono M.zero_le))))
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ContinuousLinearMap.comp_apply, ← map_add]
    simp [sub_eq_add_neg]
  · let z : Z := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨y, hy⟩)⟩
    have h7 := w838305 z ⟨y, hy⟩ (by simp [z])
    have w376869 : σ (x z) (c (x z)) = σ ⟨y, hy⟩ (c ⟨y, hy⟩) := (Finset.mem_filter.1 (x1 z)).2
    have w004267 : ∀ x, u (σ x (c x)) = c x := fun x => by
      simpa using congrArg Prod.snd ((h4 x).2 _ ⟨by linarith [h3 x], le_rfl⟩).2
    have w754179 : c ⟨y, hy⟩ = c (x z) := by rw [← w004267, ← w376869, w004267]
    have w206190 := h3 ⟨y, hy⟩
    have h12 := h4 ⟨y, hy⟩
    rw [w754179] at w376869 w206190 h12
    have h13 : Icc (u y - ε / 2) (c (x z)) ⊆ Icc (u (x z) - ε / 2) _ := Icc_subset_Icc_left (by linarith)
    refine ⟨Z.equivFin z, u y, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨⟨by linarith, w206190⟩, (w475049 _ _ _ _ ((h4 _).1.mono h13) h12.1 (fun t ht => ⟨((h4 _).2 t (h13 ht)).1,
      (h12.2 t ht).1, ((h4 _).2 t (h13 ht)).2.trans (h12.2 t ht).2.symm⟩) ⟨_, ⟨by linarith, le_rfl⟩, w376869⟩ _
      ⟨by linarith, w206190.le⟩).trans (h5 ⟨y, hy⟩)⟩

end w160848.K
