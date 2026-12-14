import P.M14858
import P.M32220
import P.M44677

noncomputable section

namespace w439130.w902588.w526801

open Module Finset IntermediateField
open scoped NNReal Classical

namespace w298212

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]

theorem v798554 (hC : w325526) (hA : w900823) (t : Ω) (hb : v696127 L t) :
    v114827 (fun b : w267866 L t => min 0 (w553964 (b.1 t))) ∧ v463997 (fun b : w267866 L t => min 0 (w553964 (b.1 t))) = -1 := by
  have hM := hA.mean L Ω t hb
  obtain ⟨B, hB⟩ : ∃ B : v752461 L t, B.1 = ⊥ := ⟨v752461.v906890, rfl⟩
  obtain ⟨w536415, π, -, -, w525868, w553769, -⟩ := hM.w683356 B
  have w846707 : t ∈ B.1 := by
    rw [hB]; exact (⊥ : IntermediateField L⟮t⟯ Ω).algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  let t₀ : B.1 := ⟨t, w846707⟩
  have hnc : ∀ c : L, t₀ ≠ algebraMap L B.1 c := fun c h => hb.trans (by
    rw [show t = algebraMap L Ω c from congrArg Subtype.val h]; exact isAlgebraic_algebraMap c)
  have w404111 : t₀ ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  have hfin := hC.w907986 L B.1 t₀ w404111
  let S := hfin.toFinset
  have hsupp : (Function.support fun P : w877358 L B.1 => ((min 0 (P.v121985 t₀) : ℤ) : ℝ)).Finite :=
    hfin.subset fun P hP h => hP (by simp [h])
  let ψ : w877358 L B.1 →₀ ℝ := Finsupp.ofSupportFinite _ hsupp
  have hψ : ∀ P, ψ P = ((min 0 (P.v121985 t₀) : ℤ) : ℝ) := fun P => rfl
  have w990265 : (fun b : w267866 L t => min 0 (w553964 (b.1 t))) = fun b => ψ (π b) * b.v791575 B := by
    funext b
    have hu := ((hM.w405995 B b).1)
    rw [hψ, show w553964 (b.1 t) = _ from w525868 b t₀, Int.cast_min, Int.cast_zero, min_mul_of_nonneg _ _ hu.le,
      zero_mul]
  rw [w990265]
  refine ⟨(w553769 ψ).1, ?_⟩
  have hfr : finrank L⟮t⟯ B.1 = 1 := by rw [hB]; exact IntermediateField.finrank_bot
  rw [(w553769 ψ).2, hfr, Nat.cast_one, div_one]
  obtain ⟨-, hpd⟩ := hC.w438562 L B.1 t₀ hnc
  have hadj : IntermediateField.adjoin L {t₀} = ⊤ := by
    let f : B.1 →ₐ[L] Ω := { (B.1.val : B.1 →ₐ[L⟮t⟯] Ω).toRingHom with commutes' := fun c => rfl }
    have w428092 : (IntermediateField.adjoin L {t₀}).map f = L⟮t⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1
      (show (x : Ω) ∈ (⊥ : IntermediateField L⟮t⟯ Ω) by rw [← hB]; exact x.2)
    have hy2 : (y : Ω) ∈ (IntermediateField.adjoin L {t₀}).map f := by rw [w428092]; exact y.2
    obtain ⟨z, hz, hzx⟩ := (IntermediateField.mem_map _).1 hy2
    have : z = x := Subtype.ext (hzx.trans hy)
    exact this ▸ hz
  have w590809 : finrank (IntermediateField.adjoin L {t₀}) B.1 = 1 := IntermediateField.finrank_eq_one_iff_eq_top.2 hadj
  have w279919 : (v964276 L t₀).w438562 = 1 := by rw [hpd]; exact_mod_cast w590809
  have hS1 : ψ.support ⊆ S := fun P hP => by
    rw [Set.Finite.mem_toFinset]
    intro h
    rw [Finsupp.mem_support_iff, hψ] at hP
    exact hP (by simp [h])
  have hS2 : (v964276 L t₀).support ⊆ S := fun P hP => by
    rw [Set.Finite.mem_toFinset]
    rw [Finsupp.mem_support_iff, v432712 hC.w907986 w404111] at hP
    exact hP
  rw [Finsupp.sum_of_support_subset ψ hS1 _ fun _ _ => rfl]
  unfold v211053.w438562 at w279919
  rw [Finsupp.sum_of_support_subset _ hS2 _ fun _ _ => by simp] at w279919
  have h3 : ∀ P ∈ S, ψ P = -(((max 0 (-(v964276 L t₀ P)) : ℤ) : ℝ)) := fun P _ => by
    rw [hψ, v432712 hC.w907986 w404111]
    push_cast
    rcases le_total 0 (P.v121985 t₀ : ℝ) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; simp
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have key : ∑ P ∈ S, max 0 (-(v964276 L t₀ P)) = 1 := w279919
  rw [Finset.sum_congr rfl h3, Finset.sum_neg_distrib, ← Int.cast_sum, key, Int.cast_one]

end w298212

theorem w562654 : w310630 := by
  intro hC hA L Ω _ _ _ t hb N
  have hM := hA.mean L Ω t hb
  obtain ⟨w133564, π, -, -, -, w553769, w485110⟩ := hM.w683356 N
  have w187204 : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hnc : ∀ c : L, (⟨t, w187204⟩ : N.1) ≠ algebraMap L N.1 c := fun c h => hb.trans (by
    rw [show t = algebraMap L Ω c from congrArg Subtype.val h]; exact isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hC.w348956 L N.1 ⟨t, w187204⟩ hnc
  let X : Frame L N.1 := ⟨⟨t, w187204⟩, D, hD⟩
  let ψ : w877358 L N.1 →₀ ℝ := Finsupp.mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero X.K
  have w942388 : v599583 N = fun b => ψ (π b) * b.v791575 N := by
    funext b
    show v599583 N b = ((X.K (π b) : ℤ) : ℝ) * b.v791575 N
    rw [w485110 X rfl b]; rfl
  have hs : v114827 (v599583 N) := by rw [w942388]; exact (w553769 ψ).1
  obtain ⟨hps, w527694⟩ := w298212.v798554 hC hA t hb
  refine ⟨hs, ?_⟩
  have h1 : (fun b : w267866 L t => 1 - b.v791575 N) =
      v599583 N - (2 : ℝ) • fun b : w267866 L t => min 0 (w553964 (b.1 t)) := by
    funext b; simp only [v599583, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2s : v114827 ((2 : ℝ) • fun b : w267866 L t => min 0 (w553964 (b.1 t))) :=
    v114827.map₂ hM.both (fun x _ => 2 * x) (by simp) hps hps
  unfold v752461.v745273
  rw [h1, hM.w327158.v121055 hM.both hs h2s, hM.w327158.smul 2 _ hps, w527694]
  ring

end w439130.w902588.w526801
