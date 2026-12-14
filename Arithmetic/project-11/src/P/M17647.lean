import P.M76412
import P.M03997
import P.M09587
import P.M57891
import P.M67399
import P.M28913

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D
private theorem w569116.w104134 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (w775528 : w569116 Ω)
    {v : w877358 Ω}
    {b b' : w340002} {e e' : ℕ} (h : w775528.Over v b e) (h' : w775528.Over v b' e') : e = e' := by
  have hlt : ∀ k : ℕ, 0 < k → WithZero.exp (-k : ℤ) < 1 := fun k hk => by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have w917417 : b = b' := by
    by_contra w713276
    have h1 : v.1 (algebraMap w340002 Ω (b' - b)) = 1 := v.2.2 _ (sub_ne_zero.mpr (Ne.symm w713276))
    have h2 : algebraMap w340002 Ω (b' - b) = (w775528.t - algebraMap w340002 Ω b) - (w775528.t - algebraMap w340002 Ω
        b') := by
      rw [map_sub]; ring
    have h3 := v.1.map_sub (w775528.t - algebraMap w340002 Ω b) (w775528.t - algebraMap w340002 Ω b')
    rw [← h2, h1, h.2, h'.2] at h3
    exact absurd h3 (not_le.mpr (max_lt (hlt e h.1) (hlt e' h'.1)))
  subst w917417
  have h4 := WithZero.exp_injective (h.2.symm.trans h'.2)
  omega

theorem w571678 : w002584 := by
  classical
  unfold w002584 w768806
  intro w887421 w114902 hPK hU hN K _ _ δ Λ M i Ω _ _ w775528 y hg
  obtain ⟨w110546, w256083⟩ := M.w726426 i w775528 y hg
  have hδ : 1 ≤ δ := w110546.trans w256083
  obtain ⟨hfin, hcard⟩ := M.w875465 i w775528 y w887421 hU hg
  have w779278 : ∀ v : w877358 Ω, ∃ e : ℕ, ∃ W : Submodule w340002 (Fin (2 * δ ^ 3 + 1) × Fin δ → w340002),
      v ∈ w775528.w825250 → (∃ b, w775528.Over v b e) ∧ W ≠ ⊤ ∧
        ∀ c ∉ W, v.1 (w775528.d (M.w174628 i w775528 y c)) = exp (e - 1 : ℤ) := by
    intro v
    by_cases w573381 : v ∈ w775528.w825250
    · obtain ⟨b, e, w330382, he⟩ := w573381
      obtain ⟨W, hW, w292249⟩ := M.w706887 i w775528 y w887421 w114902 hPK hU hg w330382 he
      exact ⟨e, W, fun _ => ⟨⟨b, w330382⟩, hW, w292249⟩⟩
    · exact ⟨0, ⊤, fun h => absurd h w573381⟩
  choose w772004 WF hF using w779278
  have hε : Function.Injective fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1 := by
    intro p q hpq
    simp only at hpq
    have hp2 := p.2.isLt
    have w423175 := q.2.isLt
    have h2 : (p.2 : ℕ) = q.2 := by
      have := congrArg (· % δ) hpq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt w423175] using this
    have h1 : (p.1 : ℕ) = q.1 := by
      have := congrArg (· / δ) hpq
      simpa [Nat.add_mul_div_left _ _ (by omega : 0 < δ), Nat.div_eq_of_lt hp2,
          Nat.div_eq_of_lt w423175] using this
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsup : (Finset.univ.sup fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1) ≤
      δ * (2 * δ ^ 3 + 1) := by
    refine Finset.sup_le fun p _ => ?_
    have h1 : (p.1 : ℕ) ≤ 2 * δ ^ 3 := Nat.lt_succ_iff.mp p.1.isLt
    have h2 := p.2.isLt
    have h3 := Nat.mul_le_mul_left δ h1
    nlinarith
  obtain ⟨j, hj, w436931⟩ := w587849 (F := w340002) _ hε hfin.toFinset WF
    (fun v w573381 => (hF v (hfin.mem_toFinset.mp w573381)).2.1)
  have hj' : j ≤ 2 * δ ^ 4 * (δ * (2 * δ ^ 3 + 1)) := by
    refine hj.trans (Nat.mul_le_mul ?_ hsup)
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hcard
  set w := M.w174628 i w775528 y (fun p => (j : w340002) ^ ((p.2 : ℕ) + δ * p.1)) with hw
  have w954715 : w = w775528.v407508 (v080867 ((algebraMap w340002 Ω).comp i) w775528.t y (C M.R)) δ (2 * δ ^ 4)
      (v080867 ((algebraMap w340002 Ω).comp i) w775528.t y (w400037 K δ j) /
        v080867 ((algebraMap w340002 Ω).comp i) w775528.t y (C M.Δ)) := by
    simp only [hw, v827334.w174628, w537337, Algebra.smul_def, map_pow, map_natCast]
  obtain ⟨A', w406981, w505694⟩ := hN K δ Λ _ M i Ω w775528 y (w400037 K δ j) hg (w981840 δ j)
  dsimp only at w505694
  have w933906 := w954715.trans w505694
  have w561134 : IsIntegral (Algebra.adjoin w340002 {w775528.t}) w := by
    rw [w954715]
    exact M.w089446 i w775528 y w887421 hPK hN hg (w981840 δ j)
  have w110784 := M.w929658 i w775528 y hg
  have := w775528.finite
  obtain ⟨w510055, w499421⟩ := w140282 (k := w340002) w775528.t y w hg.2.1
  have w795580 : finrank w340002⟮w775528.t⟯ Ω ^ 2 ≤ δ ^ 2 := Nat.pow_le_pow_left w256083 2
  have w541748 : ∀ v ∈ w775528.w825250,
      {c : w340002 | v.1 (w775528.d w + c • w775528.d y) < exp (w772004 v - 1 : ℤ)}.Subsingleton := fun v w573381 =>
    w983028 v _ _ _
      ((hF v w573381).2.2 _ (w436931 v (hfin.mem_toFinset.mpr w573381)))
  let w528889 : w877358 Ω → Finset w340002 := fun v =>
    if h : {c : w340002 | v.1 (w775528.d w + c • w775528.d y) < exp (w772004 v - 1 : ℤ)}.Finite then h.toFinset else ∅
  have hbF : ∀ v ∈ hfin.toFinset, (w528889 v).card ≤ 1 := by
    intro v w573381
    have hs := w541748 v (hfin.mem_toFinset.mp w573381)
    simp only [w528889, hs.finite, ↓reduceDIte]
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hs ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb)
  set w757149 := w510055.toFinset ∪ hfin.toFinset.biUnion w528889 with w373821
  have w554118 : w757149.card ≤ δ ^ 2 + 2 * δ ^ 4 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [← Set.ncard_eq_toFinset_card _ w510055]
      exact w499421.trans w795580
    · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 1 hbF).trans ?_)
      rw [smul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard
  have hlt : w757149.card < ((Finset.range (δ ^ 2 + 2 * δ ^ 4 + 1)).image fun n : ℕ =>
      (n : w340002)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  obtain ⟨c0, w559513, hc0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨c, w652731, rfl⟩ := Finset.mem_image.mp w559513
  have hc : c ≤ δ ^ 2 + 2 * δ ^ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp w652731)
  have w860387 : w340002⟮w775528.t, w + (c : Ω) * y⟯ = ⊤ := by
    by_contra h
    refine hc0 (Finset.mem_union_left _ (w510055.mem_toFinset.mpr ?_))
    simpa [map_natCast] using h
  have w536415 : ∀ v ∈ w775528.w825250, ¬ v.1 (w775528.d w + (c : w340002) • w775528.d y) < exp (w772004 v - 1 : ℤ) := by
    intro v w573381 h
    refine hc0 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hfin.mem_toFinset.mpr w573381, ?_⟩))
    simp only [w528889, (w541748 v w573381).finite, ↓reduceDIte]
    exact (Set.Finite.mem_toFinset _).mpr h
  have hΛ : 0 ≤ Λ := by
    obtain ⟨-, w783857⟩ := M.sized.1
    exact (Real.log_nonneg (le_max_left _ _)).trans ((w783857 0).2 0)
  have w588766 := w744060 c hδ w406981 M.sized.2.2.1
  have hD : v080867 ((algebraMap w340002 Ω).comp i) w775528.t y (C M.Δ) ≠ 0 := by
    have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
      i.injective.comp (IsFractionRing.injective (𝓞 K) K)
    have h1 : v080867 ((algebraMap w340002 Ω).comp i) w775528.t y (C M.Δ) =
        aeval w775528.t (M.Δ.map (i.comp (algebraMap (𝓞 K) K))) := by
      rw [aeval_def, eval₂_map]
      simp only [v080867, eval₂_C, coe_eval₂RingHom]
      rfl
    rw [h1]
    intro h0
    exact M.ne_zero ((Polynomial.map_eq_zero_iff hinj).mp
        (transcendental_iff.mp w775528.transcendental _ h0))
  have w823260 : v080867 ((algebraMap w340002 Ω).comp i) w775528.t y
      (A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1)) =
      v080867 ((algebraMap w340002 Ω).comp i) w775528.t y A' +
        (c : Ω) * y * v080867 ((algebraMap w340002 Ω).comp i) w775528.t y (C M.Δ) ^ (2 * δ ^ 5 + 1) := by
    simp only [v080867, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, coe_eval₂RingHom,
        map_natCast,
      eval₂_natCast]
  refine ⟨A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1), ?_, ?_⟩
  · unfold v686540 at w588766 ⊢
    exact ⟨w588766.1, fun k => ⟨(w588766.2 k).1, fun l =>
      ((w588766.2 k).2 l).trans (w727354 hδ hΛ hj' hc)⟩⟩
  dsimp only
  rw [w823260, add_div, mul_div_assoc, div_self (pow_ne_zero _ hD), mul_one, ← w933906]
  have hsint : IsIntegral (Algebra.adjoin w340002 {w775528.t}) (w + (c : Ω) * y) :=
    w561134.add ((isIntegral_natCast c).mul w110784)
  refine ⟨hsint, w860387, ?_⟩
  intro v b e w573381 he
  have w012822 : v ∈ w775528.w825250 := ⟨b, e, w573381, he⟩
  obtain ⟨⟨b', hv'⟩, -, w133151⟩ := hF v w012822
  have heq : w772004 v = e := w569116.w104134 w775528 hv' w573381
  have hds : w775528.d (w + (c : Ω) * y) = w775528.d w + (c : w340002) • w775528.d y := by
    rw [Derivation.map_add, ← map_natCast (algebraMap w340002 Ω) c, ← Algebra.smul_def,
        Derivation.map_smul]
  have w112245 := w536415 v w012822
  rw [heq, not_lt, ← hds] at w112245
  refine le_antisymm ?_ w112245
  refine w775528.w116721 w114902 w573381 (w775528.w398225 ?_ hsint)
  have ht : w775528.t = (w775528.t - algebraMap w340002 Ω b) + algebraMap w340002 Ω b := by ring
  rw [ht]
  refine (v.1.map_add _ _).trans (max_le ?_ ?_)
  · rw [w573381.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · by_cases hb : b = 0
    · simp [hb]
    · rw [v.2.2 b hb]

end w403962.w578840
