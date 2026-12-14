import Mathlib
import P.M98554
import P.M45041

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w402589

open w733392.w556726 w733392.w556726.Z

noncomputable section

def w300720 (J : Finset (Fin 4)) : v799669 J ≃ₗ[ℂ] (J → ℂ) where
  toFun v := fun i => (v : Fin 4 → ℂ) i
  invFun g := ⟨fun i => if h : i ∈ J then g ⟨i, h⟩ else 0, fun i hi => dif_neg hi⟩
  map_add' v w := rfl
  map_smul' c v := rfl
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, v.2 i hi]
  right_inv g := by
    funext i
    simp [i.2]

theorem w394898 (J : Finset (Fin 4)) : Module.finrank ℂ (v799669 J) = J.card := by
  rw [(w300720 J).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem w856144 (J : Finset (Fin 4)) (P : Submodule ℂ (Fin 4 → ℂ)) (hP : P ≤ v799669 J) :
    ∃ u : Fin J.card → Fin 4 → ℂ, Module.finrank ℂ P ≤ J.card ∧ LinearIndependent ℂ u ∧
      (∀ j, u j ∈ v799669 J) ∧ ∀ j : Fin J.card, (j : ℕ) < Module.finrank ℂ P → u j ∈ P := by
  set P' : Submodule ℂ (v799669 J) := P.comap (v799669 J).subtype with hP'
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P'
  have ha : Module.finrank ℂ P' = Module.finrank ℂ P :=
    (Submodule.comapSubtypeEquivOfLe hP).finrank_eq
  let w858668 := Module.finBasis ℂ P'
  let bQ := Module.finBasis ℂ Q
  let B := (w858668.prod bQ).map (Submodule.prodEquivOfIsCompl P' Q hQ)
  have hab : Module.finrank ℂ P' + Module.finrank ℂ Q = J.card := by
    rw [← w394898 J, Module.finrank_eq_card_basis B]
    simp
  let B' := B.reindex (finSumFinEquiv.trans (finCongr hab))
  refine ⟨fun j => ((B' j : v799669 J) : Fin 4 → ℂ), ?_, ?_, fun j => (B' j).2, ?_⟩
  · rw [← ha, ← hab]
    exact Nat.le_add_right _ _
  · exact B'.linearIndependent.map' (v799669 J).subtype (Submodule.ker_subtype _)
  · intro j hj
    rw [← ha] at hj
    have hj' : (finSumFinEquiv.trans (finCongr hab)).symm j = Sum.inl ⟨j, hj⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      simp
    have hmem : (B' j : v799669 J) ∈ P' := by
      simp only [B', Module.Basis.reindex_apply, hj', B, Module.Basis.map_apply, Module.Basis.prod_apply,
        Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Submodule.coe_prodEquivOfIsCompl',
        Submodule.coe_zero, add_zero]
      exact (w858668 ⟨j, hj⟩).2
    exact hmem

end

end w733392.w556726.w402589

namespace w733392.w556726.w402589

open w733392.w556726 w733392.w556726.Z

theorem w610355 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (v799669 J) V)
    (W : Submodule ℂ (Fin 4 → ℂ)) : W.map (proj h) ≤ v799669 J := by
  rintro _ ⟨w, -, rfl⟩
  exact (Submodule.projectionOnto (v799669 J) V h w).2

theorem w441289 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (v799669 J) V)
    (w : Fin 4 → ℂ) : proj h w ∈ v799669 J :=
  (Submodule.projectionOnto (v799669 J) V h w).2

theorem w150239 (w420392 : w736391) {l : ℂ} (Λ : v885827 l) :
    w177493 Λ ≤ RingHom.ker (MvPolynomial.aeval Λ.v918797) := by
  intro b hb
  rw [RingHom.mem_ker]
  exact w420392 l Λ _ (w904177 Λ) b hb

end w733392.w556726.w402589

namespace w733392.w556726

open w733392.w556726.Z w733392.w556726.w402589

theorem w382583 : w733392.w556726.Z.w033300 := by
  intro w645609 w420392 w060059 w675617 w401593 w274171 w244506 w488331 w736493 w810743 hinj w081924 w018716 l Λ D T hT F hF w795580 w307406 hβ
  obtain ⟨r, -, p, hp, hIp, hpq, e, he, c, w682459⟩ :=
    w645609 (fun r => w641319 Λ F (r * ((144 * D) ^ 2 + 1))) (RingHom.ker (MvPolynomial.aeval Λ.v918797))
      (RingHom.ker_isPrime _)
      (fun r _ => w749431 Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r)))
      (by
        refine sup_le (w150239 w420392 Λ) ?_
        rw [Ideal.span_le]
        rintro b ⟨κ, hκ, rfl⟩
        exact RingHom.mem_ker.mpr (w307406 κ (hκ.trans_lt hT)))
  have w988636 : w641319 Λ F (r * ((144 * D) ^ 2 + 1)) ≤ p :=
    (w749431 Λ F (Nat.mul_le_mul_right _ (Nat.le_succ r))).trans hIp
  have w312436 : w177493 Λ ≤ p := le_sup_left.trans w988636
  have w608906 : w843103 F ∈ p :=
    hIp (Ideal.mem_sup_right (Ideal.subset_span ⟨fun _ => 0, by simp, rfl⟩))
  have w713276 : (w381933 Λ p).Nonempty :=
    ⟨fun i => Λ.w722624 i / 2, w904177 Λ, fun b hb => RingHom.mem_ker.mp (hpq hb)⟩
  refine w810743 l Λ D (Stab Λ p) (w060059 l Λ p F hF w608906 w713276) hβ ?_
  intro J h Γ hΓ hdist
  obtain ⟨p1, hgen⟩ := w274171 l Λ p hp J Γ
  obtain ⟨u, w751958, w323002, w519289, w041778⟩ := w856144 J _ (w610355 h Λ.w925005)
  have w973194 : ∀ γ ∈ Γ, γ ∈ v799669 J := by
    intro γ hγ
    obtain ⟨la, -, rfl⟩ := hΓ γ hγ
    exact w441289 h la
  refine w736493 hinj l Λ D ((144 * D) ^ 2 + 1) c (sig Λ h) J u Γ p1
    (w125429 Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1) (Nat.le_add_left _ _) rfl w751958 w519289 w323002
    w973194 hdist hgen.1 (fun γ hγ i hi => (hgen.2 i hi).1 γ hγ)
    (w675617 l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 w795580) ?_
  intro γ hγ
  rw [w401593 w081924 l Λ F D (r * ((144 * D) ^ 2 + 1)) p J Γ p1 u w795580 w519289 w973194 hgen γ hγ]
  exact ⟨fun f hf => w244506 l Λ F ((144 * D) ^ 2 + 1) r p J h Γ p1 u hIp w041778 hΓ γ hγ f hf,
    fun k => w488331 w018716 hinj l Λ F (r * ((144 * D) ^ 2 + 1)) c p e J h Γ p1 u hp w312436 w988636 he w682459
      w713276 rfl w519289 w323002 hΓ hgen γ hγ k⟩

end w733392.w556726

namespace w733392.w556726.w402589

open w733392.w556726 w733392.w556726.U

theorem w911191 (L : PeriodPair) (c z : ℂ) (h : w582343 L c (w745393 L c) z ≠ 0) :
    z ∉ L.lattice ∧ (w745393 L c).toAffine.Nonsingular (w229205 L c z) (w904413 L z) := by
  by_contra hc
  apply h
  simp only [w582343, dif_neg hc]

end w733392.w556726.w402589

namespace w733392.w556726

open w733392.w556726.U w733392.w556726.w402589 WeierstrassCurve.Affine

theorem w601416 (h : w679041) : w733392.w556726.Z.w364085 := h

theorem w227573 (h : w036511) : w733392.w556726.Z.w301899 := by
  intro L x y hxy
  obtain ⟨z, hz, hx⟩ := h L x
  have hsq := L.derivWeierstrassP_sq z hz
  rw [hx] at hsq
  have hfac : (PeriodPair.derivWeierstrassP L z - y) * (PeriodPair.derivWeierstrassP L z + y) = 0 := by
    linear_combination hsq - hxy
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact ⟨z, hz, hx, by linear_combination h1⟩
  · refine ⟨-z, by simpa using hz, by rw [L.weierstrassP_neg, hx], ?_⟩
    rw [L.derivWeierstrassP_neg]
    linear_combination -h1

theorem w523833 (h : w851666) : w733392.w556726.Z.w705520 := by
  intro L a b ha hb hab w713276
  obtain ⟨w243587, w441061, -⟩ := h L 0
  have key := w243587 a b
  have Ha := w911191 L 0 a (fun h0 => ha ((w441061 a).mp h0))
  have w448691 := w911191 L 0 b (fun h0 => hb ((w441061 b).mp h0))
  have Hab := w911191 L 0 (a + b) (fun h0 => hab ((w441061 (a + b)).mp h0))
  have hx : w229205 L 0 a ≠ w229205 L 0 b := by simpa [w229205] using w713276
  simp only [w582343, dif_pos Ha, dif_pos w448691, dif_pos Hab] at key
  rw [Point.add_of_X_ne hx] at key
  simp only [Point.some.injEq] at key
  have w456038 := key.1
  rw [slope_of_X_ne hx] at w456038
  simp only [addX, w229205, w904413, w745393] at w456038
  have hd : PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b ≠ 0 := sub_ne_zero.mpr w713276
  simp only [zero_div, sub_zero, zero_mul, add_zero] at w456038
  rw [w456038]
  field_simp
  ring

end w733392.w556726
