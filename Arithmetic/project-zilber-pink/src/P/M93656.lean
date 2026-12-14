import Mathlib
import P.M62595
import P.M04783
import P.M04592
import P.M11879

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.Z.w298237

open w099071 (w528275 w974330)

noncomputable section


theorem w060802 (h2f : w637994) {β : Type} [Finite β] [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d, ∀ᶠ m in hyp, Q m d := by
  classical
  obtain ⟨b, hb⟩ := h2f β (fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β)
  refine ⟨b, (h.and hb).mono fun m hm => ?_⟩
  obtain ⟨hm1, w304552⟩ := hm
  rw [dif_pos hm1] at w304552
  exact w304552 ▸ hm1.choose_spec

theorem w421511 {β : Type} [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d : ℕ → β, ∀ᶠ m in hyp, Q m (d m) := by
  classical
  refine ⟨fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β,
    h.mono fun m hm => ?_⟩
  simp only [dif_pos hm]
  exact hm.choose_spec

abbrev v132643 : Type := FractionRing w964983

open Classical in
def toM (f : w091487 → ℂ) : v132643 := if h : f ∈ w964983 then algebraMap w964983 v132643 ⟨f, h⟩ else 0

theorem w088684 {f : w091487 → ℂ} (h : f ∈ w964983) : toM f = algebraMap w964983 v132643 ⟨f, h⟩ := by
  rw [toM, dif_pos h]

theorem w295518 {f g : w091487 → ℂ} (hf : f ∈ w964983) (hg : g ∈ w964983) : toM f = toM g ↔ f = g := by
  rw [w088684 hf, w088684 hg]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective w964983 v132643 h)
  · intro h
    subst h
    rfl

theorem w837363 {f : w091487 → ℂ} (hf : f ∈ w964983) : toM f = 0 ↔ f = 0 := by
  rw [w088684 hf]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective w964983 v132643 (h.trans (map_zero _).symm))
  · intro h
    subst h
    exact map_zero (algebraMap w964983 v132643)

theorem w509576 (c : ℂ) : (fun _ : w091487 => c) ∈ w964983 := w964983.algebraMap_mem c

theorem w158356 (c : ℂ) : toM (fun _ => c) = algebraMap ℂ v132643 c := by
  rw [w088684 (w509576 c), IsScalarTower.algebraMap_apply ℂ w964983 v132643]
  rfl

theorem w173498 {f g : w091487 → ℂ} (hf : f ∈ w964983) (hg : g ∈ w964983) : toM (f * g) = toM f * toM g := by
  rw [w088684 hf, w088684 hg, w088684 (w964983.mul_mem hf hg), ← map_mul]
  rfl

theorem w215032 {f g : w091487 → ℂ} (hf : f ∈ w964983) (hg : g ∈ w964983) : toM (f + g) = toM f + toM g := by
  rw [w088684 hf, w088684 hg, w088684 (w964983.add_mem hf hg), ← map_add]
  rfl

theorem w738720 {f g : w091487 → ℂ} (hf : f ∈ w964983) (hg : g ∈ w964983) : toM (f - g) = toM f - toM g := by
  rw [w088684 hf, w088684 hg, w088684 (w964983.sub_mem hf hg), ← map_sub]
  rfl

theorem w617812 {f : w091487 → ℂ} (hf : f ∈ w964983) (k : ℕ) : toM (f ^ k) = toM f ^ k := by
  rw [w088684 hf, w088684 (w964983.pow_mem hf k), ← map_pow]
  rfl

theorem w057249 {σ : Type} (P : MvPolynomial σ ℂ) (f : σ → w091487 → ℂ) (hf : ∀ j, f j ∈ w964983) :
    (fun s => MvPolynomial.eval (fun j => f j s) P) ∈ w964983 ∧
      MvPolynomial.eval₂ (algebraMap ℂ v132643) (fun j => toM (f j)) P =
        toM (fun s => MvPolynomial.eval (fun j => f j s) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.eval₂_C]
    exact ⟨w509576 a, (w158356 a).symm⟩
  | add p q hp hq =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p + q)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) +
          (fun s => MvPolynomial.eval (fun j => f j s) q) := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_add, hp.2, hq.2, w215032 hp.1 hq.1]
    exact ⟨w964983.add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p * MvPolynomial.X j)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) * f j := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp.2, w173498 hp.1 (hf j)]
    exact ⟨w964983.mul_mem hp.1 (hf j), rfl⟩

theorem w480082 {β : Type} [CommRing β] {σ : Type} (P : MvPolynomial σ ℂ) (f : ℂ →+* β)
    (g : ℂ →+* w211692.Z.v895175 β) (hg : ∀ a, g a = ((fun _ => f a : ℕ → β) : w211692.Z.v895175 β)) (u : ℕ → σ → β) :
    MvPolynomial.eval₂ g (fun j => ((fun m => u m j : ℕ → β) : w211692.Z.v895175 β)) P =
      ((fun m => MvPolynomial.eval₂ f (u m) P : ℕ → β) : w211692.Z.v895175 β) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact hg a
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, hp, hq]
    rfl
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp]
    rfl

theorem w121173 {β : Type} [Zero β] (u : ℕ → β) :
    ((u : ℕ → β) : w211692.Z.v895175 β) = 0 ↔ ∀ᶠ m in hyp, u m = 0 := by
  rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
  rfl

def w839721 {w450000 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ w450000) {n : ℕ} (i k : Fin n)
    (Ψ : Polynomial (Polynomial w099071.w340002)) : MvPolynomial (Fin n) w450000 :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom
    (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
    (MvPolynomial.X k) Ψ

theorem w568208 {w450000 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ w450000) {n : ℕ}
    (i k : Fin n) (Ψ : Polynomial (Polynomial w099071.w340002)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (w839721 hQb i k Ψ) =
      Polynomial.evalEval (v i) (v k) (w099071.C.w211169 w099071.w340002 Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
        (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
        (MvPolynomial.X k))) =
      (Polynomial.evalEvalRingHom (v i) (v k)).comp (w099071.C.w211169 w099071.w340002) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
            (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
            (MvPolynomial.X k))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v i) (v k)).comp (w099071.C.w211169 w099071.w340002)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [w099071.C.w211169]
        · simp [w099071.C.w211169]
      exact RingHom.congr_fun h2 q
    · simp [w099071.C.w211169]
  have := RingHom.congr_fun key Ψ
  simpa [w839721, Polynomial.coe_evalEvalRingHom] using this

theorem w682391 (w234689 : w099071.C.w534748) {w450000 : IntermediateField ℚ ℂ}
    (hQb : algebraicClosure ℚ ℂ ≤ w450000) {n : ℕ} {ι : Type} [Nonempty ι] (p : ι → Fin n → ℂ)
    (q : Fin n → ℂ)
    (h : ∀ F : MvPolynomial (Fin n) w450000, (∀ s, MvPolynomial.aeval (p s) F = 0) →
      MvPolynomial.aeval q F = 0)
    (N : ℕ) (i k : Fin n) (hN : ∀ s, w528275 N (p s i) (p s k)) : w528275 N (q i) (q k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (hN (Classical.arbitrary ι)) (w099071.w684496 _ _)
    · exact h0
  obtain ⟨r, Ψ, hΨ⟩ := w234689 N hN1
  rw [hΨ]
  intro j
  have := h (w839721 hQb i k (Ψ j)) (fun s => by rw [w568208]; exact (hΨ _ _).1 (hN s) j)
  rwa [w568208] at this

theorem w513606 {z : ℂ} (h : 0 < z.im) : w211692.w478872 z = w099071.w478872 z := by
  rw [w211692.w478872, dif_pos h, ← w099071.w018188 ⟨z, h⟩]

theorem w597195 : ¬ (Set.univ : Set w091487).Countable := by
  rw [Set.countable_univ_iff]
  intro hc
  have h1 := Cardinal.mk_le_aleph0_iff.2 hc
  rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)

theorem w359102 (w233372 : w835537) (w513829 : w099071.J.w387937) {f g : w091487 → ℂ} (hf : f ∈ w964983) (hg : g ∈ w964983)
    (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im) (N : ℕ)
    (hN : ∀ s, w528275 N (w211692.w478872 (f s)) (w211692.w478872 (g s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, 0 < M.det ∧
      ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ)) := by
  classical
  have hex : ∀ s, ∃ M : Matrix (Fin 2) (Fin 2) ℤ, w099071.w626052 M (f s) (g s) := fun s => by
    obtain ⟨M, -, -, hM⟩ := w513829 N (f s) (g s) (hfi s) (hgi s)
      (by rw [← w513606 (hfi s), ← w513606 (hgi s)]; exact hN s)
    exact ⟨M, hM⟩
  choose Mf hMf using hex
  have w423081 : ∃ M, ¬ {s | Mf s = M}.Countable := by
    by_contra hcon
    push Not at hcon
    apply w597195
    have e : (Set.univ : Set w091487) = ⋃ M, {s | Mf s = M} := by
      ext s
      simp
    rw [e]
    have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
      inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
    exact Set.countable_iUnion hcon
  obtain ⟨M, hM⟩ := w423081
  obtain ⟨s0, hs0⟩ : {s | Mf s = M}.Nonempty :=
    Set.nonempty_iff_ne_empty.2 (fun he => hM (he ▸ Set.countable_empty))
  refine ⟨M, ?_, ?_⟩
  · have h0 := (hMf s0).1
    rwa [show Mf s0 = M from hs0] at h0
  · let h : w091487 → ℂ := fun s =>
      (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) - g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))
    have hmem : h ∈ w964983 :=
      w964983.sub_mem (w964983.add_mem (w964983.mul_mem (w509576 _) hf) (w509576 _))
        (w964983.mul_mem hg (w964983.add_mem (w964983.mul_mem (w509576 _) hf) (w509576 _)))
    have hz : h = 0 := by
      by_contra w713276
      refine hM (Set.Countable.mono (fun s hs => ?_) (w233372 h hmem w713276))
      have hs' : Mf s = M := hs
      have h1 := (hMf s).2
      rw [hs'] at h1
      show h s = 0
      simp only [h]
      rw [h1]
      ring
    intro s
    have h2 := congrFun hz s
    simp only [h, Pi.zero_apply] at h2
    exact sub_eq_zero.1 h2

theorem w421605 (h4 : w886707) {f : w091487 → ℂ} (hf : f ∈ w964983) (hfi : ∀ s, 0 < (f s).im) :
    (fun s => w211692.w478872 (f s)) ∈ w964983 := by
  obtain ⟨-, -, hQ, hR, w167635, -⟩ := h4 f hf hfi
  have hQ' : (fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ w347464 := hQ
  have hR' : (fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ w347464 := hR
  obtain ⟨w035694, w133356, hQe⟩ := hQ'
  obtain ⟨w146287, w736285, w924505⟩ := hR'
  have w713276 : ∀ s : w091487, w035694 s ^ 3 - w146287 s ^ 2 ≠ 0 := fun s => by
    have hp := w167635 s
    simp only at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = w035694 s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = w146287 s := w924505 s
    rw [← e1, ← e2]
    exact sub_ne_zero.2 hp.2.2.2.1
  change _ ∈ w347464
  refine ⟨fun t => 1728 * w035694 t ^ 3 / (w035694 t ^ 3 - w146287 t ^ 2), fun t ht => ?_, fun s => ?_⟩
  · have h1 : AnalyticAt ℝ (fun t => w035694 t ^ 3) t := (w133356 t ht).pow 3
    have h2 : AnalyticAt ℝ (fun t => w146287 t ^ 2) t := (w736285 t ht).pow 2
    exact (analyticAt_const.mul h1).div (h1.sub h2) (w713276 ⟨t, ht⟩)
  · have hp := w167635 s
    simp only [w211692.w178212] at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = w035694 s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = w146287 s := w924505 s
    show w211692.w478872 (f s) = 1728 * w035694 s ^ 3 / (w035694 s ^ 3 - w146287 s ^ 2)
    rw [← hp.2.2.2.2, e1, e2]

theorem w373247 {C F : Type} [Field C] [Field F] [Algebra C F] (A B : Set F)
    (h : ∀ a ∈ A, a ∈ IntermediateField.adjoin C B) : w211692.v857391 C A ≤ B.encard := by
  have h1 := w211692.S.w156001.w736230 C F A B (fun a ha =>
    isAlgebraic_algebraMap (⟨a, h a ha⟩ : IntermediateField.adjoin C B))
  unfold w211692.v857391 at h1 ⊢
  calc (AlgebraicIndependent.matroid C F).eRk A
      ≤ (AlgebraicIndependent.matroid C F).eRk (A ∪ B) := Matroid.eRk_mono _ Set.subset_union_left
    _ = (AlgebraicIndependent.matroid C F).eRk B := h1
    _ ≤ B.encard := Matroid.eRk_le_encard _ _

theorem w476043 {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F) :
    w211692.v857391 C A ≤ A.encard := Matroid.eRk_le_encard _ _


def w001921 (f : w091487 → ℂ) : w091487 → ℂ := fun s => 2 * Real.pi * Complex.I * f s / 12

def w772004 (E : UpperHalfPlane → ℂ) (f : w091487 → ℂ) : w091487 → ℂ :=
  fun s => if h : 0 < (f s).im then E ⟨f s, h⟩ else 0

theorem w692833 (E : UpperHalfPlane → ℂ) {f : w091487 → ℂ} (hfi : ∀ s, 0 < (f s).im) :
    w772004 E f = fun s => E ⟨f s, hfi s⟩ := by
  funext s
  simp only [w772004, dif_pos (hfi s)]

theorem w210036 (w109557 : Derivation ℂ v132643 v132643)
    (w838079 : ∀ f : w964983, ∃ g : w964983, (g : w091487 → ℂ) = v409239 f ∧
      w109557 (algebraMap w964983 v132643 f) = algebraMap w964983 v132643 g) {f : w091487 → ℂ} (hf : f ∈ w964983) :
    v409239 f ∈ w964983 ∧ w109557 (toM f) = toM (v409239 f) := by
  obtain ⟨g, hg1, hg2⟩ := w838079 ⟨f, hf⟩
  have hm : v409239 f ∈ w964983 := hg1 ▸ g.2
  refine ⟨hm, ?_⟩
  rw [w088684 hf, hg2, w088684 hm]
  congr 1
  exact Subtype.ext hg1

theorem w168867 [IsDomain w964983] (h4 : w886707) (w109557 : Derivation ℂ v132643 v132643)
    (w838079 : ∀ f : w964983, ∃ g : w964983, (g : w091487 → ℂ) = v409239 f ∧
      w109557 (algebraMap w964983 v132643 f) = algebraMap w964983 v132643 g) {f : w091487 → ℂ} (hf : f ∈ w964983)
    (hfi : ∀ s, 0 < (f s).im) :
    w001921 f ∈ w964983 ∧
    w109557 (toM (w772004 EisensteinSeries.E2 f)) = w109557 (toM (w001921 f)) *
      (toM (w772004 EisensteinSeries.E2 f) ^ 2 - toM (w772004 (⇑ModularForm.E₄) f)) ∧
    w109557 (toM (w772004 (⇑ModularForm.E₄) f)) = w109557 (toM (w001921 f)) *
      (4 * (toM (w772004 EisensteinSeries.E2 f) * toM (w772004 (⇑ModularForm.E₄) f) -
        toM (w772004 (⇑ModularForm.E₆) f))) ∧
    w109557 (toM (w772004 (⇑ModularForm.E₆) f)) = w109557 (toM (w001921 f)) *
      (6 * (toM (w772004 EisensteinSeries.E2 f) * toM (w772004 (⇑ModularForm.E₆) f) -
        toM (w772004 (⇑ModularForm.E₄) f) ^ 2)) ∧
    toM (w772004 (⇑ModularForm.E₄) f) ^ 3 - toM (w772004 (⇑ModularForm.E₆) f) ^ 2 ≠ 0 ∧
    toM (fun s => w211692.w478872 (f s)) = 1728 * toM (w772004 (⇑ModularForm.E₄) f) ^ 3 /
      (toM (w772004 (⇑ModularForm.E₄) f) ^ 3 - toM (w772004 (⇑ModularForm.E₆) f) ^ 2) := by
  obtain ⟨ht, hP, hQ, hR, w167635, -⟩ := h4 f hf hfi
  simp only [w692833 _ hfi]
  have ht' : w001921 f ∈ w964983 := ht
  set t0 : w091487 → ℂ := w001921 f with w846707
  set P0 : w091487 → ℂ := fun s => EisensteinSeries.E2 ⟨f s, hfi s⟩ with hP0
  set w828684 : w091487 → ℂ := fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) with w307765
  set w669257 : w091487 → ℂ := fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) with w221876
  have w575759 : ∀ s, v409239 P0 s = v409239 t0 s * (P0 s ^ 2 - w828684 s) ∧
      v409239 w828684 s = v409239 t0 s * (4 * (P0 s * w828684 s - w669257 s)) ∧
      v409239 w669257 s = v409239 t0 s * (6 * (P0 s * w669257 s - w828684 s ^ 2)) ∧ w828684 s ^ 3 ≠ w669257 s ^ 2 ∧
      1728 * w828684 s ^ 3 / (w828684 s ^ 3 - w669257 s ^ 2) = w211692.w478872 (f s) := fun s => by
    have h := w167635 s
    simp only [w211692.w178212] at h
    exact h
  obtain ⟨hdt, w378312⟩ := w210036 w109557 w838079 ht'
  obtain ⟨hdP, w758293⟩ := w210036 w109557 w838079 hP
  obtain ⟨w049608, w655617⟩ := w210036 w109557 w838079 hQ
  obtain ⟨hdR, w054985⟩ := w210036 w109557 w838079 hR
  have w188036 : v409239 P0 = v409239 t0 * (P0 ^ 2 - w828684) := funext fun s => (w575759 s).1
  have w137746 : v409239 w828684 = v409239 t0 * ((fun _ => (4 : ℂ)) * (P0 * w828684 - w669257)) :=
    funext fun s => (w575759 s).2.1
  have w316332 : v409239 w669257 = v409239 t0 * ((fun _ => (6 : ℂ)) * (P0 * w669257 - w828684 ^ 2)) :=
    funext fun s => (w575759 s).2.2.1
  have w713276 : w828684 ^ 3 - w669257 ^ 2 ≠ 0 := by
    intro h
    have h1 := congrFun h ⟨1 / 2, by norm_num, by norm_num⟩
    exact (w575759 _).2.2.2.1 (sub_eq_zero.1 h1)
  have hj := w421605 h4 hf hfi
  have hQR : w828684 ^ 3 - w669257 ^ 2 ∈ w964983 := w964983.sub_mem (w964983.pow_mem hQ 3) (w964983.pow_mem hR 2)
  refine ⟨ht', ?_, ?_, ?_, ?_, ?_⟩
  · rw [w758293, w188036, w173498 hdt (w964983.sub_mem (w964983.pow_mem hP 2) hQ), w738720 (w964983.pow_mem hP 2) hQ,
      w617812 hP, w378312]
  · rw [w655617, w137746, w173498 hdt (w964983.mul_mem (w509576 4) (w964983.sub_mem (w964983.mul_mem hP hQ) hR)),
      w173498 (w509576 4) (w964983.sub_mem (w964983.mul_mem hP hQ) hR), w158356,
      w738720 (w964983.mul_mem hP hQ) hR, w173498 hP hQ, w378312, map_ofNat]
  · rw [w054985, w316332, w173498 hdt (w964983.mul_mem (w509576 6) (w964983.sub_mem (w964983.mul_mem hP hR)
      (w964983.pow_mem hQ 2))), w173498 (w509576 6) (w964983.sub_mem (w964983.mul_mem hP hR) (w964983.pow_mem hQ 2)),
      w158356, w738720 (w964983.mul_mem hP hR) (w964983.pow_mem hQ 2), w173498 hP hR, w617812 hQ, w378312,
      map_ofNat]
  · rw [← w617812 hQ, ← w617812 hR, ← w738720 (w964983.pow_mem hQ 3) (w964983.pow_mem hR 2)]
    intro h
    exact w713276 ((w837363 hQR).1 h)
  · have hne' : toM (w828684 ^ 3 - w669257 ^ 2) ≠ 0 := fun h => w713276 ((w837363 hQR).1 h)
    rw [← w617812 hQ, ← w617812 hR, ← w738720 (w964983.pow_mem hQ 3) (w964983.pow_mem hR 2), eq_div_iff hne',
      ← w173498 hj hQR, show (1728 : v132643) = algebraMap ℂ v132643 1728 from (map_ofNat _ _).symm,
      ← w158356, ← w173498 (w509576 _) (w964983.pow_mem hQ 3),
      w295518 (w964983.mul_mem hj hQR) (w964983.mul_mem (w509576 _) (w964983.pow_mem hQ 3))]
    funext s
    have h1 := (w575759 s).2.2.2.2
    have h2 : w828684 s ^ 3 - w669257 s ^ 2 ≠ 0 := sub_ne_zero.2 (w575759 s).2.2.2.1
    show w211692.w478872 (f s) * (w828684 s ^ 3 - w669257 s ^ 2) = 1728 * w828684 s ^ 3
    rw [← h1, div_mul_cancel₀ _ h2]

section w686596

variable {n : ℕ}

def w180953 (ζ : ℕ → Fin n → w091487 → ℂ) (i : Fin n) : w211692.Z.v895175 v132643 :=
  ((fun m => toM (ζ m i) : ℕ → v132643) : w211692.Z.v895175 v132643)
def w674759 (ζ : ℕ → Fin n → w091487 → ℂ) (i : Fin n) : w211692.Z.v895175 v132643 :=
  ((fun m => toM (w001921 (ζ m i)) : ℕ → v132643) : w211692.Z.v895175 v132643)
def w974970 (ζ : ℕ → Fin n → w091487 → ℂ) (i : Fin n) : w211692.Z.v895175 v132643 :=
  ((fun m => toM (w772004 EisensteinSeries.E2 (ζ m i)) : ℕ → v132643) : w211692.Z.v895175 v132643)
def w045403 (ζ : ℕ → Fin n → w091487 → ℂ) (i : Fin n) : w211692.Z.v895175 v132643 :=
  ((fun m => toM (w772004 (⇑ModularForm.E₄) (ζ m i)) : ℕ → v132643) : w211692.Z.v895175 v132643)
def w011638 (ζ : ℕ → Fin n → w091487 → ℂ) (i : Fin n) : w211692.Z.v895175 v132643 :=
  ((fun m => toM (w772004 (⇑ModularForm.E₆) (ζ m i)) : ℕ → v132643) : w211692.Z.v895175 v132643)
def w188252 (ζ : ℕ → Fin n → w091487 → ℂ) (i : Fin n) : w211692.Z.v895175 v132643 :=
  ((fun m => toM (fun s => w211692.w478872 (ζ m i s)) : ℕ → v132643) : w211692.Z.v895175 v132643)

end w686596

theorem w606643 {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : w211692.v857391 C {u, v} ≤ 1) : ¬ AlgebraicIndependent C ![u, v] := by
  intro hind
  have huv : u ≠ v := by
    intro e
    have w254759 := hind.injective (show ![u, v] 0 = ![u, v] 1 by simp [e])
    exact absurd w254759 (by decide)
  have h1 : AlgebraicIndependent C (fun i : (Set.univ : Set (Fin 2)) => ![u, v] i) :=
    hind.comp (fun i : (Set.univ : Set (Fin 2)) => i.1) Subtype.val_injective
  have h2 := (w211692.S.w156001.w390394 (C := C) ![u, v] Set.univ).2 h1
  rw [Matroid.comap_indep_iff] at h2
  have e : ![u, v] '' Set.univ = {u, v} := by
    ext y
    simp [eq_comm]
    tauto
  rw [e] at h2
  have h3 := h2.1.eRk_eq_encard
  rw [Set.encard_pair huv] at h3
  unfold w211692.v857391 at h
  rw [h3] at h
  norm_num at h

theorem w652453 {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (h : AlgebraicIndependent C ![u, v]) :
    AlgebraicIndependent C ![algebraMap C F c * u, algebraMap C F c * v] := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have key : MvPolynomial.aeval ![u, v]
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) = 0 := by
    rw [MvPolynomial.aeval_bind₁]
    have e : (fun i => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X i)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      funext j
      fin_cases j <;> simp
    rw [e]
    exact hp
  have h0 := h _ key
  have e : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
    funext j
    rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
      ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
  have hp' : p = MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) := by
    rw [MvPolynomial.bind₁_bind₁, e, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [hp', h0, map_zero]

theorem v765308 (S : Finset (Fin 2 →₀ ℕ)) (c : (Fin 2 →₀ ℕ) → ℂ) (j : Fin 2) :
    (∑ s ∈ S, MvPolynomial.monomial s (c s)).degreeOf j ≤ S.sup (fun s => s j) := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro t ht
  have h1 := MvPolynomial.support_sum ht
  rw [Finset.mem_biUnion] at h1
  obtain ⟨s, hs, w082701⟩ := h1
  have h2 := MvPolynomial.support_monomial_subset w082701
  rw [Finset.mem_singleton] at h2
  subst h2
  exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s j) hs

theorem w830619 [IsDomain w964983] (w032940 : w143104) (w : ℕ → Fin 2 → v132643)
    (G : MvPolynomial (Fin 2) (w211692.Z.v895175 ℂ)) (hG : G ≠ 0)
    (h0 : MvPolynomial.eval₂ (w812202 (algebraMap ℂ v132643))
      (fun j => ((fun m => w m j : ℕ → v132643) : w211692.Z.v895175 v132643)) G = 0) :
    ∃ c : (Fin 2 →₀ ℕ) → ℕ → ℂ, ∀ᶠ m in hyp,
      (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) ≠ 0 ∧
      MvPolynomial.eval₂ (algebraMap ℂ v132643) (w m)
        (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) = 0 := by
  have hrep : ∀ g : w211692.Z.v895175 ℂ, ∃ f : ℕ → ℂ, ((f : ℕ → ℂ) : w211692.Z.v895175 ℂ) = g := fun g =>
    Filter.Germ.inductionOn g (fun f => ⟨f, rfl⟩)
  choose c hc using fun s => hrep (G.coeff s)
  have w391614 : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : w211692.Z.v895175 ℂ)) = G := by
    simp only [hc]
    exact (MvPolynomial.as_sum G).symm
  obtain ⟨e1, e2⟩ := w032940 ℂ v132643 (Fin 2) G.support c w
  have hG' : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : w211692.Z.v895175 ℂ)) ≠ 0 := by
    rw [w391614]; exact hG
  have w918091 : MvPolynomial.eval₂ (w812202 (algebraMap ℂ v132643))
      (fun j => ((fun m => w m j : ℕ → v132643) : w211692.Z.v895175 v132643))
      (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : w211692.Z.v895175 ℂ)) = 0 := by
    rw [w391614]; exact h0
  exact ⟨c, ((e1.1 hG').and (e2.1 w918091)).mono fun m hm => hm⟩

theorem w670289 {fa fb : w091487 → ℂ} (ha : fa ∈ w964983) (hb : fb ∈ w964983)
    (P : MvPolynomial (Fin 2) ℂ)
    (h : MvPolynomial.eval₂ (algebraMap ℂ v132643) ![toM fa, toM fb] P = 0) :
    ∀ s, MvPolynomial.eval ![fa s, fb s] P = 0 := by
  have hf : ∀ j, (![fa, fb] : Fin 2 → w091487 → ℂ) j ∈ w964983 := by
    intro j
    fin_cases j
    exacts [ha, hb]
  obtain ⟨hm, he⟩ := w057249 P ![fa, fb] hf
  have e1 : (fun j => toM ((![fa, fb] : Fin 2 → w091487 → ℂ) j)) = ![toM fa, toM fb] := by
    funext j
    fin_cases j <;> rfl
  rw [e1, h] at he
  have h0 := (w837363 hm).1 he.symm
  intro s
  have h2 : MvPolynomial.eval (fun j => (![fa, fb] : Fin 2 → w091487 → ℂ) j s) P = 0 := congrFun h0 s
  have e2 : (fun j => (![fa, fb] : Fin 2 → w091487 → ℂ) j s) = ![fa s, fb s] := by
    funext j
    fin_cases j <;> rfl
  rwa [e2] at h2

theorem w950220 [IsDomain w964983] (w686731 : w211692.w578116) (h2b : w602901) (w957186 : w250662) (w032940 : w143104)
    (h2f : w637994) (w300559 : w694838) (h4 : w886707) (w857782 : v999912) {n : ℕ} (U : Finset (Fin n)) (hU : U.Nonempty)
    (ζ : ℕ → Fin n → w091487 → ℂ)
    (hg : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ w964983 ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s') :
    letI : Algebra (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) := (w812202 (algebraMap ℂ v132643)).toAlgebra
    ((U.card : ℕ∞) + 1 ≤ w211692.v857391 (w211692.Z.v895175 ℂ) (w674759 ζ '' ↑U) + w211692.v857391 (w211692.Z.v895175 ℂ) (w188252 ζ '' ↑U)) ∨
      ∃ i ∈ U, ∃ k ∈ U, i ≠ k ∧ ∃ N : ℕ, ∀ᶠ m in hyp, ∀ s,
        w528275 N (w211692.w478872 (ζ m i s)) (w211692.w478872 (ζ m k s)) := by
  letI : Algebra (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) := (w812202 (algebraMap ℂ v132643)).toAlgebra
  have w940965 : ∃ D : Derivation ℂ v132643 v132643, (∀ f : w964983, ∃ g : w964983, (g : w091487 → ℂ) = v409239 f ∧
      D (algebraMap w964983 v132643 f) = algebraMap w964983 v132643 g) ∧
      ∀ u : v132643, D u = 0 → ∃ c : ℂ, algebraMap ℂ v132643 c = u := by
    unfold w694838 at w300559
    exact w300559
  obtain ⟨w109557, w838079, w732115⟩ := w940965
  have w441061 : ∀ f : w211692.Z.v895175 v132643, Filter.Germ.map w109557 f = 0 → ∃ c : w211692.Z.v895175 ℂ, algebraMap (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) c = f :=
    fun f hf => w957186 ℂ v132643 w109557 w732115 f hf
  haveI : IsAlgClosed (w211692.Z.v895175 ℂ) := h2b ℂ
  haveI : CharZero (w211692.Z.v895175 ℂ) := by
    letI : Algebra ℂ (w211692.Z.v895175 ℂ) := w260469.toAlgebra
    exact charZero_of_injective_algebraMap w260469.injective
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have w378312 : ∀ i : U, Filter.Germ.map w109557 (w674759 ζ i.1) ≠ 0 := by
    intro i h0
    rw [w674759, Filter.Germ.map_coe, w121173] at h0
    obtain ⟨m, hm0, w575453⟩ := (h0.and hg).exists
    obtain ⟨hmem, w588651, s, s', hss⟩ := w575453 i.1 i.2
    have ht := (w168867 h4 w109557 w838079 hmem w588651).1
    have w960645 : w109557 (toM (w001921 (ζ m i.1))) = 0 := hm0
    obtain ⟨c, hc⟩ := w732115 _ w960645
    rw [← w158356, w295518 (w509576 c) ht] at hc
    apply hss
    have e1 := congrFun hc s
    have e2 := congrFun hc s'
    simp only [w001921] at e1 e2
    have w694113 : 2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s / 12 =
        2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s' / 12 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at w694113
    exact mul_left_cancel₀ hκ w694113
  have hQR : ∀ i : U, w045403 ζ i.1 ^ 3 ≠ w011638 ζ i.1 ^ 2 := by
    intro i h0
    rw [w045403, w011638, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_pow, Filter.Germ.coe_eq] at h0
    obtain ⟨m, hm0, w575453⟩ := (h0.and hg).exists
    obtain ⟨hmem, w588651, -⟩ := w575453 i.1 i.2
    have h1 := (w168867 h4 w109557 w838079 hmem w588651).2.2.2.2.1
    exact h1 (sub_eq_zero.2 hm0)
  have w110434 : (4 : w211692.Z.v895175 v132643) = ((fun _ => (4 : v132643) : ℕ → v132643) : w211692.Z.v895175 v132643) := rfl
  have w458281 : (6 : w211692.Z.v895175 v132643) = ((fun _ => (6 : v132643) : ℕ → v132643) : w211692.Z.v895175 v132643) := rfl
  have h1728 : (1728 : w211692.Z.v895175 v132643) = ((fun _ => (1728 : v132643) : ℕ → v132643) : w211692.Z.v895175 v132643) := rfl
  have heqs : ∀ i : U, Filter.Germ.map w109557 (w974970 ζ i.1) =
        Filter.Germ.map w109557 (w674759 ζ i.1) * (w974970 ζ i.1 ^ 2 - w045403 ζ i.1) ∧
      Filter.Germ.map w109557 (w045403 ζ i.1) =
        Filter.Germ.map w109557 (w674759 ζ i.1) * (4 * (w974970 ζ i.1 * w045403 ζ i.1 - w011638 ζ i.1)) ∧
      Filter.Germ.map w109557 (w011638 ζ i.1) =
        Filter.Germ.map w109557 (w674759 ζ i.1) * (6 * (w974970 ζ i.1 * w011638 ζ i.1 - w045403 ζ i.1 ^ 2)) := by
    intro i
    simp only [w974970, w674759, w045403, w011638, Filter.Germ.map_coe, w110434, w458281, ← Filter.Germ.coe_pow,
      ← Filter.Germ.coe_sub, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    refine ⟨hg.mono fun m hm => ?_, hg.mono fun m hm => ?_, hg.mono fun m hm => ?_⟩
    · exact (w168867 h4 w109557 w838079 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.1
    · exact (w168867 h4 w109557 w838079 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.1
    · exact (w168867 h4 w109557 w838079 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.1
  have w364623 : ∀ i : U, w211692.w178212 (fun i : U => w045403 ζ i.1) (fun i : U => w011638 ζ i.1) i = w188252 ζ i.1 := by
    intro i
    simp only [w211692.w178212, w045403, w011638, w188252, h1728, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_div, Filter.Germ.coe_eq]
    exact hg.mono fun m hm =>
      ((w168867 h4 w109557 w838079 (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.2.2).symm
  haveI : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  letI : Module (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) := Algebra.toModule
  rcases w686731 (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643)
      { toFun := Filter.Germ.map w109557
        map_add' := fun x y => Filter.Germ.inductionOn₂ x y fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => w109557.map_add (f m) (g m))
        map_smul' := fun c x => Filter.Germ.inductionOn₂ c x fun c f =>
          congrArg Filter.Germ.ofFun (funext fun m => by
            show w109557 (algebraMap ℂ v132643 (c m) * f m) = algebraMap ℂ v132643 (c m) * w109557 (f m)
            rw [← Algebra.smul_def, w109557.map_smul, Algebra.smul_def])
        map_one_eq_zero' := congrArg Filter.Germ.ofFun (funext fun _ => w109557.map_one_eq_zero)
        leibniz' := fun a b => Filter.Germ.inductionOn₂ a b fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => w109557.leibniz (f m) (g m)) } w441061 U (fun i => w674759 ζ i.1) (fun i => w974970 ζ i.1)
      (fun i => w045403 ζ i.1) (fun i => w011638 ζ i.1) w378312 hQR heqs with h1 | ⟨i, k, hik, w287887, hrX⟩
  · left
    have e1 : Set.range (fun i : U => w674759 ζ i.1) = w674759 ζ '' ↑U := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    have e2 : Set.range (w211692.w178212 (fun i : U => w045403 ζ i.1) (fun i : U => w011638 ζ i.1)) =
        w188252 ζ '' ↑U := by
      rw [show w211692.w178212 (fun i : U => w045403 ζ i.1) (fun i : U => w011638 ζ i.1) =
        fun i : U => w188252 ζ i.1 from funext w364623]
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [e1, e2, Fintype.card_coe] at h1
    exact h1
  · right
    refine ⟨i.1, i.2, k.1, k.2, fun h => hik (Subtype.ext h), ?_⟩
    rw [w364623, w364623] at hrX
    have hY := w606643 _ _ hrX
    have w270907 := w606643 _ _ w287887
    have hκ' : (w260469 (2 * Real.pi * Complex.I / 12) : w211692.Z.v895175 ℂ) ≠ 0 := by
      rw [map_ne_zero]
      exact div_ne_zero hκ (by norm_num)
    have w658307 : ∀ j : Fin n, (∀ᶠ m in hyp, ζ m j ∈ w964983) →
        w674759 ζ j = algebraMap (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) (w260469 (2 * Real.pi * Complex.I / 12)) * w180953 ζ j := by
      intro j hj
      have e : algebraMap (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) (w260469 (2 * Real.pi * Complex.I / 12)) =
          ((fun _ => algebraMap ℂ v132643 (2 * Real.pi * Complex.I / 12) : ℕ → v132643) : w211692.Z.v895175 v132643) := rfl
      rw [e, w674759, w180953, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
      refine hj.mono fun m hm => ?_
      show toM (w001921 (ζ m j)) = algebraMap ℂ v132643 (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
      rw [← w158356, ← w173498 (w509576 _) hm]
      congr 1
      funext s
      simp only [w001921, Pi.mul_apply]
      ring
    have hi : ∀ᶠ m in hyp, ζ m i.1 ∈ w964983 := hg.mono fun m hm => (hm i.1 i.2).1
    have hk : ∀ᶠ m in hyp, ζ m k.1 ∈ w964983 := hg.mono fun m hm => (hm k.1 k.2).1
    have w512847 : ¬ AlgebraicIndependent (w211692.Z.v895175 ℂ) ![w180953 ζ i.1, w180953 ζ k.1] := by
      intro hind
      apply w270907
      have h5 := w652453 _ hκ' _ _ hind
      rwa [← w658307 i.1 hi, ← w658307 k.1 hk] at h5
    rw [algebraicIndependent_iff] at hY w512847
    push Not at hY w512847
    obtain ⟨G, w736210, w748697⟩ := hY
    obtain ⟨H, w152520, w613953⟩ := w512847
    rw [MvPolynomial.aeval_def] at w736210 w152520
    obtain ⟨cG, w344235⟩ := w830619 w032940 (fun m => ![toM (fun s => w211692.w478872 (ζ m i.1 s)),
      toM (fun s => w211692.w478872 (ζ m k.1 s))]) G w748697 (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (fun s => w211692.w478872 (ζ m i.1 s)),
            toM (fun s => w211692.w478872 (ζ m k.1 s))] : Fin 2 → v132643) j : ℕ → v132643) : w211692.Z.v895175 v132643)) =
            ![w188252 ζ i.1, w188252 ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact w736210)
    obtain ⟨cH, w702812⟩ := w830619 w032940 (fun m => ![toM (ζ m i.1), toM (ζ m k.1)]) H w613953 (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (ζ m i.1), toM (ζ m k.1)] : Fin 2 → v132643) j :
            ℕ → v132643) : w211692.Z.v895175 v132643)) = ![w180953 ζ i.1, w180953 ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact w152520)
    have hfin : ∀ᶠ m in hyp, ∃ N : Fin (G.support.sup (fun s => s 1) + 1),
        ∀ s, w528275 N.1 (w211692.w478872 (ζ m i.1 s)) (w211692.w478872 (ζ m k.1 s)) := by
      refine (w344235.and (w702812.and hg)).mono fun m hm => ?_
      obtain ⟨⟨w325300, w723505⟩, ⟨w106855, w403411⟩, hm⟩ := hm
      obtain ⟨hmi, w674599, w979934⟩ := hm i.1 i.2
      obtain ⟨w062960, w404650, w047586⟩ := hm k.1 k.2
      obtain ⟨N, w729679, hN⟩ := w857782 (ζ m i.1) (ζ m k.1) hmi w062960 w674599 w404650 w979934 w047586 _ _ w106855 w325300
        (w670289 hmi w062960 _ w403411)
        (w670289 (w421605 h4 hmi w674599) (w421605 h4 w062960 w404650) _ w723505)
      exact ⟨⟨N, Nat.lt_succ_of_le (w729679.trans (v765308 _ _ 1))⟩, hN⟩
    obtain ⟨N, hN⟩ := w060802 h2f hfin
    exact ⟨N.1, hN⟩

theorem w159714 {p q : ℤ} {z : ℂ} (hz : 0 < z.im) (h : p ≠ 0 ∨ q ≠ 0) : (p : ℂ) * z + q ≠ 0 := by
  intro h0
  have w588651 : (p : ℝ) * z.im = 0 := by
    have h1 := congrArg Complex.im h0
    simpa using h1
  have hp : p = 0 := by
    rcases mul_eq_zero.1 w588651 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  rcases h with h | h
  · exact h hp
  · subst hp
    simp at h0
    exact h h0

theorem w034814 {M : Matrix (Fin 2) (Fin 2) ℤ} (w557112 : 0 < M.det) : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  rw [Matrix.det_fin_two, h.1, h.2] at w557112
  simp at w557112

theorem w442997 {M : Matrix (Fin 2) (Fin 2) ℤ} (w557112 : 0 < M.det) : -(M 1 0) ≠ 0 ∨ M 0 0 ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : M 1 0 = 0 := neg_eq_zero.1 h.1
  rw [Matrix.det_fin_two, h1, h.2] at w557112
  simp at w557112

theorem w046342 {f g : w091487 → ℂ} (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (w557112 : 0 < M.det)
    (hrel : ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))) :
    (∀ s s', f s = f s') ↔ (∀ s s', g s = g s') := by
  have hg : ∀ s, g s = ((M 0 0 : ℂ) * f s + M 0 1) / ((M 1 0 : ℂ) * f s + M 1 1) := fun s =>
    (eq_div_iff (w159714 (hfi s) (w034814 w557112))).2 (hrel s).symm
  have hf : ∀ s, f s = ((M 1 1 : ℂ) * g s - M 0 1) / (((-(M 1 0) : ℤ) : ℂ) * g s + M 0 0) :=
    fun s => by
      rw [eq_div_iff (w159714 (hgi s) (w442997 w557112))]
      push_cast
      linear_combination hrel s
  constructor
  · intro h s s'
    rw [hg s, hg s', h s s']
  · intro h s s'
    rw [hf s, hf s', h s s']

theorem w399133 {n : ℕ} (ζ : ℕ → Fin n → w091487 → ℂ) (j : Fin n) (hj : ∀ᶠ m in hyp, ζ m j ∈ w964983) :
    w674759 ζ j = w812202 (algebraMap ℂ v132643) (w260469 (2 * Real.pi * Complex.I / 12)) * w180953 ζ j := by
  have e : w812202 (algebraMap ℂ v132643) (w260469 (2 * Real.pi * Complex.I / 12)) =
      ((fun _ => algebraMap ℂ v132643 (2 * Real.pi * Complex.I / 12) : ℕ → v132643) : w211692.Z.v895175 v132643) := rfl
  rw [e, w674759, w180953, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
  refine hj.mono fun m hm => ?_
  show toM (w001921 (ζ m j)) = algebraMap ℂ v132643 (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
  rw [← w158356, ← w173498 (w509576 _) hm]
  congr 1
  funext s
  simp only [w001921, Pi.mul_apply]
  ring

theorem w024640 [IsDomain w964983] {n : ℕ} (ζ : ℕ → Fin n → w091487 → ℂ) (i i0 : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ w964983 ∧ ζ m i0 ∈ w964983 ∧ ∃ c : ℂ, ∀ s, ζ m i s - ζ m i0 s = c) :
    letI : Algebra (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) := (w812202 (algebraMap ℂ v132643)).toAlgebra
    ∀ K : IntermediateField (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643), w180953 ζ i0 ∈ K → w180953 ζ i ∈ K := by
  letI : Algebra (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) := (w812202 (algebraMap ℂ v132643)).toAlgebra
  intro K h0
  obtain ⟨cm, w672386⟩ := w421511 (Q := fun m (c : ℂ) => ζ m i ∈ w964983 ∧ ζ m i0 ∈ w964983 ∧
    ∀ s, ζ m i s - ζ m i0 s = c) (h.mono fun m ⟨h1, h2, c, hc⟩ => ⟨c, h1, h2, hc⟩)
  have e : w180953 ζ i = w180953 ζ i0 + algebraMap (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) ((cm : ℕ → ℂ) : w211692.Z.v895175 ℂ) := by
    show _ = _ + ((fun m => algebraMap ℂ v132643 (cm m) : ℕ → v132643) : w211692.Z.v895175 v132643)
    rw [w180953, w180953, ← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    refine w672386.mono fun m ⟨h1, h2, hc⟩ => ?_
    show toM (ζ m i) = toM (ζ m i0) + algebraMap ℂ v132643 (cm m)
    rw [← w158356, ← w215032 h2 (w509576 _), w295518 h1 (w964983.add_mem h2 (w509576 _))]
    funext s
    simp only [Pi.add_apply]
    linear_combination hc s
  rw [e]
  exact K.add_mem h0 (K.algebraMap_mem _)

theorem w257045 [IsDomain w964983] {n : ℕ} (ζ : ℕ → Fin n → w091487 → ℂ) (i k : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ w964983 ∧ ζ m k ∈ w964983 ∧ (∀ s, 0 < (ζ m k s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧
        ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ))) :
    letI : Algebra (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) := (w812202 (algebraMap ℂ v132643)).toAlgebra
    ∀ K : IntermediateField (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643), w180953 ζ k ∈ K → w180953 ζ i ∈ K := by
  letI : Algebra (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) := (w812202 (algebraMap ℂ v132643)).toAlgebra
  intro K hk
  obtain ⟨w656176, hgm⟩ := w421511 (Q := fun m (g : Matrix (Fin 2) (Fin 2) ℤ) => ζ m i ∈ w964983 ∧
    ζ m k ∈ w964983 ∧ (∀ s, 0 < (ζ m k s).im) ∧ 0 < g.det ∧
      ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)))
    (h.mono fun m ⟨h1, h2, h3, g, h4, h5⟩ => ⟨g, h1, h2, h3, h4, h5⟩)
  have hcst : ∀ u : ℕ → ℂ, algebraMap (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) ((u : ℕ → ℂ) : w211692.Z.v895175 ℂ) =
      ((fun m => algebraMap ℂ v132643 (u m) : ℕ → v132643) : w211692.Z.v895175 v132643) := fun u => rfl
  have hden : algebraMap (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) ((fun m => (w656176 m 0 0 : ℂ) : ℕ → ℂ) : w211692.Z.v895175 ℂ) -
      algebraMap (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) ((fun m => (w656176 m 1 0 : ℂ) : ℕ → ℂ) : w211692.Z.v895175 ℂ) * w180953 ζ k ≠ 0 := by
    rw [hcst, hcst, w180953, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub]
    intro h0
    rw [w121173] at h0
    obtain ⟨m, hm0, hm⟩ := (h0.and hgm).exists
    obtain ⟨-, hk', w588651, w557112, -⟩ := hm
    have hw : algebraMap ℂ w964983 (w656176 m 0 0 : ℂ) - algebraMap ℂ w964983 (w656176 m 1 0 : ℂ) *
        (⟨ζ m k, hk'⟩ : w964983) ≠ 0 := by
      intro hw0
      have h1 := congrArg (fun w : w964983 => (w : w091487 → ℂ) ⟨1 / 2, by norm_num, by norm_num⟩) hw0
      have h2 : (w656176 m 0 0 : ℂ) - (w656176 m 1 0 : ℂ) * ζ m k ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := h1
      exact w159714 (w588651 _) (w442997 w557112) (by push_cast; linear_combination h2)
    apply hw
    apply IsFractionRing.injective w964983 v132643
    rw [map_zero, map_sub, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← w088684 hk']
    exact hm0
  have hnum : w180953 ζ i * (algebraMap (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) ((fun m => (w656176 m 0 0 : ℂ) : ℕ → ℂ) : w211692.Z.v895175 ℂ) -
      algebraMap (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) ((fun m => (w656176 m 1 0 : ℂ) : ℕ → ℂ) : w211692.Z.v895175 ℂ) * w180953 ζ k) =
      algebraMap (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) ((fun m => (w656176 m 1 1 : ℂ) : ℕ → ℂ) : w211692.Z.v895175 ℂ) * w180953 ζ k -
      algebraMap (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) ((fun m => (w656176 m 0 1 : ℂ) : ℕ → ℂ) : w211692.Z.v895175 ℂ) := by
    rw [hcst, hcst, hcst, hcst, w180953, w180953, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub, Filter.Germ.coe_eq]
    refine hgm.mono fun m hm => ?_
    obtain ⟨hi, hk', -, -, hrel⟩ := hm
    have hA : (⟨ζ m i, hi⟩ : w964983) * (algebraMap ℂ w964983 (w656176 m 0 0 : ℂ) -
        algebraMap ℂ w964983 (w656176 m 1 0 : ℂ) * (⟨ζ m k, hk'⟩ : w964983)) =
        algebraMap ℂ w964983 (w656176 m 1 1 : ℂ) * (⟨ζ m k, hk'⟩ : w964983) - algebraMap ℂ w964983 (w656176 m 0 1 : ℂ) := by
      apply Subtype.ext
      funext s
      show ζ m i s * ((w656176 m 0 0 : ℂ) - (w656176 m 1 0 : ℂ) * ζ m k s) =
        (w656176 m 1 1 : ℂ) * ζ m k s - (w656176 m 0 1 : ℂ)
      linear_combination hrel s
    have hB := congrArg (algebraMap w964983 v132643) hA
    simp only [map_mul, map_sub, ← IsScalarTower.algebraMap_apply] at hB
    show toM (ζ m i) * (algebraMap ℂ v132643 _ - algebraMap ℂ v132643 _ * toM (ζ m k)) =
      algebraMap ℂ v132643 _ * toM (ζ m k) - algebraMap ℂ v132643 _
    rw [w088684 hi, w088684 hk']
    exact hB
  rw [(eq_div_iff hden).2 hnum]
  exact K.div_mem (K.sub_mem (K.mul_mem (K.algebraMap_mem _) hk) (K.algebraMap_mem _))
    (K.sub_mem (K.algebraMap_mem _) (K.mul_mem (K.algebraMap_mem _) hk))

def w313887 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T w145145 : Finset (Fin n)) (a : Fin n → Fin n)
    (w413139 : Finset (MvPolynomial (Fin n) K0)) (w790841 : Fin n → ℂ)
    (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
    (ζ : Fin n → w091487 → ℂ) : Prop :=
  v088177 T w145145 a w790841 ∧
  Disjoint T1 J ∧ I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ w145145).image a).card ≤ I.card + T.card ∧
  (∀ i, i ∉ J → b i ∈ T1 ∧ ∃ N : ℕ, w528275 N (x0 i) (x0 (b i))) ∧
  (∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval x0 G = 0 → MvPolynomial.aeval w790841 G = 0) ∧
  x0 ∈ w211692.w122918 (w754429 w413139) ∧
  (∀ (N : ℕ) (i k : Fin n), w528275 N (x0 i) (x0 k) → w528275 N (w790841 i) (w790841 k)) ∧
  (∀ i, ζ i ∈ w964983) ∧ (∀ i s, 0 < (ζ i s).im) ∧
  (∀ G : MvPolynomial (Fin n) K0,
    (∀ s, MvPolynomial.aeval (fun i => w211692.w478872 (ζ i s)) G = 0) ↔ MvPolynomial.aeval x0 G = 0) ∧
  (∀ i ∈ I, ∃ s s' : w091487, ζ i s ≠ ζ i s') ∧
  (∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, ζ i s - ζ i' s = c) ∧
  (∀ (N : ℕ) (i k : Fin n), w528275 N (x0 i) (x0 k) →
    ∀ s, w528275 N (w211692.w478872 (ζ i s)) (w211692.w478872 (ζ k s))) ∧
  (∀ (N : ℕ) (i k : Fin n), (∀ s, w528275 N (w211692.w478872 (ζ i s)) (w211692.w478872 (ζ k s))) →
    w528275 N (x0 i) (x0 k)) ∧
  (∀ i ∈ J, ∀ s, w211692.w478872 (ζ i s) = w790841 i) ∧
  (∀ i, i ∈ J' ↔ i ∈ J ∨ ∀ s s' : w091487, ζ i s = ζ i s')


theorem w687282 (w944431 : w074002) {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T w145145 : Finset (Fin n))
    (a : Fin n → Fin n) (w413139 : Finset (MvPolynomial (Fin n) K0)) (w790841 : Fin n → ℂ)
    (z : ℝ → Fin n → ℂ) (hS : v088177 T w145145 a w790841) (h3 : w437549 K0 T w145145 a (w754429 w413139) z w790841) :
    ∃ (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
      (ζ : Fin n → w091487 → ℂ), w313887 K0 T w145145 a w413139 w790841 J T1 I b J' x0 ζ := by
  classical
  haveI : Nonempty w091487 := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨J, T1, I, x0, -, -, w271134, hrel, -, w153368, w214098, hcard, w417539, w843149, hind, halg, hF⟩ := h3
  have hsub : ∀ y, y ∈ ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ (K0 : Set ℂ) ∪
      w790841 '' (J : Set (Fin n)) → y ∈ w725293 K0 w790841 J :=
    fun y hy => IntermediateField.subset_adjoin ℚ _ hy
  have hQb : algebraicClosure ℚ ℂ ≤ w725293 K0 w790841 J := fun y hy => hsub y (Or.inl (Or.inl hy))
  have hK0 : K0 ≤ w725293 K0 w790841 J := fun y hy => hsub y (Or.inl (Or.inr hy))
  have hxJ : ∀ i ∈ J, w790841 i ∈ w725293 K0 w790841 J := fun i hi => hsub _ (Or.inr ⟨i, hi, rfl⟩)
  obtain ⟨ζ, w536121, w694545, w110550, w162433, w330938⟩ := w944431 (↥(w725293 K0 w790841 J)) n x0 I w214098 hind halg
  let w994948 : K0 →+* w725293 K0 w790841 J := (IntermediateField.inclusion hK0).toRingHom
  have w428092 : ∀ (v : Fin n → ℂ) (G : MvPolynomial (Fin n) K0),
      MvPolynomial.aeval v (MvPolynomial.map w994948 G) = MvPolynomial.aeval v G := by
    intro v G
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  choose b hb using hrel
  let b' : Fin n → Fin n := fun i => if h : i ∉ J then b i h else i
  refine ⟨J, T1, I, b', J ∪ Finset.univ.filter (fun i => ∀ s s' : w091487, ζ i s = ζ i s'), x0, ζ,
    hS, w271134, w153368, w214098, hcard, ?_, ?_, w417539, ?_, w536121, w694545, ?_, w162433, w330938, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨w521748, N, -, hN⟩ := hb i hi
    have e : b' i = b i hi := dif_pos hi
    rw [e]
    exact ⟨w521748, N, hN⟩
  · intro G hG
    rw [← w428092 w790841 G]
    exact hF _ (by rw [w428092]; exact hG)
  · intro N i k hN
    exact w682391 w099071.C.w345289 hQb (ι := Unit) (fun _ => x0) w790841
      (fun F hF0 => hF F (hF0 ())) N i k (fun _ => hN)
  · intro G
    rw [← w428092 x0 G]
    simp only [← w428092 _ G]
    exact w110550 _
  · intro N i k hN s
    exact w682391 w099071.C.w345289 hQb (ι := Unit) (fun _ => x0)
      (fun i => w211692.w478872 (ζ i s)) (fun F hF0 => (w110550 F).2 (hF0 ()) s) N i k (fun _ => hN)
  · intro N i k hN
    exact w682391 w099071.C.w345289 hQb (ι := w091487) (fun s i => w211692.w478872 (ζ i s)) x0
      (fun F hF0 => (w110550 F).1 hF0) N i k hN
  · intro i hi s
    let F : MvPolynomial (Fin n) (w725293 K0 w790841 J) :=
      MvPolynomial.X i - MvPolynomial.C (⟨w790841 i, hxJ i hi⟩ : w725293 K0 w790841 J)
    have hc : algebraMap (w725293 K0 w790841 J) ℂ ⟨w790841 i, hxJ i hi⟩ = w790841 i := rfl
    have h0 : MvPolynomial.aeval x0 F = 0 := by
      simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc, w843149 i hi, sub_self]
    have h1 := (w110550 F).2 h0 s
    simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc] at h1
    exact sub_eq_zero.1 h1
  · intro i
    simp

theorem w710343 {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (w413139 : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ) (hy : y ∈ w211692.w122918 (w754429 w413139))
    (G : MvPolynomial (Fin n) K0) (hG : G ∈ Ideal.span (w413139 : Set (MvPolynomial (Fin n) K0))) :
    MvPolynomial.aeval y G = 0 := by
  have hle : Ideal.span (w413139 : Set (MvPolynomial (Fin n) K0)) ≤
      RingHom.ker (MvPolynomial.aeval y).toRingHom := by
    rw [Ideal.span_le]
    intro G' hG'
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hmem : MvPolynomial.map (algebraMap K0 ℂ) G' ∈ w754429 w413139 := by
      unfold w754429
      convert Finset.mem_image_of_mem (MvPolynomial.map (algebraMap K0 ℂ)) hG'
    have h1 := hy _ hmem
    rw [MvPolynomial.eval_map] at h1
    exact h1
  exact hle hG

theorem w074409 {K C F : Type} [Field K] [Field C] [Field F] [Algebra K C] [Algebra C F]
    [Algebra K F] [IsScalarTower K C F] (A B : Set F) (hB : B ⊆ Set.range (algebraMap C F)) :
    w211692.v857391 C A + w211692.v857391 K B ≤ w211692.v857391 K (A ∪ B) := by
  rw [w211692.S.w156001.w936375 K F A B, add_comm]
  gcongr
  let f : C →+* F := algebraMap C F
  let S : IntermediateField K F :=
    { f.fieldRange with
      algebraMap_mem' := fun k => (RingHom.mem_fieldRange).2
        ⟨algebraMap K C k, (IsScalarTower.algebraMap_apply K C F k).symm⟩ }
  have hle : IntermediateField.adjoin K B ≤ S := IntermediateField.adjoin_le_iff.2 (fun y hy => by
    obtain ⟨c, rfl⟩ := hB hy
    exact (RingHom.mem_fieldRange).2 ⟨c, rfl⟩)
  let e : C ≃+* f.fieldRange := f.rangeRestrictFieldEquiv
  let w155750 : IntermediateField.adjoin K B →+* f.fieldRange :=
    { toFun := fun l => ⟨(l : F), hle l.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin K B) C := (e.symm.toRingHom.comp w155750).toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin K B) C F :=
    IsScalarTower.of_algebraMap_eq (fun l => by
      show (l : F) = f (e.symm ⟨(l : F), hle l.2⟩)
      have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨(l : F), hle l.2⟩)
      exact h1.symm)
  exact w211692.S.w156001.w588264 (IntermediateField.adjoin K B) C F A

theorem w889289 (h4 : w886707) {n : ℕ} {K0 : IntermediateField ℚ ℂ} (ζ : Fin n → w091487 → ℂ)
    (hA : ∀ i, ζ i ∈ w964983) (hIm : ∀ i s, 0 < (ζ i s).im) (G : MvPolynomial (Fin n) K0) :
    MvPolynomial.eval₂ (algebraMap ℂ v132643) (fun i => toM (fun s => w211692.w478872 (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) = 0 ↔
      ∀ s, MvPolynomial.aeval (fun i => w211692.w478872 (ζ i s)) G = 0 := by
  obtain ⟨hmem, heq⟩ : (fun s => MvPolynomial.eval (fun j => w211692.w478872 (ζ j s))
      (MvPolynomial.map (algebraMap K0 ℂ) G)) ∈ w964983 ∧
      MvPolynomial.eval₂ (algebraMap ℂ v132643) (fun i => toM (fun s => w211692.w478872 (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) =
        toM (fun s => MvPolynomial.eval (fun j => w211692.w478872 (ζ j s))
          (MvPolynomial.map (algebraMap K0 ℂ) G)) :=
    w057249 _ (fun i s => w211692.w478872 (ζ i s)) (fun i => w421605 h4 (hA i) (hIm i))
  rw [heq, w837363 hmem]
  constructor
  · intro h s
    have h1 := congrFun h s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h1
  · intro h
    funext s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h s

theorem w997996 {C F : Type} [Field C] [Field F] [Algebra C F] {n : ℕ} (f : Fin n → F)
    (S : Finset (Fin n)) : w211692.v857391 C (f '' ↑S) ≤ S.card :=
  (w476043 _).trans ((Set.encard_image_le _ _).trans (Set.encard_coe_eq_coe_finsetCard S).le)

theorem w593875 (h2b : w602901) (w957186 : w250662) (w032940 : w143104) (h2f : w637994) (h3a : w576074) (w233372 : w835537)
    (w300559 : w694838) (h4 : w886707) (w857782 : v999912) (w944431 : w074002) : w961996 := by
  classical
  intro w686731 n w359813 K0 hK0 x r hx T w145145 a w413139 w351038 w391614 w270241
  haveI : IsDomain w964983 := h3a
  letI iC : Algebra (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) := (w812202 (algebraMap ℂ v132643)).toAlgebra
  letI iK : Algebra K0 (w211692.Z.v895175 ℂ) := (w260469.comp (algebraMap K0 ℂ)).toAlgebra
  letI w624793 : Algebra K0 (w211692.Z.v895175 v132643) :=
    ((w812202 (algebraMap ℂ v132643)).comp (w260469.comp (algebraMap K0 ℂ))).toAlgebra
  haveI w769206 : @IsScalarTower K0 (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have w000881 : ∀ᶠ m in hyp, ∃ d : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) ×
      (Fin n → Fin n) × Finset (Fin n), ∃ (x0 : Fin n → ℂ) (ζ : Fin n → w091487 → ℂ),
        w313887 K0 T w145145 a w413139 (x m) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 x0 ζ := by
    refine w270241.mono fun m hm => ?_
    obtain ⟨hS, g, z, -, -, h3⟩ := hm
    obtain ⟨J, T1, I, b, J', x0, ζ, h⟩ := w687282 w944431 K0 T w145145 a w413139 (x m) z hS h3
    exact ⟨(J, T1, I, b, J'), x0, ζ, h⟩
  haveI : Nonempty (Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n) ×
      Finset (Fin n)) := ⟨(∅, ∅, ∅, id, ∅)⟩
  obtain ⟨⟨J, T1, I, b, J'⟩, w699822⟩ := w060802 h2f w000881
  obtain ⟨xz, hxz⟩ := w421511 (β := (Fin n → ℂ) × (Fin n → w091487 → ℂ))
    (Q := fun m p => w313887 K0 T w145145 a w413139 (x m) J T1 I b J' p.1 p.2)
    (w699822.mono fun m ⟨x0, ζ, h⟩ => ⟨(x0, ζ), h⟩)
  let x0 : ℕ → Fin n → ℂ := fun m => (xz m).1
  let ζ : ℕ → Fin n → w091487 → ℂ := fun m => (xz m).2
  have hP : ∀ᶠ m in hyp, w313887 K0 T w145145 a w413139 (x m) J T1 I b J' (x0 m) (ζ m) := hxz
  obtain ⟨m0, hm0⟩ := hP.exists
  obtain ⟨-, w271134, w153368, w214098, hcard, w367314, -, -, -, -, -, -, w641499, -, -, -, -, w972371⟩ := hm0
  have w313343 : ∀ i, i ∉ J → b i ∈ T1 := fun i hi => (w367314 i hi).1
  have w989827 : ∀ i ∈ J, i ∈ J' := fun i hi => (w972371 i).2 (Or.inl hi)
  have hIJ' : ∀ i ∈ I, i ∉ J' := by
    intro i hi w513829
    rcases (w972371 i).1 w513829 with h | h
    · exact Finset.disjoint_left.1 w271134 (w153368 hi) h
    · obtain ⟨s, s', hss⟩ := w641499 i hi
      exact hss (h s s')
  have w114136 : ∀ i, i ∉ J → ∀ᶠ m in hyp, ζ m i ∈ w964983 ∧ ζ m (b i) ∈ w964983 ∧
      (∀ s, 0 < (ζ m i s).im) ∧ (∀ s, 0 < (ζ m (b i) s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧ ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) =
        ζ m (b i) s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)) := by
    intro i hi
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, w535042, -, -, -, hA, hIm, -, -, -, w319936, -, -, -⟩ := hm
    obtain ⟨-, N, hN⟩ := w535042 i hi
    exact ⟨hA i, hA (b i), hIm i, hIm (b i), w359102 w233372 w099071.J.w306484 (hA i) (hA (b i))
      (hIm i) (hIm (b i)) N (w319936 N i (b i) hN)⟩
  have w460678 : ∀ i, i ∉ J → (i ∈ J' ↔ b i ∈ J') := by
    intro i hi
    obtain ⟨m, hm, hmb⟩ := (hP.and (w114136 i hi)).exists
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJ'⟩ := hm
    obtain ⟨-, -, w383896, w379928, g, w557112, hrel⟩ := hmb
    have w521748 : b i ∉ J := Finset.disjoint_left.1 w271134 (w313343 i hi)
    rw [hJ', hJ']
    simp only [hi, w521748, false_or]
    exact w046342 w383896 w379928 g w557112 hrel
  obtain ⟨i0, w802658⟩ := w214098
  let U : Finset (Fin n) := J'ᶜ
  have hU : ∀ i, i ∈ U ↔ i ∉ J' := fun i => Finset.mem_compl
  have hUne : U.Nonempty := ⟨i0, (hU i0).2 (hIJ' i0 w802658)⟩
  have hgU : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ w964983 ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s' := by
    refine hP.mono fun m hm i hi => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, -, -, -, -, -, -, hJ'⟩ := hm
    refine ⟨hA i, hIm i, ?_⟩
    by_contra hc
    push Not at hc
    exact (hU i).1 hi ((hJ' i).2 (Or.inr hc))
  rcases w950220 w686731 h2b w957186 w032940 h2f w300559 h4 w857782 U hUne ζ hgU with h1 | ⟨i, -, k, -, hik, N, hN⟩
  swap
  · exfalso
    obtain ⟨m, ⟨hm, w194011⟩, hnot⟩ := ((hP.and hN).and (hx.2 N i k (Or.inl hik))).exists
    obtain ⟨-, -, -, -, -, -, -, -, h5, -, -, -, -, -, -, w266882, -, -⟩ := hm
    exact hnot (h5 N i k (w266882 N i k w194011))

  let B : Finset (Fin n) := insert i0 (T1 \ (J' ∪ I))
  have w536283 : ∀ i ∈ T1, i ∉ J' →
      w180953 ζ i ∈ IntermediateField.adjoin (w211692.Z.v895175 ℂ) (w180953 ζ '' ↑B) := by
    intro i hi w496737
    by_cases w894497 : i ∈ I
    · refine w024640 ζ i i0 (hP.mono fun m hm => ?_) _
        (IntermediateField.subset_adjoin _ _ ⟨i0, Finset.mem_insert_self _ _, rfl⟩)
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, -, -, -, hdiff, -, -, -, -⟩ := hm
      exact ⟨hA i, hA i0, hdiff i w894497 i0 w802658⟩
    · exact IntermediateField.subset_adjoin _ _
        ⟨i, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hi, by simp [w496737, w894497]⟩), rfl⟩
  have w230561 : ∀ i ∈ U, w180953 ζ i ∈ IntermediateField.adjoin (w211692.Z.v895175 ℂ) (w180953 ζ '' ↑B) := by
    intro i hiU
    have w496737 := (hU i).1 hiU
    by_cases w941877 : i ∈ T1
    · exact w536283 i w941877 w496737
    · have w028466 : i ∉ J := fun h => w496737 (w989827 i h)
      have hk := w536283 (b i) (w313343 i w028466) (fun h => w496737 ((w460678 i w028466).2 h))
      exact w257045 ζ i (b i) ((w114136 i w028466).mono fun m hm =>
        ⟨hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2⟩) _ hk
  have w144290 : w211692.v857391 (w211692.Z.v895175 ℂ) (w674759 ζ '' ↑U) ≤ B.card := by
    refine (w373247 (w674759 ζ '' ↑U) (w180953 ζ '' ↑B) ?_).trans
      ((Set.encard_image_le (w180953 ζ) (↑B : Set (Fin n))).trans
        (Set.encard_coe_eq_coe_finsetCard B).le)
    rintro y ⟨i, hi, rfl⟩
    rw [w399133 ζ i (hP.mono fun m hm => hm.2.2.2.2.2.2.2.2.2.1 i)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (w230561 i hi)
  have w966046 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (w141639 x) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (w211692.Z.v895175 ℂ) = w260469.comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show w141639 x = fun j => ((fun m => x m j : ℕ → ℂ) : w211692.Z.v895175 ℂ) from rfl,
      w480082 _ (RingHom.id ℂ) w260469 (fun _ => rfl) x, w121173]
    simp only [MvPolynomial.eval₂_map, RingHom.id_comp, MvPolynomial.aeval_def]
  have w597482 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (w188252 ζ) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x0 m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (w211692.Z.v895175 v132643) =
        ((w812202 (algebraMap ℂ v132643)).comp w260469).comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show w188252 ζ = fun i =>
        ((fun m => toM (fun s => w211692.w478872 (ζ m i s)) : ℕ → v132643) : w211692.Z.v895175 v132643) from rfl,
      w480082 _ (algebraMap ℂ v132643) ((w812202 (algebraMap ℂ v132643)).comp w260469) (fun _ => rfl),
      w121173]
    constructor
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, w022361⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, w894355, -, -, -, -, -, -⟩ := w022361
      exact (w894355 G).1 ((w889289 h4 (ζ m) hA hIm G).1 hm)
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, w022361⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, w894355, -, -, -, -, -, -⟩ := w022361
      exact (w889289 h4 (ζ m) hA hIm G).2 ((w894355 G).2 hm)
  have w759487 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (w188252 ζ) G = 0 ↔
      MvPolynomial.aeval (w141639 x) G = 0 := by
    intro G
    rw [w597482, w966046]
    constructor
    · intro h
      exact (h.and hP).mono fun m hm => hm.2.2.2.2.2.2.2.1 G hm.1
    · intro h
      have hG : G ∈ Ideal.span (w413139 : Set (MvPolynomial (Fin n) K0)) := (w391614 G).1 h
      exact hP.mono fun m hm => w710343 w413139 (x0 m) hm.2.2.2.2.2.2.2.1 G hG
  have w590216 := w211692.S.w156001.w793569 K0 (w211692.Z.v895175 v132643) (w211692.Z.v895175 ℂ) (Fin n) (w188252 ζ) (w141639 x) w759487
  have hB : w188252 ζ '' ↑J' ⊆ Set.range (algebraMap (w211692.Z.v895175 ℂ) (w211692.Z.v895175 v132643)) := by
    rintro y ⟨i, hi, rfl⟩
    refine ⟨((fun m => w211692.w478872 (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) : ℕ → ℂ) : w211692.Z.v895175 ℂ), ?_⟩
    show ((fun m => algebraMap ℂ v132643 (w211692.w478872 (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩)) :
      ℕ → v132643) : w211692.Z.v895175 v132643) = w188252 ζ i
    rw [w188252, Filter.Germ.coe_eq]
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJx, hJ'⟩ := hm
    have hconst : (fun s => w211692.w478872 (ζ m i s)) =
        fun _ => w211692.w478872 (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) := by
      funext s
      rcases (hJ' i).1 hi with w513829 | hc
      · rw [hJx i w513829 s, hJx i w513829]
      · rw [hc s]
    show algebraMap ℂ v132643 _ = toM _
    rw [hconst, w158356]
  have hunion : w188252 ζ '' ↑U ∪ w188252 ζ '' ↑J' = w188252 ζ '' Set.univ := by
    rw [← Set.image_union]
    congr 1
    ext i
    by_cases h : i ∈ J' <;> simp [U]
  have w167791 := w074409 (K := K0) (C := w211692.Z.v895175 ℂ) (F := w211692.Z.v895175 v132643) (w188252 ζ '' ↑U) (w188252 ζ '' ↑J') hB
  rw [hunion] at w167791

  let e := J'.orderEmbOfFin rfl
  let x' : ℕ → Fin J'.card → ℂ := fun m i => x m (e i)
  have hlt : J'.card < n := by
    have h1 : J' ≠ Finset.univ := fun h => hIJ' i0 w802658 (h ▸ Finset.mem_univ i0)
    simpa using (Finset.card_lt_iff_ne_univ J').2 h1
  have hpre : ∀ j ∈ J', ∃ j' : Fin J'.card, e j' = j := fun j hj => by
    have h1 : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hj
    exact h1
  have w618489 : w981562 K0 x' (((J \ w145145).image a).card + (T1 ∩ J').card) 0 := by
    unfold w981562
    refine ⟨hP.mono fun m hm => ⟨?_, by simp⟩, fun N i' k' h => hx.2 N (e i') (e k') ?_⟩
    · obtain ⟨hS, -, -, -, -, w535042, -, -, h5, -, -, -, -, -, -, -, -, -⟩ := hm
      let w292459 : Finset (Fin n) := ((J \ w145145).image a).image
        (fun k => if h : ∃ i ∈ J \ w145145, a i = k then h.choose else k) ∪ (T1 ∩ J')
      show ∃ T'' : Finset (Fin J'.card), T''.card ≤ _ ∧ ∀ i, _
      refine ⟨Finset.univ.filter (fun i' => e i' ∈ w292459), ?_, fun i' => ?_⟩
      · calc (Finset.univ.filter (fun i' => e i' ∈ w292459)).card ≤ w292459.card :=
              Finset.card_le_card_of_injOn e (by intro i' hi'; exact (Finset.mem_filter.1 hi').2)
                e.injective.injOn
          _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
      · have w496737 : e i' ∈ J' := Finset.orderEmbOfFin_mem J' rfl i'
        by_cases w028466 : e i' ∈ J
        · by_cases w203848 : e i' ∈ w145145
          · left
            exact ⟨x m (e i'), (hS.1 (e i')).1 w203848, fun y hy => by
              rw [Set.mem_singleton_iff] at hy
              subst hy
              rfl⟩
          · right
            have hex : ∃ i ∈ J \ w145145, a i = a (e i') := ⟨e i', Finset.mem_sdiff.2 ⟨w028466, w203848⟩, rfl⟩
            obtain ⟨hc1, w009678⟩ := hex.choose_spec
            obtain ⟨j'', w112884⟩ := hpre _ (w989827 _ (Finset.mem_sdiff.1 hc1).1)
            refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [w112884]
              apply Finset.mem_union_left
              rw [Finset.mem_image]
              exact ⟨a (e i'), Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨w028466, w203848⟩), dif_pos hex⟩
            · obtain ⟨-, -, w966260, hN1⟩ := hS.2.2.2 (e i') w203848
              obtain ⟨-, -, N2, hN2⟩ := hS.2.2.2 _ (Finset.mem_sdiff.1 hc1).2
              rw [w009678] at hN2
              obtain ⟨K, hK⟩ := w099071.J.w491538 N2 w966260 _ _ _ (w099071.J.w744148 _ _ _ hN2) hN1
              refine ⟨K, fun y hy => ?_⟩
              rw [Set.mem_singleton_iff] at hy
              subst hy
              show w528275 K (x m (e j'')) (x m (e i'))
              rw [w112884]
              exact hK
        · right
          have w521748 := (w460678 (e i') w028466).1 w496737
          obtain ⟨j'', w112884⟩ := hpre _ w521748
          refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [w112884]
            exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨w313343 _ w028466, w521748⟩)
          · obtain ⟨-, N, hN⟩ := w535042 (e i') w028466
            refine ⟨N, fun y hy => ?_⟩
            rw [Set.mem_singleton_iff] at hy
            subst hy
            show w528275 N (x m (e j'')) (x m (e i'))
            rw [w112884]
            exact w099071.J.w744148 _ _ _ (h5 N _ _ hN)
    · rcases h with h | h
      · exact Or.inl (e.injective.ne h)
      · exact Or.inr h
  have w950615 := w359813 J'.card hlt K0 hK0 x' _ 0 w618489
  have hrange : Set.range (w141639 x') = w141639 x '' ↑J' := by
    rw [show w141639 x' = w141639 x ∘ e from rfl, Set.range_comp, Finset.range_orderEmbOfFin]
  have hv' : w981450 K0 (Set.range (w141639 x')) = w211692.v857391 K0 (w188252 ζ '' ↑J') := by
    rw [hrange, w590216]
    rfl
  have w573381 : w981450 K0 (Set.range (w141639 x)) = w211692.v857391 K0 (w188252 ζ '' Set.univ) := by
    rw [← Set.image_univ, w590216]
    rfl
  rw [w573381]
  rw [hv'] at w950615
  have w722820 : w211692.v857391 (w211692.Z.v895175 ℂ) (w188252 ζ '' ↑U) ≤ U.card := w997996 _ _
  have w594193 : w211692.v857391 K0 (w188252 ζ '' ↑J') ≤ J'.card := w997996 _ _
  have w625366 : w211692.v857391 K0 (w188252 ζ '' Set.univ) ≤ n := by
    rw [← Finset.coe_univ]
    exact (w997996 _ _).trans (by simp)
  have hUc : U.card = n - J'.card := by simp [U, Finset.card_compl]
  have w815212 : J'.card ≤ n := by simpa using Finset.card_le_univ J'
  have hBc : B.card ≤ (T1 \ (J' ∪ I)).card + 1 := Finset.card_insert_le _ _
  have hsplit : (T1 \ (J' ∪ I)).card + (T1 ∩ (J' ∪ I)).card = T1.card :=
    Finset.card_sdiff_add_card_inter _ _
  have hdisj : Disjoint (T1 ∩ J') I :=
    Finset.disjoint_left.2 (fun i hi w894497 => hIJ' i w894497 (Finset.mem_inter.1 hi).2)
  have hsub : (T1 ∩ J') ∪ I ⊆ T1 ∩ (J' ∪ I) := by
    intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h).1,
        Finset.mem_union_left _ (Finset.mem_inter.1 h).2⟩
    · exact Finset.mem_inter.2 ⟨w153368 h, Finset.mem_union_right _ h⟩
  have w743886 : (T1 ∩ J').card + I.card ≤ (T1 ∩ (J' ∪ I)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  generalize w211692.v857391 (w211692.Z.v895175 ℂ) (w674759 ζ '' ↑U) = w678029 at h1 w144290
  generalize w211692.v857391 (w211692.Z.v895175 ℂ) (w188252 ζ '' ↑U) = yR at h1 w167791 w722820
  generalize w211692.v857391 K0 (w188252 ζ '' ↑J') = w115180 at w167791 w950615 w594193
  generalize w211692.v857391 K0 (w188252 ζ '' Set.univ) = w909415 at w167791 w625366 ⊢
  lift w678029 to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) w144290
  lift yR to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) w722820
  lift w115180 to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) w594193
  lift w909415 to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) w625366
  norm_cast at h1 w144290 w167791 w950615 ⊢
  omega

end

end w211692.Z.w298237
