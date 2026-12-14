module
public import P.M77685
public import P.M14359

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w904143
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

theorem w646785 {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (f : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) :
    w775528.hom φ hφ (w775528.gen Λ f 𝔟 h) = w775528.gen Λ f (𝔟.hom φ) ((𝔟.w970104 φ hφ).2.1.2 h) :=
  w775528.ext fun _ => (𝔟.w884748 φ hφ _).symm

section w756787
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem w156875 (f : ℕ) : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.v485831 f (γ • s) = γ' • Λ.v485831 f s := by
  refine ⟨Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ, fun s => ?_⟩
  have e := OnePoint.map_smul ((Λ.φ.symm : K →+* K) ^ f) γ s
  simp only [RingHom.coe_pow, RingEquiv.coe_toRingHom] at e
  exact e

theorem w259909 {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.v485831 f (γ • s) = γ' • Λ.v485831 f s) (𝔟 : w657597 M)
    (h : 𝔟.w015542) : w775528.w091073 γ (w775528.gen Λ f 𝔟 h) = w775528.gen Λ f (𝔟.w091073 γ') ((𝔟.w015572 γ').2.1.2 h) := by
  refine w775528.ext fun t => ?_
  show 𝔟.v892529 (v749107 (Λ.v485831 f (γ • t))) = (𝔟.w091073 γ').v892529 (v749107 (Λ.v485831 f t))
  obtain ⟨a, ha, e⟩ := w199244 γ' (Λ.v485831 f t)
  rw [hγ, w657597.w154097, e, w657597.w407761 _ _ ha]
end w756787

omit [Infinite K] in
theorem w306083 (i : ℕ) : Λ.q ^ i ≠ 0 := pow_ne_zero i Λ.q_pos.ne'

namespace w746866
variable {j : ℕ} {s : OnePoint K} {c c' : v174840 M} {F F' : w775528 Λ M →o M.Sub Unit} (hF : w746866 j s c F)
include hF

theorem w990904 (x : w775528 Λ M) : w560912.w911999 c.z c.z' (F x) := by
  refine c.w224517.w426676.2.2.2.2 (show F x ∈ w919496.v510590 _ from fun ε hε => ?_)
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, hy⟩ := w181668 j x ε hε
  refine ⟨_, ?_, (hF.w836243 _ _).trans_lt hy⟩
  have hk := w657597.w112733 (g := w004295 (Λ.v485831 (j + i) s)) (w783438 _) 𝔟 (c.smul (Λ.q ^ i))
  rw [w972463, w221066] at hk
  unfold w560912.w911999 at hk
  rw [w659468, w659468, ← mul_add] at hk
  show w560912.w911999 c.z c.z' (F (w775528.gen Λ (j + i) 𝔟 h))
  rw [hF.gen]
  exact (mul_eq_zero.1 hk).resolve_left (by exact_mod_cast w306083 i)

theorem v665726 (hz : c.z = 0) (x : w775528 Λ M) : F x = x.1 s :=
  w432722 j F.monotone (fun _ _ h => h s) hF.val (fun y => w775528.w415611 s y) (fun i 𝔟 h => by
    rw [hF.gen]
    show 𝔟.w467236 (w004295 (Λ.v485831 (j + i) s)) (c.smul (Λ.q ^ i)) = 𝔟.v892529 (v749107 (Λ.v485831 (j + i) s))
    rw [w657597.w829192 (w783438 _) _ _ (by rw [w972463, hz, w903466.v171606])]
    rcases w585828 (Λ.v485831 (j + i) s) with e | e
    · rw [e]
    · rw [e, ← neg_one_smul K (v749107 _), w657597.w407761 _ _ (neg_ne_zero.2 one_ne_zero)]) x

theorem v639272 : w746866 (j + 1) s (c.smul Λ.q) F where
  val := hF.val
  gen i 𝔟 h := by
    rw [show j + 1 + i = j + (i + 1) by omega, hF.gen (i + 1)]
    exact (w306609 𝔟 (by rw [w782484, pow_succ]) (by rw [w214673, pow_succ])).symm

theorem congr (m : ℤ) (hz : c'.z = c.z.v933416 m) (hz' : c'.z' = c.z'.v933416 (-m)) : w746866 j s c' F where
  val := hF.val
  gen i 𝔟 h := by
    rw [hF.gen]
    refine (w657597.w535311 (g := w004295 (Λ.v485831 (j + i) s)) (w783438 _) 𝔟 (c.smul (Λ.q ^ i)) (w783438 _)
      (a := 1) (one_smul K _).symm (c'.smul (Λ.q ^ i)) ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
    · rw [w972463, w972463, hz, w009024 (w306083 i)]; congr 1; push_cast; ring
    · rw [w221066, w221066, hz', w009024 (w306083 i)]; congr 1; push_cast; ring

theorem v633342 (hF' : w746866 j s c F') (x : w775528 Λ M) : F x = F' x :=
  w432722 j F.monotone F'.monotone hF.val hF'.val (fun i 𝔟 h => by rw [hF.gen, hF'.gen]) x

theorem w091073 [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : w746866 j t c F') (e : s = γ • t) (x : w775528 Λ M) :
    F' (w775528.w091073 γ x) = F x := by
  refine w432722 j (F'.monotone.comp (w775528.w091073 γ).monotone) F.monotone
    (fun y => (hF'.val _).trans (w775528.w353860 γ y)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := w156875 (Λ := Λ) γ (j + i)
  simp only [Function.comp_apply]
  rw [w259909 γ hγ 𝔟 h, hF'.gen, hF.gen, e]
  unfold w210189
  rw [hγ, w624657]

theorem hom {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) {d : v174840 N} {G : w775528 Λ N →o N.Sub Unit}
    (hG : w746866 j s d G) (hz : d.z = w322504.w842033 φ hφ c.z) (hz' : d.z' = w322504.w842033 φ hφ c.z') (x : w775528 Λ M) :
    G (w775528.hom φ hφ x) = φ.app Unit (F x) := by
  refine w432722 j (G.monotone.comp (w775528.hom φ hφ).monotone) ((OrderHomClass.mono (φ.app Unit)).comp F.monotone)
    (fun y => (hG.val _).trans (w775528.w806261 φ hφ y)) (fun y => (hφ (F y)).trans (hF.val y)) (fun i 𝔟 h => ?_) x
  simp only [Function.comp_apply]
  rw [w646785 φ hφ, hG.gen, hF.gen]
  exact w657597.w443395 (w783438 _) 𝔟 _ φ hφ _ (by rw [w972463, w972463, hz, w322504.w919229])
    (by rw [w221066, w221066, hz', w322504.w919229])

theorem w615554 (hF' : w746866 j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, v149832 A B (c.z.step a) ∧ v149832 A B (c.z'.step a) ∧ v149832 A B (c'.z.step a) ∧
      v149832 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : w775528 Λ M) :
    w919496.v560712 (F x) (F' x) ≤ 4 * w322504.w553964 B := by
  have key : ∀ y ∈ v834982 Λ M j, w919496.v560712 (F y) (F' y) ≤ 4 * w322504.w553964 B := by
    rintro _ ⟨i, 𝔟, h, rfl⟩
    have hn : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast w306083 i
    rw [hF.gen, hF'.gen]
    refine w657597.w822391 (w783438 _) 𝔟 _ _ hAB (fun a => ?_) (fun a => ?_)
    · simp only [w972463, w221066, w560912.w927538 hn]; exact hs _
    · simp only [w972463, w221066, w560912.w927538 hn]; exact he _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := w181668 j x (ε / 2) (half_pos hε)
  linarith [key y hy, w919496.w654087 (F x) (F y) (F' x), w919496.w654087 (F y) (F' y) (F' x),
    hF.w836243 x y, hF'.w836243 y x, w919496.w640794 y x]

end w746866

end w904492.w904143
end w357961
