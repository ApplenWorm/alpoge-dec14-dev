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
  let ψ : K →+* K := (Λ.φ.symm : K →+* K) ^ f
  have e : Λ.v485831 f = OnePoint.map ψ := by rw [w143928.v485831, RingHom.coe_pow]; rfl
  exact ⟨_, fun s => by rw [e, OnePoint.map_smul]⟩

theorem w259909 {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.v485831 f (γ • s) = γ' • Λ.v485831 f s) (𝔟 : w657597 M)
    (h : 𝔟.w015542) : w775528.w091073 γ (w775528.gen Λ f 𝔟 h) = w775528.gen Λ f (𝔟.w091073 γ') ((𝔟.w015572 γ').2.1.2 h) := w775528.ext fun s => by
  change 𝔟.v892529 (v749107 (Λ.v485831 f (γ • s))) = (𝔟.w091073 γ').v892529 (v749107 (Λ.v485831 f s))
  obtain ⟨u, hu, e⟩ := w199244 γ' (Λ.v485831 f s)
  rw [𝔟.w154097, e, 𝔟.w407761 _ hu, hγ]
end w756787

omit [Infinite K] in
theorem w306083 (i : ℕ) : Λ.q ^ i ≠ 0 := (pow_pos Λ.q_pos i).ne'

namespace w746866
variable {j : ℕ} {s : OnePoint K} {c c' : v174840 M} {F F' : w775528 Λ M →o M.Sub Unit} (hF : w746866 j s c F)
include hF

theorem w990904 (x : w775528 Λ M) : w560912.w911999 c.z c.z' (F x) := by
  refine c.w224517.w426676.2.2.2.2 fun ε hε => ?_
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, w305471⟩ := w181668 j x ε hε
  refine ⟨_, ?_, (hF.w836243 _ _).trans_lt w305471⟩
  have w403448 := 𝔟.w112733 (w783438 (Λ.v485831 (j + i) s)) (c.smul (Λ.q ^ i))
  rw [w560912.w911999, w972463, w221066, w659468, w659468, ← mul_add, mul_eq_zero] at w403448
  rw [hF.gen]
  exact w403448.resolve_left (by exact_mod_cast w306083 i)

theorem v665726 (hz : c.z = 0) (x : w775528 Λ M) : F x = x.1 s := by
  refine w432722 j F.mono (w775528.ev s).mono hF.val (w775528.w415611 s) (fun i 𝔟 h => ?_) x
  rw [hF.gen, w210189, 𝔟.w829192 (w783438 _) _ (by rw [w972463, hz, w903466.v171606])]
  change _ = 𝔟.v892529 (v749107 (Λ.v485831 (j + i) s))
  rcases w585828 (Λ.v485831 (j + i) s) with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, 𝔟.w407761 _ (neg_ne_zero.2 one_ne_zero)]

theorem v639272 : w746866 (j + 1) s (c.smul Λ.q) F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [Nat.add_assoc, hF.gen]
  exact w306609 _ (by rw [w782484, pow_add, pow_one, mul_comm]) (by rw [w214673, pow_add, pow_one, mul_comm])

theorem congr (m : ℤ) (hz : c'.z = c.z.v933416 m) (hz' : c'.z' = c.z'.v933416 (-m)) : w746866 j s c' F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [hF.gen]
  refine (𝔟.w535311 (w783438 _) _ (w783438 _) (one_smul K _).symm _ ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
  · rw [w972463, w972463, hz, w009024 (w306083 i), Int.cast_mul, Int.cast_natCast]
  · rw [w221066, w221066, hz', w009024 (w306083 i), Int.cast_mul, Int.cast_natCast, mul_neg]

theorem v633342 (hF' : w746866 j s c F') (x : w775528 Λ M) : F x = F' x :=
  w432722 j F.mono F'.mono hF.val hF'.val (fun i 𝔟 h => (hF.gen i 𝔟 h).trans (hF'.gen i 𝔟 h).symm) x

theorem w091073 [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : w746866 j t c F') (e : s = γ • t) (x : w775528 Λ M) :
    F' (w775528.w091073 γ x) = F x := by
  refine w432722 j (F := fun x => F' (w775528.w091073 γ x)) (F'.mono.comp (w775528.w091073 γ).monotone) F.mono
    (fun x => (hF'.val _).trans (w775528.w353860 γ x)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := w156875 (Λ := Λ) γ (j + i)
  rw [w259909 γ hγ, hF'.gen, hF.gen, e, w210189, w210189, w624657, hγ]

theorem hom {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) {d : v174840 N} {G : w775528 Λ N →o N.Sub Unit}
    (hG : w746866 j s d G) (hz : d.z = w322504.w842033 φ hφ c.z) (hz' : d.z' = w322504.w842033 φ hφ c.z') (x : w775528 Λ M) :
    G (w775528.hom φ hφ x) = φ.app Unit (F x) := by
  refine w432722 j (L := N.Sub Unit) (F := fun x => G (w775528.hom φ hφ x)) (G := fun x => φ.app Unit (F x))
    (G.mono.comp (w775528.hom φ hφ).mono) (fun _ _ h => φ.mono (F.mono h))
    (fun x => (hG.val _).trans (w775528.w806261 φ hφ x)) (fun x => (hφ _).trans (hF.val x)) (fun i 𝔟 h => ?_) x
  rw [w646785, hG.gen, hF.gen]
  refine 𝔟.w443395 (w783438 _) _ φ hφ _ ?_ ?_
  · rw [w972463, w972463, hz, w322504.w842033, w322504.w842033, w560912.w903514]
  · rw [w221066, w221066, hz', w322504.w842033, w322504.w842033, w560912.w903514]

theorem w615554 (hF' : w746866 j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, v149832 A B (c.z.step a) ∧ v149832 A B (c.z'.step a) ∧ v149832 A B (c'.z.step a) ∧
      v149832 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : w775528 Λ M) :
    w919496.v560712 (F x) (F' x) ≤ 4 * w322504.w553964 B := by
  refine w919496.w454414 (w181668 j) (f := fun x => w919496.v560712 (F x) (F' x))
    (fun x ε hε => ⟨ε / 2, half_pos hε, fun y w305471 => ?_⟩) ?_ x
  · linarith [w919496.w654087 (F x) (F y) (F' x), w919496.w654087 (F y) (F' y) (F' x), hF.w836243 x y,
      hF'.w836243 y x, w919496.w640794 y x]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    have hq : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (w306083 i)
    rw [hF.gen, hF'.gen]
    refine 𝔟.w822391 (w783438 _) _ _ hAB (fun a => ?_) fun a => ?_
    all_goals simp only [w972463, w221066, w560912.w927538 hq]
    exacts [hs _, he _]

end w746866

end w904492.w904143
end w357961
