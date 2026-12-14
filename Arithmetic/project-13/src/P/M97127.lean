module

public import P.M09897
public import P.M48901
import P.M52636
import P.M52497

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {a₂ : w696799 (w921064 p) N}
open v287062 w830403
namespace v996760
variable {X G : v287062 a} (Φ : v996760 X 0)
theorem w380386 : w225675 Φ.H₀ ^ 2 = X.v384309 := by
  rw [v384309, sub_eq_zero.1 (abs_nonpos_iff.1 Φ.norm)]
private theorem w743117.w259617 (h : Φ.w743117 G 0) {i : ℕ} (hi : i ≤ 2) : G.w628572 i Φ.H₀ :=
  w869068 (h i hi)
private theorem w259617 {i : ℕ} (hi : i ≤ 2) : X.w628572 i Φ.H₀ := w869068 (Φ.w403448 i hi)
theorem w743117.w006794 (h : Φ.w743117 G 0) :
    G.w628572 0 Φ.b ∧ ∀ v ψ, w736061 p ψ → ψ v ≠ 0 → w560912.w746031 (G.F (w166090 w383107 v)) (G.H (w946462 w383107 ψ)) Φ.b ∧
      w530770 Φ.b (G.F (w166090 w383107 v)) = 0 ∧ w530770 Φ.b (G.H (w946462 w383107 ψ)) = 0 :=
  ⟨w651671 Φ (h.w259617 Φ (by norm_num)), fun _ _ hψ w573381 =>
    ⟨w404898 Φ (h.w259617 Φ le_rfl) hψ w573381, w240968 Φ (h.w259617 Φ le_rfl) hψ w573381⟩⟩
theorem w965404 (h : w316019 (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : w736061 p ψ) (h0 : ψ (e p 0) = 0)
    (w573381 : ψ v ≠ 0) : w560912.w746031 (G.F (w166090 w383107 v)) (G.H (w946462 w383107 ψ)) Φ.H₀ ∧ w530770 Φ.H₀ (G.H (w946462 w383107 ψ)) = 0 :=
  w101820 Φ (w869068 h) (v107074 0) hψ h0 w573381
theorem w856752 {ε : ℝ} (Φ : v996760 X ε) (hc : v874542 X G) (h : w316019 (G.f 2) (G.h 2) Φ.H₀ ≤ 0) (i : ℕ) :
    G.w628572 (i + 1) Φ.b ∧ G.w628572 (i + 1) Φ.w283160 := by
  have hb := w481646 Φ (w869068 h) i
  have ho := w646004 G (i + 1)
  exact ⟨hb, ho.w867545 hb (ho.w426290 (hc.w320653 G (Nat.succ_ne_zero i).symm) _)⟩
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem w865014 {z : M.F} (h₀ : X.w628572 0 z) (h₁ : X.w628572 1 z) :
    w560912.w746031 X.V X.V' z ∧ w530770 z X.V = w530770 z (X.f 0) + w530770 z (X.f 1) := by
  have hf := w138009 X (i := 1) (j := 0) one_ne_zero
  have hh := X.w863753.w320653 X (i := 1) (j := 0) zero_ne_one
  exact ⟨(w646004 X 1).w271414 (w646004 X 0) hf hh h₁ h₀, (w646004 X 1).w828581 hf h₁⟩
private theorem w886144 : w530770 Φ.H₀ (X.f 0) + w530770 Φ.H₀ (X.f 1) = (p + 1) * w225675 (X.f 0) ^ 2 :=
  sub_eq_zero.1 (abs_nonpos_iff.1 Φ.w070766)
theorem w264957 : w560912.w746031 X.V X.V' Φ.H₀ ∧ w530770 Φ.H₀ X.V = (p + 1) * w225675 (X.f 0) ^ 2 :=
  (w865014 (Φ.w259617 zero_le_two) (Φ.w259617 one_le_two)).imp_right fun h => h.trans Φ.w886144
theorem w415212 : w530770 Φ.H₀ (X.f 1) = (p + 1) * w225675 (X.f 0) ^ 2 / 2 - Φ.g := by
  rw [g]
  linarith [Φ.w886144]
theorem w152958 : w530770 Φ.b (X.f 0) = (p + 1) * w225675 (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [w369939 Φ (Φ.w259617 zero_le_two), g]
  ring
private theorem w634014 : X.w628572 0 Φ.b := w651671 Φ (Φ.w259617 zero_le_two)
private theorem w267829 : w530770 Φ.b (X.h 0) = -((p + 1) * w225675 (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(w646004 X 0).w860340 Φ.w634014, w152958]
theorem w350630 : Φ.w283160 ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((w646004 X 0).symm.smul _).w527326 ((w646004 X 0).symm.w305559 Φ.w634014.symm _)
theorem w679209 : w225675 Φ.b ^ 2 = (p + 1) ^ 2 * w225675 (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + w225675 Φ.w283160 ^ 2 := by
  rw [w283160, w909958, w889675, w659468, w267829, (w646004 X 0).w362796]
  push_cast
  ring
theorem w215006 : w530770 Φ.sig Φ.w283160 = w225675 Φ.w283160 ^ 2 := by
  have l := w646004 X 0
  have V := X.w816516
  have hh := X.w863753.w320653 X (i := 1) (j := 0) zero_ne_one
  obtain ⟨w239560, w580774⟩ := w865014 Φ.w634014 (w481646 Φ (Φ.w259617 le_rfl) 0)
  obtain ⟨w503246, w741547⟩ := w865014 l.w190929 hh
  have w224538 : X.w628572 0 X.V' := l.w867545 l.w190929 (X.w863753.w320653 X one_ne_zero)
  have w049589 : X.w628572 0 Φ.sig := l.w867545 (Φ.w259617 zero_le_two) (l.w426290 w224538 _)
  have h₁ : w530770 (X.h 0) (X.f 1) = 0 := by
    rw [w044525, X.w863753.w959880 (w689043 0) (v107074 1)]
    simp
  have h₂ : w530770 (X.h 0) (X.f 0) = -w225675 (X.f 0) ^ 2 := (w044525 _ _).trans (w098175 l).2.1
  have h₃ : w530770 (X.h 0) Φ.H₀ = w530770 Φ.b (X.h 0) := by
    rw [w044525, l.w860340 (Φ.w259617 zero_le_two), l.w860340 Φ.w634014, w369939 Φ (Φ.w259617 zero_le_two)]
  have w169130 : w530770 Φ.b Φ.sig = w225675 Φ.b ^ 2 + ((p : ℝ) + 1) / 2 * w530770 Φ.b (X.h 0) := by
    rw [sig, V.symm.w388871 Φ.w264957.1.symm w239560.symm, V.w860340 w239560, w580774, (w652624 Φ (Φ.w259617 le_rfl) 0).1,
      w044525, w897099 Φ (v107074 0), l.w860340 Φ.w634014]
    push_cast
    ring
  have w754161 : w530770 (X.h 0) Φ.sig = w530770 Φ.b (X.h 0) + ((p : ℝ) + 1) / 2 * w225675 (X.f 0) ^ 2 := by
    rw [sig, V.symm.w388871 Φ.w264957.1.symm w503246.symm, V.w860340 w503246, w741547, h₁, h₂, h₃]
    push_cast
    ring
  have w279088 := Φ.w679209
  rw [w283160, l.symm.w388871 Φ.w634014.symm w049589.symm, w044525, w169130, w044525 Φ.sig, w754161, w267829, ← w283160]
  push_cast
  linarith
variable [IsAlgClosed K] (hM : M.v296260 = 1)
include hM
theorem w661347 : w225675 Φ.sig ^ 2 = X.S ^ 2 := by
  have hV : w225675 X.V' ^ 2 = 2 * w225675 (X.f 0) ^ 2 := by
    rw [X.w816516.w362796, v287062.V, w909958, X.w365569, X.w211348 (v107074 1)]
    ring
  rw [sig, w909958, w380386, w849625 hM, w889675, mul_pow, hV, w659468, X.w816516.w860340 Φ.w264957.1,
    Φ.w264957.2]
  push_cast
  ring
section w265480
variable {a' : w696799 (w921064 p) N} {c : w202324 (a.comp (w121142 p w383107)) a'} {b' : N.F}
  (hc : w322504.w344565 c.tow976979 Φ.b b')
include hc
private theorem w153709 : (p ^ 2 + 1) * w225675 (v921748 Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * w225675 Φ.w283160 ^ 2) ≤
    w980156 (fun s => v921748 Φ c b' (w924615 s)) ^ 2 := by
  have h₁ := Φ.w284285.trans_eq (add_zero _)
  have h₂ := w416996 Φ hc hM (Φ.w259617 zero_le_two) ((p : ℝ≥0) / (p + 1))
  have hk : (p : ℝ) + 1 ≠ 0 := by positivity
  have h₃ : ((p : ℝ) + 1) ^ 2 * (w225675 Φ.b ^ 2 + (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) ^ 2 * w225675 (X.f 0) ^ 2 -
      2 * (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * w530770 Φ.b (X.f 0)) =
      (p + 1) ^ 2 * w225675 Φ.b ^ 2 + p ^ 2 * w225675 (X.f 0) ^ 2 - 2 * p * (p + 1) * w530770 Φ.b (X.f 0) := by
    push_cast
    field_simp
  rw [h₃, w152958, w679209] at h₂
  rw [w849625 hM] at h₁
  rw [w507669 Φ hc (v107074 0), w380386, w849625 hM, w679209]
  linarith
private theorem w317805 (hb' : ∀ g, a'.w392085 g b' = b') :
    X.S ^ 2 / 2 ≤ w225675 Φ.w283160 ^ 2 + w530770 (v921748 Φ c b' (e p 0)) (v921748 Φ c b' (e p 1)) := by
  have h₁ := Φ.w153709 hM hc
  have h₂ := w097808 ((w794493 c.tow976979).trans hM) (fun s => v921748 Φ c b' (w924615 s))
    (fun s => w507669 Φ hc (w888454 s)) fun _ _ h => w067117 Φ hb' h
  rw [w507669 Φ hc (v107074 0)] at h₁
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine le_of_mul_le_mul_left ?_ hp
  linarith
end w265480
theorem w422062 : X.S ^ 2 / 2 ≤ w225675 Φ.w283160 ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ := w630060 ⟨M, a.comp (w121142 p w383107), hM⟩ Φ.b Φ.w881367
  linarith [Φ.w317805 hM hc hb', w695864 Φ hc hb']
theorem w214202 (hb : w225675 Φ.w283160 ^ 2 ≤ X.S ^ 2 / 2) {a' : w696799 (w921064 p) N} (c : w202324 (a.comp (w121142 p w383107)) a')
    {b' : N.F} (hc : w322504.w344565 c.tow976979 Φ.b b') (hb' : ∀ g, a'.w392085 g b' = b') :
    ∃ Q : w960669 a', (∀ v, Q.F v = c.w392085 (Φ.H v) ⊞₂ b') ∧ Q.w518530 ∧
      (p ^ 2 + 1) * w225675 (Q.F (e p 0)) ^ 2 ≤ w980156 (fun s => Q.F (w924615 s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.w392085 (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : v287062 a, Φ.w743117 G 0 → ∃ G' : v287062 a', c.w891620 (G.v163401 w383107) G' ∧ Q.w743117 G' := by
  have hbl : w225675 Φ.w283160 ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (Φ.w422062 hM)
  have w775305 : w530770 (v921748 Φ c b' (e p 0)) (v921748 Φ c b' (e p 1)) = 0 :=
    le_antisymm (w695864 Φ hc hb') (by linarith [Φ.w317805 hM hc hb'])
  have star : (p ^ 2 + 1) * w225675 (v921748 Φ c b' (e p 0)) ^ 2 ≤ w980156 (fun s => v921748 Φ c b' (w924615 s)) ^ 2 := by
    have := Φ.w153709 hM hc
    rw [hbl] at this
    linarith
  have flat : v921748 Φ c b' (e p 0 + e p 1) ⊞₂ v921748 Φ c b' (e p 1) = v921748 Φ c b' (e p 0) ⊞₂ v921748 Φ c b' (e p 1) := by
    have := w687075 (fun s => v921748 Φ c b' (w924615 s))
      (fun s => (w507669 Φ hc (w888454 s)).trans (w507669 Φ hc (v107074 0)).symm)
      (fun _ _ h => (w067117 Φ hb' h).trans w775305) star (a := OnePoint.infty) (b := (1 : ZMod p))
      (s := (0 : ZMod p)) (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
    simp only [w924615, _root_.one_smul, _root_.zero_smul, add_zero] at this
    rw [w661912, this, w661912]
  refine ⟨⟨v921748 Φ c b', fun g _ => w565966 Φ hb' g, fun r v hr => by rw [v921748, Φ.w524043 r v hr, v921748], w763420 Φ hc, w775305,
    flat⟩, fun _ => rfl, fun _ => w425349 Φ hc hb', star, ?_, fun G hG => ?_⟩
  ·
    have w278090 : X.w628572 2 Φ.H₀ := Φ.w259617 le_rfl
    have h₁ := (w167338 Φ hc (w646004 X 1) (w481646 Φ w278090 0) (Φ.w259617 one_le_two)).2
    rw [(w652624 Φ w278090 0).1, w415212] at h₁
    change dist (v921748 Φ c b' (e p 0)) _ ^ 2 = _
    rw [w202324.w392085, v758105, w889675, w659468, h₁, w507669 Φ hc (v107074 0), w380386, w849625 hM,
      w679209, hbl, w305770, X.w211348 (v107074 1)]
    push_cast
    ring
  ·
    have w278090 : G.w628572 2 Φ.H₀ := hG.w259617 Φ le_rfl
    have w091031 := w481646 Φ w278090 0
    have w093005 : G.w628572 1 (Φ.H (e p 1)) := by
      simpa using (w101820 Φ w278090 (v := e p 0) (v107074 1) (w689043 0) (by simp) (by simp)).1
    have hk : c.w746031 (G.v163401 w383107) := by
      rw [w202324.w746031, w832055, w121323]
      exact (w871867 hc (w646004 G 1) w091031).1
    have w133764 := w753386 c hk
    refine ⟨_, w133764, ?_⟩
    rw [w960669.w743117, w628572, w628572, w133764.1, w133764.2, w832055, w121323]
    exact ⟨(w167338 Φ hc (w646004 G 1) w091031 (hG.w259617 Φ one_le_two)).1, (w167338 Φ hc (w646004 G 1) w091031 w093005).1⟩
end v996760
theorem w890814 [IsAlgClosed K] (hM : M.v296260 = 1) {X P : v287062 a} (hc : v874542 X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * w225675 (P.f 0) ^ 2 ≤ P.v384309)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : w970258 X P := by
  have hu := w449697 hM hs
  refine ⟨hc, hu, le_antisymm (w702726 hM X hu) ((sq_le_sq₀ dist_nonneg (w603083 _)).1 ?_)⟩
  rw [v758105, w889675, w659468, w044525] at hd
  push_cast at hd
  change w938749 X P ^ 2 ≤ X.S ^ 2
  rw [w621962 hc]
  linarith

end w357961.w080701
