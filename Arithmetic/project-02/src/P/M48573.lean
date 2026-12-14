import P.M09808
import P.M49490

noncomputable section

namespace w439130.w902588.Pair

open Module IntermediateField w827012
open scoped NNReal

theorem w074602 : w237287 := by
  intro hA w464723 w094007 w272167 w422377
  unfold w652725 w677905
  intro L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT
  obtain ⟨w862095, w851238, w713593, w322958, w383679, w768299⟩ := w272167 L Ω t hB N σ V V' r j ν ν' e hT
  have hM := hA.mean L Ω t hB
  have w585416 : v114827 (w824133 N σ) := (w464723 L Ω t hB N).1 σ hT.w727026
  obtain ⟨N', hNN', -, hG⟩ := hM.level N ∅
  obtain ⟨w543610, w799446⟩ := w768299 N' hNN' hG
  have hσ : ∀ c ∈ N.1, σ c ∈ N'.1 := fun c hc => w987378 hNN' hG σ hc
  have hloc := w422377 L Ω t hB N σ V V' r j ν ν' e hT
  have w319061 := hA.degree L Ω t hB (V × V') V V
  have w497769 := hA.degree L Ω t hB V V' V
  have w930805 := hA.degree L Ω t hB V' V V
  have hμ : w092911 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (both Ω j e) ∧
      w180682 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (both Ω j e) =
        w180682 ν (.span Ω (Set.range e)) + w180682 ν' (.span Ω (Set.range (j ∘ e))) :=
    w497769.prod ν ν' _ _ hT.w246212 w851238
  have hP : w092911 (w103188 N σ j ν ν' e) (both Ω j e) := by
    refine ⟨fun b => (hloc b).2.1, N', r + r, w476729 j e, w565082 j e,
      w717644 hNN' hσ hT.w144029 hT.ind w862095 w543610 w799446 fun b => (hloc b).1, ?_⟩
    obtain ⟨-, -, -, h₁⟩ := w497769.basis ν r e hT.w246212 hT.ind
    obtain ⟨-, -, -, h₂⟩ := w930805.basis ν' r (j ∘ e) w851238 w862095
    obtain ⟨c, hc, hp⟩ := hM.both _ _ (hM.both _ _ h₁ h₂) w585416.2
    refine ⟨c, hc, fun b hb => ?_⟩
    obtain ⟨⟨hb₁, hb₂⟩, w877967⟩ := hp b hb
    refine (w352680 hb₁ hb₂).congr fun p hp => ?_
    rw [w565082] at hp
    obtain ⟨-, -, -, hle⟩ := hloc b
    refine le_antisymm (hle p hp).1 ?_
    have h := (hle p hp).2
    rw [w877967, neg_zero, Real.exp_zero, one_mul] at h
    exact_mod_cast h
  have w551031 : (fun b => drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (w103188 N σ j ν ν' e b) (both Ω j e)) =
      fun b => (r : ℝ) * w824133 N σ b := funext fun b => (hloc b).2.2.1
  have w387345 : v463997 (fun b => (r : ℝ) * w824133 N σ b) = r * v463997 (w824133 N σ) :=
    hM.w327158.smul (r : ℝ) _ w585416
  have hde := (w319061.drop_eq _ _ _ hμ.1 hP).2
  rw [w551031] at hde
  refine ⟨hP, by linarith [hμ.2], ?_⟩
  intro J w513829 a ha
  have w327726 := w319061.sub _ _ J hμ.1 w513829
  have w213934 := w319061.drop_eq _ _ J w327726 (w319061.sub _ _ J hP w513829)
  have hfb := w980874 hT.ind w862095
  have w167635 : ∀ b, ((finrank Ω J : ℝ) - r) * w824133 N σ b ≤
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (w103188 N σ j ν ν' e b) J := by
    intro b
    obtain ⟨-, w119982, hdb, hle⟩ := hloc b
    obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = Real.exp (-w824133 N σ b) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
    have hc0 : 0 < c := by
      rw [← NNReal.coe_pos, hc]
      exact Real.exp_pos _
    have hlg : w553964 c = w824133 N σ b := by simp only [w553964, hc, Real.log_exp, neg_neg]
    have hcle : ∀ p ∈ both Ω j e, c * w103188 N σ j ν ν' e b p ≤ ν b p.1 ⊔ ν' b p.2 := fun p hp => by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, hc]
      exact (hle p hp).2
    have hds := (hA.norm Ω (V × V') V b.1).w028512 (fun p : V × V' => ν b p.1 ⊔ ν' b p.2)
      (w103188 N σ j ν ν' e b) (both Ω j e) J c (hμ.1.1 b) w119982 w513829 hc0 hcle
    rw [hdb, hfb, hlg] at hds
    push_cast at hds
    have he1 : ((finrank Ω J : ℝ) - r) * w824133 N σ b =
        r * w824133 N σ b - ((r : ℝ) + r - finrank Ω J) * w824133 N σ b := by ring
    rw [he1]
    exact hds
  have w890153 : v114827 fun b => ((finrank Ω J : ℝ) - r) * w824133 N σ b :=
    v114827.map₂ hM.both (fun x _ => ((finrank Ω J : ℝ) - r) * x) (by simp) w585416 w585416
  have hmono := hM.w327158.mono hM.both w890153 w213934.1 w167635
  have w710136 : v463997 (fun b => ((finrank Ω J : ℝ) - r) * w824133 N σ b) =
      ((finrank Ω J : ℝ) - r) * v463997 (w824133 N σ) :=
    hM.w327158.smul _ _ w585416
  have w469651 := (w094007 L Ω t hB (V × V') _ J w327726).2.2.1 a fun p hp hp0 => by
    have hpb : p ∈ (Submodule.span Ω (Set.range e)).prod (Submodule.span Ω (Set.range (j ∘ e))) := w513829 hp
    obtain ⟨hp1, hp2⟩ := Submodule.mem_prod.mp hpb
    have w573652 := (w319061.line _ _ p hμ.1 (w513829 hp) hp0).1
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => hp0 (Prod.ext h1 h2)
      have hw : j.symm p.2 ∈ Submodule.span Ω (Set.range e) :=
        (w322958 _).mpr (by rwa [AddEquiv.apply_symm_apply])
      have hw0 : j.symm p.2 ≠ 0 := fun h => h2 (by simpa using congrArg j h)
      have w573381 := w383679 _ hw hw0
      rw [AddEquiv.apply_symm_apply] at w573381
      have w667311 := (w930805.line ν' _ p.2 w851238 hp2 h2).1
      have hm := hM.w327158.mono hM.both w573652 w667311 fun b =>
        w599189 (w271974 (w851238.1 b) hp2 h2) le_sup_right
      exact hm.trans (w573381.le.trans (ha _ hw hw0))
    · have w239942 := (w497769.line ν _ p.1 hT.w246212 hp1 h1).1
      have hm := hM.w327158.mono hM.both w573652 w239942 fun b =>
        w599189 (w271974 (hT.w246212.1 b) hp1 h1) le_sup_left
      exact hm.trans (ha _ hp1 h1)
  linarith [w213934.2]

end w439130.w902588.Pair
