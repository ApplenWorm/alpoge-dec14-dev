import P.M97015
import P.M86607
import P.M20702
import P.M18965
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix Polynomial w063846
open w692049 (w793557 w277309 Eqv v080436 w269440)
open Top.w959494
open Top (w559729)
open w380013 (w871026 w036862)
theorem w825858 : w369073 := by
  classical
  intro _ w748634 w057319 sep w332982 fin good w878428 S ord D w996693
  obtain ⟨k, w334231, w472461⟩ := ord D w996693
  haveI := w334231
  obtain ⟨w990750, w819094, w624311⟩ := w316467 k
  refine ⟨w990750 * D.n.factorial, (S.C D).ζ 3, mul_pos w819094 (Nat.factorial_pos _), ((S.C D).base 3 (by norm_num) dvd_rfl).2,
    fun p v x 𝔱 f u _ hζ cf w382937 w062960 => ?_⟩
  have hp : p.Prime := v.hp.1
  obtain ⟨w349351, hIn, hkx⟩ := (good D (S.C D)).2 x (w031033 D w382937)
  haveI : FiniteDimensional ℚ w349351 := hIn.2.1
  have w042865 := (S.C D).wf _ x x u w062960
  rcases Nat.eq_zero_or_pos f with rfl | w085608
  · refine ⟨1, ⟨⟨fun a => by rw [one_mul, one_mulVec, mul_one], fun y hy => by
      rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]; exact hy⟩, by simp, fun a _ => one_mulVec a⟩,
      by rw [pow_zero, one_smul]; exact isIntegral_one, fun M hM => ?_⟩
    have m1 : (S.C D).w180751 (RingEquiv.refl ℂ) x x fun _ => 1 :=
      ((S.C D).one x w382937.1.1 x _).2 ⟨1, Subgroup.one_mem _, by simp [v089970], fun N _ i j => by simp⟩
    have w342583 : (S.C D).w180751 (RingEquiv.refl ℂ) x x u := by rw [pow_zero] at w062960; exact w062960
    obtain ⟨hf1, -⟩ := fin D (S.C D) w349351 x hIn M hM.1
    have cg := hf1 _ _ _ m1 w342583
    obtain ⟨j, A, e⟩ := w675438 (p := p) cg
    exact ⟨j, A, by rw [sub_zero] at e; rw [← e, show w277309 (1 : w427199 D.n ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]⟩
  set τ := v.σ ^ f
  obtain ⟨δ₀, hsep, w724196, w719490, hPc⟩ := sep D 𝔱 x w382937
  obtain ⟨N, w314287, hN⟩ := w472461 𝔱 x δ₀ w382937 hsep
  obtain ⟨-, -, w510773, -⟩ := w332982 D x w382937.1.1 δ₀ hsep.1.1.1 hsep.1.2.1 (w225082 D w382937.1.2.2 hsep.1.2.2)
  haveI : Finite (w022064 δ₀) := (rootSet_finite _ _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (w022064 δ₀)) :=
    IntermediateField.finiteDimensional_adjoin fun b hb =>
      (show IsAlgebraic ℚ b from ⟨_, (mem_rootSet.1 hb).1, (mem_rootSet.1 hb).2⟩).isIntegral
  set k' : w559729 := k ⊔ IntermediateField.adjoin ℚ (w022064 δ₀) ⊔ w349351
  have w119817 : τ ((S.C D).ζ 3) = (S.C D).ζ 3 := pow_mem (S := MulAction.stabilizer w509195 ((S.C D).ζ 3)) hζ f
  have w825776 : v050344 k' τ := by
    obtain ⟨s, hs⟩ := (Dvd.intro _ rfl : w990750 ∣ w990750 * D.n.factorial).trans cf
    obtain ⟨s', hs'⟩ := (Dvd.intro_left _ rfl : D.n.factorial ∣ w990750 * D.n.factorial).trans cf
    have h1 : v050344 k τ := by
      show v050344 k (v.σ ^ f); rw [hs, pow_mul]; exact (v817048 k).pow_mem (w624311 v.σ) s
    have h2 : v050344 (IntermediateField.adjoin ℚ (w022064 δ₀)) τ := by
      show v050344 _ (v.σ ^ f); rw [hs', pow_mul]; exact (v817048 _).pow_mem (w778043 δ₀ v.σ) s'
    exact w774274.2 (sup_le (sup_le (w774274.1 h1) (w774274.1 h2)) (w774274.1 (hkx τ u w119817 w062960)))
  let mk : w509195 → ℕ → w427199 D.n ℤ := fun σ => if σ = τ then u else if h : ∃ w, (S.C D).w180751 σ x x w then h.choose else 1
  have w815365 : ∀ σ, v050344 k' σ → (S.C D).w180751 σ x x (mk σ) := fun σ hσ => by
    by_cases e : σ = τ
    · simp only [mk, if_pos e]; rw [e]; exact w062960
    · have ex := (w748634 D (S.C D) w349351 x hIn).2.1 σ fun a m => hσ a (le_sup_right (a := k ⊔ _) m)
      simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
  have w399803 : ∀ σ, (S.C D).w180751 σ x x (mk σ) ∨ mk σ = 1 := fun σ => by
    by_cases e : σ = τ
    · left; simp only [mk, if_pos e]; rw [e]; exact w062960
    · by_cases ex : ∃ w, (S.C D).w180751 σ x x w
      · left; simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
      · right; simp only [mk, if_neg e, dif_neg ex]
  have w182588 : mk τ = u := if_pos rfl
  let wt : ℂ → ℤ := fun b => w416067 (Complex.I * eval b w719490)
  obtain ⟨P, hPb, hPe⟩ := w878428 D.n N δ₀ wt k' mk w314287 hsep.2.2.1 inferInstance
    (fun b hb => ⟨(le_sup_left : k ⊔ IntermediateField.adjoin ℚ (w022064 δ₀) ≤ k') ((le_sup_right : IntermediateField.adjoin ℚ (w022064 δ₀) ≤ k ⊔ IntermediateField.adjoin ℚ (w022064 δ₀))
        (IntermediateField.subset_adjoin ℚ (w022064 δ₀) hb)), w510773 b hb, w053783 _, by
      obtain ⟨z, hz, hzb⟩ := w945018 δ₀ hb
      show w416067 (Complex.I * eval b⁻¹ w719490) = -w416067 (Complex.I * eval b w719490)
      rw [w672471 (w510773 b hb)]; exact (w396069 D w382937.1.1 hPc hz hzb).2⟩)
    (fun M hM => by
      obtain ⟨hf1, E, w123312, hE⟩ := fin D (S.C D) w349351 x hIn M hM
      refine ⟨fun σ σ' hσ hσ' => hf1 _ _ _ (w815365 _ ((v817048 k').mul_mem hσ hσ'))
          ((S.C D).mul σ' σ x x x _ _ (w815365 σ' hσ') (w815365 σ hσ)), fun σ M' hσ hd =>
          ((S.C D).wf _ x x _ (w815365 σ hσ)).2.2.2.1 M' M hM hd, E, w123312, fun σ hσ => ?_⟩
      rcases w399803 σ with hm | e
      · exact hE σ _ hσ hm
      · rw [e]; intro i j; simp)
    (fun q w hq hw => by
      have hfw : v050344 k' w.σ := hw.v062926
      obtain ⟨ψ, hψ, w313463, hψs⟩ := hN q w (mk w.σ) hq (hw.mono le_sup_left) (w815365 _ hfw)
      obtain ⟨P', hP'⟩ := w724196 ψ hψ
      obtain ⟨-, -, w873024, -⟩ := w332982 D x w382937.1.1 ψ hψ.1.1 hψ.2.1 (w225082 D w382937.1.2.2 hψ.2.2)
      refine ⟨P', fun b hb => ?_, fun M hM hc => hP' ▸ w313463 M hM hc⟩
      obtain ⟨z, hz, hzb⟩ := w945018 δ₀ hb
      obtain ⟨e1, e2⟩ := w788887 hP' hz hzb
      exact ⟨w873024 _ e2, hψs z _ _ hz (w396069 D w382937.1.1 hPc hz hzb).1 e1⟩)
    p f v τ w825776 (w710322 v w085608)
  rw [w182588] at hPe
  have hom := w000245 hp D.L hPe fun M M0 a => (w042865.2.2.2.2 M M0 a).1
  have det := w220877 δ₀ hsep.2.2.1 P fun b hb h0 => by
    have := (hPb b hb).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ a ∈ 𝔱, aeval δ₀ P *ᵥ a = a := fun a ha => by
    obtain ⟨N', w018519, a', ha'⟩ := w254402 a
    have mt : w684624 a' ∈ 𝔱 := by rw [ha']; exact 𝔱.smul_mem _ ha
    have := w543434 hp hPe a' fun M i M0 => w057319 D (S.C D) τ x u w062960 a' (w842733 D w382937 mt) M i M0
    rw [ha', mulVec_smul] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 w018519.ne') this
  obtain ⟨iso, -⟩ := w332982 D x w382937.1.1 _ hom det (w225082 D w382937.1.2.2 hfix)
  refine ⟨aeval δ₀ P, ⟨iso.2.2, det, hfix⟩, ?_, fun M hM => hPe M hM.1 hM.2.2⟩
  have e : (p : ℚ) ^ f • aeval δ₀ P = aeval δ₀ (C ((p : ℚ) ^ f) * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e]
  refine w546051 δ₀ hsep.2.2.1 _ fun b hb => ?_
  rw [map_mul, aeval_C]
  convert (hPb b hb).2 using 2
  simp
end w581521.w851932
