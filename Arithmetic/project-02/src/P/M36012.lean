import P.M14858
import P.M44677

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w904676 : w625959 := by
  intro hA hB hM hP hS hc hpo w513829 hL hK L Ω F _ _ _ _ _ _ t hb hg C w619423 r d₀ d a₀ a hs
  have w250711 := hA.mean L Ω t hb
  have w444354 := hA.degree L Ω t hb F F F
  have hI := w250711.w327158
  obtain ⟨hν, hh, -, hle, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  obtain ⟨w150579, -, -⟩ := hM L Ω F t hb hg C
  obtain ⟨hka, hde, -, -⟩ := hP L Ω F t hb hg C
  obtain ⟨sc, w871141⟩ := hc L Ω t hb C.N
  obtain ⟨w573381, -, ⟨f, hf, hft⟩, ⟨e, he⟩, hj⟩ := w513829 L Ω F t hb hg C r d₀ d a₀ a hs
  obtain ⟨hi, hj0, -⟩ := hj e he
  have hl := hL L Ω F t hb hg C r d₀ d a₀ a hs w619423 e he
  obtain ⟨w743629, mv, -, -⟩ := w444354.basis (C.ν 2) _ e (he ▸ hν) hi
  rw [he] at mv
  obtain ⟨sj, w353001⟩ := w250711.product _ hj0
  have lin : ∀ (x y : ℝ) (φ ψ : w267866 L t → ℝ), v114827 φ → v114827 ψ →
      v114827 (fun b => x * φ b + y * ψ b) ∧ v463997 (fun b => x * φ b + y * ψ b) = x * v463997 φ + y * v463997 ψ := by
    intro x y φ ψ h1 h2
    refine ⟨w250711.map₂ (fun u v => x * u + y * v) φ ψ (by simp) h1 h2, ?_⟩
    rw [← hI.smul x φ h1, ← hI.smul y ψ h2]
    exact hI.add (x • φ) (y • ψ) (w250711.map₂ (fun u _ => x * u) φ φ (by simp) h1 h1)
      (w250711.map₂ (fun u _ => y * u) ψ ψ (by simp) h2 h2)
  obtain ⟨s1, m1⟩ := lin 1 (-1) _ _ w743629 sj
  obtain ⟨s2, w066881⟩ := lin 1 (-1) _ _ s1 sc
  have e2 : (fun b => 1 * (1 * w553964 (w907786 Ω (C.ν 2 b) e) + -1 * w553964 (b.1 (v511422 C.X a₀ a e))) + -1 * v599583 C.N b) =
      w316019 C a₀ a e := by
    funext b
    simp only [w316019]
    ring
  rw [e2] at s2 w066881
  rw [m1, ← mv, w353001, w871141] at w066881
  have slope := hS L Ω F t hb hg C (le_trans (by norm_num) w619423) w573381 _ s2 fun b => (hl b).1
  have hk : C.w488808 = 12 * ((w180682 (C.ν 2) (C.X.R 2 0) + C.v426578) / 13) - C.v426578 := rfl
  have hd : v463997 (fun b : w267866 L t => delta L C.X b.1) = C.v426578 := rfl
  obtain ⟨sd, w457948⟩ := w444354.drop_eq _ _ _ hν hh
  obtain ⟨w624511, w894543⟩ := lin (2000 * 10 ^ 12) (-4000) _ _ w150579 s2
  have h3 := hI.mono w250711.both sd w624511 fun b => ((hl b).2.1).trans (le_of_eq (by ring))
  obtain ⟨w886459, w258653⟩ := lin (10 ^ 12) (-1) _ _ w150579 s2
  obtain ⟨w407511, w743280⟩ := lin 1 1 _ _ sc w886459
  have h5 := hK L Ω F t hb (C.hat 2) _ f _ hh hft w407511 fun b v w573381 => by
    rw [hf v w573381]
    refine ((hl b).2.2 v w573381).trans (mul_le_mul (le_of_eq ?_) (by exact_mod_cast (hle b v w573381).1) (by positivity)
      (by positivity))
    congr 1
    ring
  have hW : Submodule.span Ω {q | q ∈ C.X.R 2 0 ∧ w076561 C.X a₀ q = 0} = C.X.R 2 0 ⊓ LinearMap.ker f := by
    rw [← Submodule.span_eq (C.X.R 2 0 ⊓ LinearMap.ker f)]
    congr 1
    ext q
    exact and_congr_right fun hq => by simp [hf q hq]
  rw [w894543, hd, ← w457948] at h3
  rw [w743280, w258653, w871141, hd] at h5
  rw [hW]
  refine ⟨by linarith, by linarith, by linarith, fun b i q hq h0 => ?_⟩
  obtain ⟨-, ⟨w, hw, hwu⟩, -⟩ := w250711.w405995 C.N b
  simpa [h0] using (hpo L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu q hq).2 i

end w439130.w902588.w526801
