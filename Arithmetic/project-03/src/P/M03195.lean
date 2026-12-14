import P.M05114
import P.M76969
import P.M47852
import P.M67474
import P.M25005
import P.M99292
import P.M59853
import P.M68756
import P.M02187
import P.M95233
import P.M32611
import P.M43957

namespace w439130.w611278

open w595962

theorem w799720 (hP : w785406) : w761930 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := w819526 g
  obtain ⟨M₂, hM₂, h₂⟩ := hP g
  refine ⟨M₁ * M₂ * w001898 g,
    Nat.mul_pos (Nat.mul_pos hM₁ hM₂) (w891947 g), fun M hM hd => ?_⟩
  obtain ⟨δ, b₀, hb₀, w800715, w795580, hsep⟩ :=
    h₁ M hM ((Dvd.intro (M₂ * w001898 g) (by ring)).trans hd)
  obtain ⟨N₁, hN₁, hpres⟩ := h₂ M hM ((Dvd.intro_left M₁ (by ring) :
    M₂ ∣ M₁ * M₂) |>.trans ((Dvd.intro (w001898 g) rfl).trans hd))
  exact ⟨N₁, δ, b₀, hN₁, hb₀, hpres, w800715,
    w023044 hM ((Dvd.intro_left _ rfl).trans hd), w795580, hsep⟩

theorem w455087 : w356554 :=
  w042276 w839077 w734905
    w765408
    (w501387 w338888 w566863)

theorem w308797 (hP : w785406)
    (hT : w036464) : w528059 :=
  w572553 (w799720 hP) (w948991 hT)
    w455087


open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module in
theorem w381656 (hIn : w761930) (w449987 : w277865)
    (w696391 : w979603) (w181020 : w151347)
    (w959197 : w044985) (w485163 : w786456)
    (w320415 : w910744) (hGE : w158056) (w719167 : w299788)
    (w908336 : w155043) (w208019 : w108878)
    (w161420 : w265787) (w201239 : w928159) (w415612 : w954921)
    (w298416 : w904817) (w911481 : w897726) (w098618 : w258057)
    (w105017 : w493513) (w740395 : w573904) (w226872 : w592138)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), w001898 g ∣ M → w031275 g M hM)
    (hBC : w356554) : w528059 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := w501543 hIn w449987 w696391 (w485163 w181020 w959197) w320415 hGE w719167
    w908336 w208019 w161420 w201239 w415612 w298416 w911481 w098618 g
  refine ⟨M₁ * w001898 g, Nat.mul_pos hM₁ (w891947 g), fun M hM w956047 d => ?_⟩
  have hdvd : M₁ ∣ M := (dvd_mul_right _ _).trans w956047
  have hrel : w001898 g ∣ M := (dvd_mul_left _ _).trans w956047
  obtain ⟨N, b, N₁, hN, hb, w877461, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ w799057 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, w264725⟩ := w877461 τ hτ L i y hy hζ w799057
  have hclosed : ∀ k : w508860 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (w508860 hM ρ)) :=
    hAlg g M hM hrel τ hτ L i y hy w799057 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, w784983, w077858, hcomp⟩ := w740395 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ w799057 hclosed
  obtain ⟨m', hm', hle⟩ := hBC g L L₁ (w508860 hM ρ) (w508860 hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : w046480 i₁ (w667951 M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, w075085⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ w077858 F₁ ρ₁ w784983 (w264725 F₁ ρ₁ w784983) m' hm'
  have key := w105017 g L₁ _ m' (w935068 g M) _ a N b hy0 ha hN hb hfin w075085
  rw [w226872 L L₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have w125541 : (Module.finrank ℚ L₁ : ℝ) = d * Module.finrank L L₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  apply w388670 hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [w125541]
  ring

theorem w574999 (hIn : w761930)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), w001898 g ∣ M → w031275 g M hM)
    (hBC : w356554) : w528059 :=
  w381656 hIn w982218 w510725
    w521284 w400757
    w295567 w883689
    w625791 w884135
    (w282146 w072009 w948300
      w932764 w956115
      w893890 w063286
      w211933 w449558
      w578998 w067438 w915025
      w981056)
    w694197 w689562 w920307
    w292568 w886695 w199903
    w448998 w667764 w598973
    w560834 hAlg hBC

theorem w296977 (hP : w785406)
    (hAC : w576574) : w528059 :=
  w574999 (w799720 hP)
    (fun g M hM hd => hAC g M hM (w023044 hM hd)) w455087

end w439130.w611278
