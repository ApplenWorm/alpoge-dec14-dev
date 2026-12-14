module

public import P.M69642
import P.M33273

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v622112
variable {A : v746865} (d : v622112 A)

theorem w627720 {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (w605702 : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have h₁ : Tendsto (fun J => (lam J : ℝ) * (1 / (|c| + 1))) 𝒰 atTop :=
    (tendsto_natCast_atTop_atTop.comp w605702).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hc, w605702.eventually_ge_atTop 1] with J w513829 h1
  have w860464 : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (u J) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self c]

theorem w740009 (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (w605702 : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.w157387 𝒰 u lam) := by
  let σ : w584766 := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), w627720 w605702 hu⟩
  have hl : w243668.w077896 σ lam := ⟨w605702, hu.imp fun c hc => hc.mono fun J w513829 => by
    have := mul_le_mul_of_nonneg_left w513829 (Nat.cast_nonneg (α := ℝ) (lam J))
    change (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J))
    nlinarith⟩
  have e : ∀ J, (lam J : ℝ) ^ 2 * Real.log (u J) = lam J * σ.u J := fun J => by simp only [σ]; ring
  obtain ⟨R⟩ := (w243668.v956908 d σ).w719132
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ := w694147.w544664 σ.𝒰 (fun _ => A.M.Sub Unit) 1 (w243668.w120621 A)
  obtain ⟨a, ha⟩ := w243668.w677320 R
  obtain ⟨mv, w495259⟩ := a.w475469
  have w163620 : ∀ c y (g : ℕ → w354531 v642603), A.w493815 lam c y → ∀ n,
      (w243668.v485645 R 𝔘).v885041 (w243668.v500975 𝔘 lam fun J => A.tow058570.v481252 (g J) (y J)) =
        a.w640331 g ((w243668.v485645 R 𝔘).v885041 (w243668.v500975 𝔘 lam y)) ∧
      (w243668.v485645 R 𝔘).b (w243668.v500975 𝔘 lam fun J => A.tow058570.v481252 (g J) (y J)) (a.w640331 g n) =
        (w243668.v485645 R 𝔘).b (w243668.v500975 𝔘 lam y) n := fun c y g hy n => by
    obtain ⟨γ₀, γ, h₀, h₁, -, h₂⟩ := w243668.w139809 R 𝔘 a ha g
    have : (w243668.v500975 𝔘 lam fun J => A.tow058570.v481252 (g J) (y J)) = γ (w243668.v500975 𝔘 lam y) :=
      w560912.ext (funext fun β => by rw [h₁, w243668.w705082 𝔘 hl hy g h₀])
    rw [this]
    exact h₂ _ n
  refine ⟨{ 𝔏 := 𝔏, v := w243668.v485645 R 𝔘, cls := w243668.v500975 𝔘 lam, mv := mv
            w430380 := fun g n hn => (w495259 g n).symm ▸ w243668.w260082 R a ha g hn
            w016508 := fun g n => (w495259 g n).symm ▸ a.w907786 g n.pt.2
            w408598 := fun g => (w495259 g _).trans (a.w823544 g)
            w814368 := fun c y z => w243668.w814368 𝔘 hl
            w597634 := fun c y => w243668.w597634 𝔘 hl
            w815810 := fun c y z => w243668.w815810 𝔘 hl
            w723690 := fun c y z ξ hy hz => w243668.w723690 𝔘 hl hy hz ξ
            w275783 := fun c y g hy => (w163620 c y g hy v887503.o).1.trans (w495259 g _).symm
            w115964 := fun c y g n hy => (w495259 g n).symm ▸ (w163620 c y g hy n).2
            w348966 := fun c y z r' r x ξ h hx => ?_
            w677065 := fun c y z κ hy hz h => w243668.w023735 R 𝔘 hl hy hz (by simpa only [e] using h) }⟩
  simp only [e]
  refine w243668.w639285 R 𝔘 hl h (hx.congr' ?_)
  filter_upwards [w605702.eventually_ge_atTop 1] with J h1
  have : (lam J : ℝ) ≠ 0 := by positivity
  simp only [σ]
  rw [mul_div_mul_left _ _ this]

end v622112
end w357961
