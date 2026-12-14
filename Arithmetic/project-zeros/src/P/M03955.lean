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
  have pos : (0 : ℝ) < max c 1 := lt_max_of_lt_right one_pos
  refine tendsto_atTop_mono' 𝒰 ?_ ((tendsto_natCast_atTop_atTop.comp w605702).atTop_div_const pos)
  filter_upwards [hc, w605702.eventually_ge_atTop 1] with J w513829 h1
  have one : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have sq : (lam J : ℝ) ^ 2 ≤ max c 1 * Real.log (u J) :=
    w513829.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_natCast_nonneg _))
  rw [Function.comp_apply, div_le_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_left sq (by positivity : (0 : ℝ) ≤ lam J)]

theorem w740009 (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (w605702 : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.w157387 𝒰 u lam) := by
  let σ : w584766 := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), w627720 w605702 hu⟩
  have hl : w243668.w077896 σ lam := ⟨w605702, hu.imp fun c hc => hc.mono fun J w513829 =>
    (show (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J)) by
      nlinarith [mul_le_mul_of_nonneg_left w513829 (Nat.cast_nonneg (lam J) : (0 : ℝ) ≤ lam J)])⟩
  obtain ⟨w287700⟩ := (w243668.v956908 d σ).w719132
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ : ∃ (N : Type) (_ : w694147 N), Nonempty (w694147.v821677 σ.𝒰 (fun _ => A.M.Sub Unit) N) :=
    w694147.w544664 σ.𝒰 _ 1 fun _ => A.mass.le
  obtain ⟨a, ha⟩ := w243668.w677320 w287700
  obtain ⟨mv, w495259⟩ := a.w475469
  have w043798 : ∀ (g : ℕ → w354531 v642603) (c : ℕ) (y : ℕ → A.M.F), A.w493815 lam c y → ∀ n,
      (w243668.v485645 w287700 𝔘).v885041 (w243668.v500975 𝔘 lam fun J => A.tow058570.v481252 (g J) (y J)) =
          a.w640331 g ((w243668.v485645 w287700 𝔘).v885041 (w243668.v500975 𝔘 lam y)) ∧
        (w243668.v485645 w287700 𝔘).b (w243668.v500975 𝔘 lam fun J => A.tow058570.v481252 (g J) (y J)) (a.w640331 g n) =
          (w243668.v485645 w287700 𝔘).b (w243668.v500975 𝔘 lam y) n := by
    intro g c y hy n
    obtain ⟨γ₀, γ, w394419, w424931, -, hnb⟩ := w243668.w139809 w287700 𝔘 a ha g
    have e : w243668.v500975 𝔘 lam (fun J => A.tow058570.v481252 (g J) (y J)) = γ (w243668.v500975 𝔘 lam y) := by
      ext β
      rw [w243668.w705082 𝔘 hl hy g w394419 β, w424931]
    rw [e]
    exact hnb _ n
  exact ⟨{
    𝔏 := 𝔏
    v := w243668.v485645 w287700 𝔘
    cls := w243668.v500975 𝔘 lam
    mv := mv
    w430380 := fun g n hn => (congrArg (· ∈ (w243668.v485645 w287700 𝔘).B) (w495259 g n)).mpr (w243668.w260082 w287700 a ha g hn)
    w016508 := fun g n => (congrArg (w243668.v485645 w287700 𝔘).w907786 (w495259 g n)).trans (a.w907786 g n.pt.2)
    w408598 := fun g => (w495259 g _).trans (a.w823544 g)
    w814368 := fun _ _ _ hy hz => w243668.w814368 𝔘 hl hy hz
    w597634 := fun _ _ hy => w243668.w597634 𝔘 hl hy
    w815810 := fun _ _ _ hy hz => w243668.w815810 𝔘 hl hy hz
    w723690 := fun _ _ _ ξ hy hz => w243668.w723690 𝔘 hl hy hz ξ
    w275783 := fun c y g hy => (w043798 g c y hy v887503.o).1.trans (w495259 g _).symm
    w115964 := fun c y g n hy => (congrArg ((w243668.v485645 w287700 𝔘).b _) (w495259 g n)).trans (w043798 g c y hy n).2
    w348966 := fun _ _ _ _ _ x _ h hx => by
      have hx' : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 _) :=
        hx.congr' (hl.v915263.mono fun J w513829 => (mul_div_mul_left _ _ (Nat.cast_ne_zero.2 w513829)).symm)
      refine (w243668.w639285 w287700 𝔘 hl h hx').congr fun J => ?_
      exact (show _ / (_ * (_ * _)) = _ by ring)
    w677065 := fun _ _ _ κ hy hz h n hn h0 =>
      w243668.w023735 w287700 𝔘 hl hy hz (h.mono fun J w513829 => w513829.trans_eq (by change _ = κ * (_ * (_ * _)); ring)) n hn h0 }⟩

end v622112
end w357961
