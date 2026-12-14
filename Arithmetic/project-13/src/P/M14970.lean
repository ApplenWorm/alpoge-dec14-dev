import P.M60356

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

def w268939 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) [W.IsDense] (D : v873289 W)
    (S : w911996 D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
    S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) l) =
        S.co (w868153 U) lam (m + 1) (w357546 ι (v663444 l : w617383 p m)) ⊞₂ lam • w080701.w457746 W {w573943 p m ι l} ∧
      w080701.w964890 {w573943 p m ι l} (S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) l))

def w010852 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (n : ℕ)
    (ζ : w745122 W n)
  (ξ : w672285 W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (l : A)
  (N : w816164 W.M) (h : w354531),
    w369767 (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => w205776 h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (v608917 p)) a, w012146 w →
      h • ξ Z w a = ξ (fun α => w205776 h (Z α)) w a) →
    w849707 ζ ξ Z l N → w849707 ζ ξ (fun α => w205776 h (Z α)) l (w816164.map (W.w610832 h) N)

end w439130.w906888.w565755

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

private theorem w577010 {p : ℕ} [Fact p.Prime] [NeZero p] {A σ : Type}
    [DecidableEq A] (l : A)
    (t : (w702044 p)ˣ) {w : Matrix σ A (v608917 p)} (hw : w012146 w) : w012146 (w419834 l t w) := by
  let f : (A → w702044 p) →ₗ[w702044 p] (A → w702044 p) :=
    { toFun := fun v k => if k = l then (t : w702044 p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have w568829 := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using w568829
    · simpa [f, hk] using w568829
  have w581994 : (fun α k => (w419834 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, w419834, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, w419834, hk]
  unfold w012146
  rw [w581994]
  exact hw.map' f ker

private theorem w082231 {p : ℕ} [Fact p.Prime] [NeZero p] (W : w630197 p) (h : w354531)
    (N : w816164 W.M) (D : ℕ)
    (t : (w702044 p)ˣ) {x y : W.M.F} {c : ℝ} (hxy : w623087 (w287216 (N.tor p D t) • x) y c) :
    w623087 (w287216 ((w816164.map (W.w610832 h) N).tor p D t) • (h • x)) (h • y) c := by
  have hk : w322504.w289513 (W.act.hom h) := W.w610832 h
  change w623087 (w287216 ((w816164.map hk N).tor p D t) • w169362 hk x) (w169362 hk y) c
  rw [← w816164.w383202 N hk, ← w166058 hk, w088271 hk]
  exact hxy

theorem w181402 : w010852 := by
  intro p _ _ W n ζ ξ A _ _ Z l N h _ hζ hξ ⟨w990904, tor⟩
  refine ⟨fun a => ?_, fun w a t hw => ?_⟩
  · have hk : w322504.w289513 (W.act.hom h) := W.w610832 h
    show (w816164.map hk N).w746031 (ζ (fun α => w205776 h (Z α)) a)
    rw [← hζ a]
    exact w322504.w391645 _ (hk Unit) N.w224517 (w990904 a)
  · obtain ⟨c, hc⟩ := tor w a t hw
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have w043798 := w082231 W h N D (w717125 D t) hD
    rw [hξ w a hw, hξ (w419834 l t w) a (w577010 l t hw)] at w043798
    exact w043798

end w439130.w906888.w565755

end

end
