module
public import P.M22600
public import P.M18918
import P.M53076

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section
open scoped NNReal
noncomputable section
namespace w357961.w534253.w357961.w560388
open _root_.w357961
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

structure w911996 (D : v873289 W) where
  Z : (ℝ → ℝ≥0) → ∀ j, w583508 W j
  w868376 : 7 ≤ p
  zero : ∀ γ E, w727035 p γ → w369767 E → Z γ 0 E = 0
  w228972 : ∀ γ j, w727035 p γ → w762319 (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, w727035 p γ → w369767 E → Z γ j (fun ω => β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), w727035 p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    w695525.w681938 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  w305471 : ∀ γ j E, w727035 p γ → w369767 E → w623087 (w532075 W j E) (Z γ j E) (w901719 D j (fun _ => γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, w727035 p γ → w727035 p γ' → j ≤ n → j' ≤ n → w369767 E →
    w530770 ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * w025060 p γ γ'
  mass : ∀ γ j E, w727035 p γ → w369767 E → w530770 (w851296 W E) (Z γ j E) = j * w254600 p γ
  link : ∀ η l, w080701.w478944 p η l → w247121 η l ⊆ v383305 p → ∀ (L : w057328 D η l) j E, w369767 E →
    Z (w609296 η l) j E = L.G j E

abbrev w911996.G {D : v873289 W} (S : w911996 D) (γ : ℝ → ℝ≥0) (n j : ℕ) : w583508 W n := (S.Z γ j).up n

variable [W.IsDense] {D : v873289 W}

theorem w187355 (D : v873289 W) (hp : 7 ≤ p) : Nonempty (w911996 D) := by
  classical
  let A : ∀ γ, w727035 p γ → w558297.v039339 D γ := fun γ h => (w558297.w996550 D hp h).some
  exact ⟨{
    Z := fun γ j => if h : w727035 p γ then (A γ h).Z j else fun _ => 0
    w868376 := hp
    zero := fun γ E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).v665726 hE
    w228972 := fun γ j h => by simp only [h, ↓reduceDIte]; exact (A γ h).w228972 j
    unit := fun γ j β E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).v791575 β hE
    sh := fun γ n j j' i h hj hj' hi => by
      simp only [h, ↓reduceDIte]; exact (A γ h).v156606 i hj hj' hi
    w305471 := fun γ j E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).w305471 hE
    gram := fun γ γ' n j j' E h h' hj hj' hE => by
      simp only [h, h', ↓reduceDIte]; exact (A γ h).v376252 (A γ' h') hj hj' hE
    mass := fun γ j E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).v296260 hE
    link := fun η l hP hI L j E hE => by
      simp only [w516697 hI, ↓reduceDIte]
      exact (A _ (w516697 hI)).w900137 (w558297.w458795 hP hI L) hE }⟩

end w357961.w534253.w357961.w560388
