module
public import P.M30832
public import P.M26719
import P.M68175

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} [W.IsDense] {η l : ℝ}

def w027680 {n : ℕ} (x y : w583508 W n) (X Y : w131897 → ZMod (p ^ n)) : OnePoint (w702044 p) → W.M.F :=
  w741632 (x X) (x (fun ω => X ω + Y ω) ⊞₂ y Y) (x Y)
def w646496 {n : ℕ} (x y : w583508 W n) (X Y : w131897 → ZMod (p ^ n)) : OnePoint (w702044 p) → W.M.F :=
  w741632 (x X ⊞₂ y Y) (x fun ω => X ω + Y ω) (x Y)
def w910430 {n : ℕ} (x y : w583508 W n) (X Y : w131897 → ZMod (p ^ n)) (s : ZMod p) : W.M.F :=
  (x X ⊞₂ x Y) ⊞₂ (x (fun ω => X ω + (s.val : ZMod (p ^ n)) * Y ω) ⊞₂ y Y)

omit [W.IsDense] in
private theorem w327369 (σ : w328301) (a b c : W.M.F) (v : OnePoint (w702044 p)) :
    σ • w741632 a b c v = w741632 (σ • a) (σ • b) (σ • c) v := by
  unfold w741632
  split_ifs <;> rfl

theorem w138567 (h : w080701.w478944 p η l) (L : w057328 D η l) (j : ℕ) {X Y : w131897 → ZMod (p ^ (j + 1))}
    (hE : w369767 (v908891 X Y)) :
    let x := w583508.mul (lo η l).toNNReal (L.G (j + 1))
    let y := w583508.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    v090231 p (w592841 p) (w027680 x y X Y) = v090231 p (w592841 p) (w646496 x y X Y) ∧
      ∀ s : ZMod p, dist (w926984 p (w592841 p) (w027680 x y X Y) (v343061 p s)) (w910430 x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * v489123 η := by
  intro x y
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hx : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • w609296 η l) x := by
    simpa using hG'.smul h hG (lo η l).toNNReal
  have ex := hx.w228972.eqv
  have w445233 : Eqv y := (O.w099306 h hG _).w228972.eqv
  obtain ⟨σ, w417174, w679729⟩ := w159237.w855205 hE
  have sum : ∀ c : ZMod (p ^ (j + 1)), σ • x (fun ω => X ω + c * Y ω) =
      x fun ω => v819237.w417174 p j ω + c * v819237.w679729 p j ω := fun c => by
    rw [ex σ _ (hE.w153800 (c * ·)).v206528, v819237.w417174, v819237.w679729, ← w417174, ← w679729]
    rfl
  have w507133 := sum 1
  simp only [one_mul] at w507133
  refine ⟨v819237.w596084 fun s hs => MulAction.injective σ ?_, fun s => ?_⟩
  · obtain ⟨w817848, w831888⟩ := v819237.w500985 h hG hx (.inl hs)
    obtain ⟨w108594, w407292⟩ := v819237.w469351 h hG hx (.inl hs)
    simp only [v819237.w901481, w027680, w646496, w327369, w497732, ex σ _ hE.v206528, ex σ _ hE.snd, w445233 σ _ hE.snd, w507133, w417174, w679729]
    exact O.w208921 h hG w817848 w108594 (w831888.trans w407292.symm)
  · rw [← dist_smul σ]
    simp only [v819237.w901481, w027680, w910430, w327369, w497732, ex σ _ hE.v206528, ex σ _ hE.snd, w445233 σ _ hE.snd, w507133, sum, w417174, w679729]
    exact v819237.w132242 h hG hx s

end w357961.w560388
