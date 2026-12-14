module
public import P.M47776
public import P.M15952
import P.M85837

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w560388
open _root_.w357961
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
  unfold w741632; split_ifs <;> rfl
theorem w138567 (h : w080701.w478944 p η l) (L : w057328 D η l) (j : ℕ)
    {X Y : w131897 → ZMod (p ^ (j + 1))}
    (hE : w369767 (v908891 X Y)) :
    let x := w583508.mul (lo η l).toNNReal (L.G (j + 1))
    let y := w583508.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    v090231 p (w592841 p) (w027680 x y X Y) = v090231 p (w592841 p) (w646496 x y X Y) ∧
      ∀ s : ZMod p, dist (w926984 p (w592841 p) (w027680 x y X Y) (v343061 p s)) (w910430 x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * v489123 η := by
  intro x y
  obtain ⟨O, w417284, -⟩ := L.step j
  have hG := L.good j
  have hq := w417284.smul h hG (lo η l).toNNReal
  rw [mul_one] at hq
  have hP := w352282.w988908 (1 : w234091 p j) zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := w369767.w058781 hP hE
  have hy (E) (w745764 : w369767 E) :
      σ • ((lo η l).toNNReal • (L.G j).up (j + 1) E) = y (w205776 σ E) := by
    rw [smul_comm, w159237.w012529 h hG σ E w745764]
  have uS (s) := (w418397 (p := p) hP s).1
  have uXY : w369767 fun ω => v819237.w417174 p j ω + v819237.w679729 p j ω := (hP.w153800 id).v206528
  refine ⟨v819237.w596084 fun s hs => ?_, fun s => ?_⟩
  on_goal 2 =>
    have := v819237.w132242 h hG hq s
    dsimp only at this
    rw [← _root_.dist_smul σ] at this
  on_goal 1 =>
    obtain ⟨a1, a2⟩ := v819237.w500985 h hG hq (Or.inl hs)
    obtain ⟨w747348, w583709⟩ := v819237.w469351 h hG hq (Or.inl hs)
    have := congrArg (σ • ·) (O.w208921 h hG a1 w747348 (a2.trans w583709.symm))
  all_goals
    simp only [v819237.w901481, w327369, w497732, w159237.w181664, w501155, hq.w228972.eqv σ _ hP.v206528,
      hq.w228972.eqv σ _ hP.snd, hy _ hP.snd, hq.w228972.eqv σ _ uXY, hq.w228972.eqv σ _ (uS _).v206528,
      hy _ (uS _).snd] at this
    exact this
end w357961.w534253.w357961.w560388
