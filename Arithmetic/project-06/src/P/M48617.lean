module

public import P.M12603
public import P.M26719
import P.M36795

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w502244
open w903466 w894829
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n : ℕ}

def w229237 (x y : w583508 W n) : Prop :=
  ∀ L L', w369767 (v908891 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem w926828 {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) (s : ℤ) : w369767 (v908891 (v642264 E₁ E₂ s) E₂) := by
  obtain ⟨u₁, w188269, ind⟩ := w250976.1 hE
  obtain ⟨v, w545244⟩ := shift u₁ ind fun c => (s : ZMod (p ^ n)) * c
  exact w250976.2 ⟨v, w188269, w545244⟩

variable {x y z : w583508 W n}
theorem w229237.smul (h : w229237 x y) (c : ℝ≥0) : w229237 (w583508.mul c x) (w583508.mul c y) := fun L L' hL => by
  rw [← w658576, ← w658576, h L L' hL]

theorem w229237.w669449 (h : w229237 x y) {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) {s s' : ℤ}
    (hs : (p : ℤ) ∣ s - s') : x (v642264 E₁ E₂ s) ⊞₂ y E₂ = x (v642264 E₁ E₂ s') ⊞₂ y E₂ := by
  have step : ∀ t : ℤ, x (v642264 E₁ E₂ (t + p)) ⊞₂ y E₂ = x (v642264 E₁ E₂ t) ⊞₂ y E₂ := fun t => by
    rw [← h _ _ (w926828 hE t)]
    refine congrArg (x · ⊞₂ y E₂) (funext fun ω => ?_)
    simp only [v642264]
    push_cast
    ring
  obtain ⟨m, hm⟩ := hs
  obtain rfl : s = s' + p * m := by rw [← hm]; ring
  clear hm
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, ← add_assoc, step, ih]
  | pred m ih => rw [← ih, ← step, mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel]

abbrev v272779 (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem w229237.w372104 (h : w229237 x y) {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) (s : ℤ) :
    w501155 x y E₁ E₂ (v272779 p s) = x (v642264 E₁ E₂ s) ⊞₂ y E₂ := by
  have line : w339665 E₁ E₂ (v272779 p s) = v642264 E₁ E₂ ((s : ZMod p).val : ℤ) := funext fun ω => by
    simp only [v642264, w339665, Int.cast_natCast]
  refine (congrArg (x · ⊞₂ y E₂) line).trans (h.w669449 hE ?_)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

theorem w229237.trans [W.IsDense] (h : w229237 x y) (hx : Eqv x) (hy : w762319 y) (hz : Eqv z) (h' : Le y z) :
    w229237 x z := by
  intro L L' hL
  obtain ⟨u, u', ind⟩ := w250976.1 hL
  have w001209 := fun A : w131897 → ZMod (p ^ n) => (hz.v062926 u').mono (w240671 A L')
  have w785037 : ∀ {A D}, v810589 A D L' →
      y D ⊞₂ (x (fun ω => A ω + p * D ω) ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.left fun c => p * c.1
    have n := hy.w252960 D t.w947007
    have w971534 := hy.eqv.v062926 t.w947007
    rw [(w408906 t.w638548 n w971534 ((hx.v062926 t.w368121).mono (w918754 A L')) (w001209 A)).2,
      (w408906 t'.w638548 n w971534 ((hx.v062926 t'.w368121).mono (w918754 _ L')) (w001209 _)).2, w661912 (y D),
      w661912 (y D), h A D t.w405995]
  have move₂ : ∀ {A D}, v810589 A D L' →
      y (fun ω => D ω + L' ω) ⊞₂ (x A ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.right fun c => c
    have fx := (hx.v062926 t.w368121).mono (w918754 A L')
    rw [w661912 (x A), (w408906 t.w638548 (hy.w252960 D t.w947007) (hy.eqv.v062926 t.w947007) (w001209 A) fx).2,
      (w408906 t'.w638548 (hy.w252960 _ t'.w947007) (hy.eqv.v062926 t'.w947007) (w001209 A) fx).2,
      h' D L' (w250976.2 ⟨t.w947007, u', t.w160686⟩)]
  obtain ⟨D, t⟩ := w445927 u ind
  have t₁ := t.left fun c => p * c.2
  have sum : (fun ω => L ω + p * L' ω + p * D ω) = fun ω => L ω + p * (D ω + L' ω) := funext fun _ => by ring
  have comm : y D ⊞₂ (x (fun ω => L ω + p * L' ω) ⊞₂ z L') = y D ⊞₂ (x L ⊞₂ z L') := by
    rw [← w785037 t₁, ← move₂ (t₁.left fun c => p * c.1), sum, w785037 (t.right fun c => c), move₂ t]
  have f₁ : v050344 (v908891 L L') (x fun ω => L ω + p * L' ω) :=
    (hx.v062926 t₁.w368121).mono (w733382 (fun c : ZMod (p ^ n) × ZMod (p ^ n) => c.1 + p * c.2) (v908891 L L'))
  rw [← dist_eq_zero, ← (w408906 t.w638548 (hy.w252960 D t.w947007) (hy.eqv.v062926 t.w947007)
    ((w140289 _).1.box _ f₁ _ (w001209 L)) ((w140289 _).1.box _ ((hx.v062926 u).mono (w918754 L L')) _ (w001209 L))).1,
    comm, dist_self]

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def v259673 (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun i => v272779 p (c i)

theorem w224038 (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => v272779 p (c i) := fun _ _ e => hc (OnePoint.coe_injective e)

theorem w612760 (hc : Function.Injective fun i => (c i : ZMod p)) : (v259673 p c).card = k := by
  classical
  rw [v259673, Finset.card_image_of_injective _ (w224038 hc), Finset.card_univ, Fintype.card_fin]

theorem w607395 (s : ℤ) : v343061 (K := w702044 p) p (v272779 p s) = ((s : w702044 p) : OnePoint (w702044 p)) :=
  congrArg OnePoint.some (map_intCast (algebraMap (ZMod p) (w702044 p)) s)

theorem w024930 {M : w322504.{0} (w702044 p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (v272779 p (c i)) = z i) (s : ℤ) : w512847 p c z s = v812354 p (v259673 p c) w (v272779 p s) := by
  classical
  have image : (v259673 p c).map (v343061 (K := w702044 p) p) =
      Finset.univ.image fun i => ((c i : w702044 p) : OnePoint (w702044 p)) := by
    ext v
    simp [v259673, w607395]
  rw [w512847, v812354, w607395]
  refine (w771558 p _ _ _ _ fun v w573381 => ?_).trans (congrArg (w926984 p · _ _) (by convert image.symm))
  have ex : ∃ i, ((c i : w702044 p) : OnePoint (w702044 p)) = v := by simpa using w573381
  rw [dite_eq_left ex, ← h]
  conv_rhs => rw [← ex.choose_spec, ← w607395, Function.leftInverse_invFun (v343061 p).injective]

theorem w595728 (hp : 7 ≤ p) : Function.Injective fun v => (((w074350 v : ℕ) : ℤ) : ZMod p) := fun v v' e => by
  have lt : ∀ v, w074350 v < p := fun v => by fin_cases v <;> simp [w074350] <;> omega
  have val := congrArg ZMod.val e
  simp only [Int.cast_natCast, ZMod.val_cast_of_lt (lt _)] at val
  revert val
  fin_cases v <;> fin_cases v' <;> simp [w074350]

theorem w161903 : v259673 p (fun v => (w074350 v : ℤ)) = w070878 p := by
  ext v
  simp [v259673, w070878, w074350, Fin.exists_fin_succ, v272779]

end w357961.w080701.w502244
