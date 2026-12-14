module

public import P.M04735
public import P.M42384
public import P.M26028
public import P.M75561
public import P.M99299
public import P.M77331
public import P.M50779
public import P.M54162
public import P.M69789
public import P.M72865
public import P.M82686

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492

variable {A : v746865} (P : Nat.Primes)

def w682873 (𝔟 : w657597 A.M) : w889322 (A.res P).M := fun e => A.red P (𝔟.b e)

theorem w458811 (𝔟 : w657597 A.M) : (w682873 P 𝔟).v813164 := by
  intro α β e
  have hcast : ∀ (R : Type) [CommRing R] (a b : ℤ), w837720 R (w271316 a b e) = w271316 (a : R) (b : R) e := by
    intro R _ a b
    ext i j
    simp only [w837720, Matrix.map_apply, w271316]
    split_ifs <;> simp
  have key : ∀ a b : ℤ,
      (A.red P (𝔟.b e)).map (w271316 (a : w637941 P) (b : w637941 P) e) ≤ A.red P (𝔟.b (e + 1)) := by
    intro a b
    have h1 := (A.w738573 P (w271316 a b e) (𝔟.b e)).1
    rw [hcast] at h1
    refine h1.trans ((A.red P).monotone ?_)
    rw [hcast]
    exact 𝔟.sat.mul _ _ e
  have hsplit : w271316 α β e = α • w271316 (1 : w637941 P) 0 e + β • w271316 (0 : w637941 P) 1 e := by
    ext i j
    simp only [w271316, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  show (A.red P (𝔟.b e)).map (w271316 α β e) ≤ A.red P (𝔟.b (e + 1))
  rw [hsplit]
  refine (w645948.v047842 _ _ _).trans (sup_le ?_ ?_)
  · refine (v747052.Sub.w605169 _ _ _).trans ?_
    simpa using key 1 0
  · refine (v747052.Sub.w605169 _ _ _).trans ?_
    simpa using key 0 1

def w692982 (𝔟 : w657597 A.M) : w657597 (A.res P).M := w657597.gen (w682873 P 𝔟) (w458811 P 𝔟)

theorem w830346 {K : Type} [Field K] {M : w322504.{0} K} {a : w889322 M} (h : a.v813164) {ρ : ℝ}
    (hlg : ∀ e : ℕ, w322504.w553964 (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    w322504.w553964 (M := M) ((a e).map (w781849 p e)) ≤ ρ := by
  set L := w322504.w553964 (M := M) ((a e).map (w781849 p e))
  have step : ∀ j : ℕ, w322504.w553964 (a (e + j)) + L ≤ w322504.w553964 (a (e + j + 1)) := by
    intro j
    have h1 := w151658.w607057 (M := M) hp (a (e + j + 1))
    have h2 : a (e + j) ≤ (a (e + j + 1)).v663963 (w271316 p.2 (-p.1) (e + j)) :=
      v747052.Sub.w122697.1 (h _ _ _)
    have h3 : (a e).map (w781849 p e) ≤ (a (e + j + 1)).map (w781849 p (e + j + 1)) :=
      w151658.w259485 h hp (by omega)
    have h4 := w322504.w168669 h2
    have h5 := w322504.w168669 h3
    linarith
  have ind : ∀ j : ℕ, j * L + w322504.w553964 (a e) ≤ w322504.w553964 (a (e + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := step j
      have h' : w322504.w553964 (a (e + (j + 1))) = w322504.w553964 (a (e + j + 1)) := rfl
      push_cast
      linarith
  have hj : ∀ j : ℕ, (j : ℝ) * L ≤ (e + j) * ρ := by
    intro j
    have := ind j
    have := hlg (e + j)
    have := w322504.w847496 (a e)
    push_cast at *
    linarith
  by_contra hc
  push_neg at hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hpos : 0 < L - ρ := by linarith
  have := hj j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

theorem w516638 {𝔟 : w657597 A.M} (h : 𝔟.w015542) :
    (w692982 P 𝔟).w015542 ∧ (w692982 P 𝔟).v857391 = 𝔟.v857391 ∧ (w692982 P 𝔟).v201174 ≤ 𝔟.v201174 ∧
      ∀ e, w682873 P 𝔟 e ≤ (w692982 P 𝔟).b e := by
  have h0 : w322504.w553964 (𝔟.b 0) = 0 := w151658.w207618 _
  have hle : ∀ e : ℕ, w322504.w553964 (w682873 P 𝔟 e) ≤ e * 𝔟.v857391 := by
    intro e
    have := 𝔟.w934474 (Nat.zero_le e)
    simp only [w682873, A.w884336]
    simp only [Nat.cast_zero, zero_mul, h0] at this
    linarith
  have w000881 : ∀ s e, w322504.w553964 (M := (A.res P).M) ((w682873 P 𝔟 e).map (w781849 (v749107 s) e)) ≤ 𝔟.v857391 :=
    fun s e => w830346 (w458811 P 𝔟) hle (w420380 s) e
  have hlg : ∀ e : ℕ, e * 𝔟.v857391 - 𝔟.v201174 ≤ w322504.w553964 (w682873 P 𝔟 e) := by
    intro e
    simp only [w682873, A.w884336]
    have := le_ciSup h e
    unfold w657597.v201174
    linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := w657597.w602428 (w458811 P 𝔟) 𝔟.v857391 𝔟.v201174 w000881 hlg
  exact ⟨h1, h2, h3, h4⟩

theorem w098200 {𝔟 w359321 : w657597 A.M} (h : 𝔟 ≤ w359321) : w692982 P 𝔟 ≤ w692982 P w359321 := by
  rw [w657597.v186788]
  intro e
  show (w682873 P 𝔟).w002886 e ≤ (w682873 P w359321).w002886 e
  rw [w151658.w540107, w151658.w540107]
  refine iSup_mono fun x => ?_
  exact v747052.Sub.v698166 _ ((A.red P).monotone (w657597.v186788.1 h _))

theorem w660988 (p : w637941 P × w637941 P) : Monotone fun 𝔟 : w657597 A.M => (w692982 P 𝔟).v892529 p :=
  fun _ _ h => w657597.v422210 (w098200 P h) p

theorem w337766 {p : w637941 P × w637941 P} (hp : p ≠ 0) :
    (w692982 P (w657597.const (⊤ : A.M.Sub Unit))).v892529 p = ⊤ := by
  obtain ⟨-, hrk, -, -⟩ := w516638 P (w657597.w079396 (⊤ : A.M.Sub Unit)).1
  apply w042289.w260732 le_top
  rw [(w692982 P _).w453610 hp, hrk, w657597.w729159, ← A.w884336 P (⊤ : A.M.Sub Unit), v746865.w771813]

theorem w758268 (p : w637941 P × w637941 P) : (w692982 P (w657597.const (⊥ : A.M.Sub Unit))).v892529 p = ⊥ := by
  obtain ⟨-, hrk, -, -⟩ := w516638 P (w657597.w079396 (⊥ : A.M.Sub Unit)).1
  rw [w657597.w729159, w322504.w629957] at hrk
  have hb : ∀ e, (w692982 P (w657597.const (⊥ : A.M.Sub Unit))).b e = ⊥ := by
    intro e
    have := (w692982 P (w657597.const (⊥ : A.M.Sub Unit))).w934474 (Nat.zero_le e)
    have h0 := w151658.w207618 (M := (A.res P).M) ((w692982 P (w657597.const (⊥ : A.M.Sub Unit))).b 0)
    simp only [Nat.cast_zero, zero_mul, h0, hrk, mul_zero] at this
    exact (w042289.w260732 bot_le (by rw [w322504.w629957]; linarith)).symm
  simp [w657597.v892529, hb]

open Classical in
def w520393 (c : w569116 A.M) (p : w637941 P × w637941 P) : (A.res P).M.F :=
  if hp : p ≠ 0 then (c.w566989 _ (w660988 P p) (w337766 P hp) (w758268 P p)).w392085 else 0

theorem w243467 (c : w569116 A.M) {p : w637941 P × w637941 P} (hp : p ≠ 0) (a : ℝ) :
    (w520393 P c p).step a = (w692982 P (c.step a)).v892529 p := by
  simp [w520393, hp]

theorem w426737 (c : w569116 A.M) {p : w637941 P × w637941 P} (hp : p ≠ 0) {p' : ℚ × ℚ} (hp' : p' ≠ 0) :
    (w520393 P c p).v008408 = (c.v892529 p').v008408 := by
  apply w117733
  intro a
  rw [w243467 P c hp a, w322504.w230914, w322504.w230914, (w692982 P _).w453610 hp,
    (w516638 P (c.deg a)).2.1, show (c.v892529 p').step a = (c.step a).v892529 p' from w023178.w120855 _ a,
    (c.step a).w453610 hp']

end w883580
