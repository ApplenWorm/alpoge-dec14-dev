module
public import P.M14186
public import P.M23717
import P.M86633
import P.M56548
import P.M52599

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p m : ℕ} [Fact p.Prime]

theorem w199202.w709763 {M : w322504.{0} (w702044 p)} {κ : ℝ} {ζ : w943200 p m → M.F} (h : w199202 m κ ζ) (g : w234091 p m) :
    w225675 (v090231 p (w592841 p) (w741632 (ζ (.span _ {w080701.v099498 g 0})) (ζ (w788448 g 1)) (ζ (.span _ {w080701.v099498 g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    w225675 (v090231 p (w592841 p) (w741632 (ζ (w788448 g 0)) (ζ (.span _ {w080701.v099498 g 0 + w080701.v099498 g 1})) (ζ (.span _ {w080701.v099498 g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    ∀ s, w225675 (ζ (.span _ {w080701.v099498 g 0, w080701.v099498 g 1}) ⊞₂ ζ (w788448 g s)) ^ 2 = (8 * m + 5) * κ :=
  ⟨w265864.w630698 g h, w265864.w587979 g h, w265864.w578028 g h⟩

variable {W : w630197 p} {D : v873289 W} [W.IsDense] (S : w911996 D) {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ v383305 p)
include hU hI

theorem w911996.w594901 {X Y : w131897 → ZMod (p ^ (m + 1))} (hE : w369767 (v908891 X Y)) (s : ZMod p) :
    let x := S.G (w868153 U) (m + 1) (m + 1)
    let y := S.G (w868153 U) (m + 1) m
    let h := v090231 p (w592841 p) (w027680 x y X Y)
    let h' := v090231 p (w592841 p) (w646496 x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = v767560.mid h h' →
      (8 * m + 5) * w025060 p (w868153 U) (w868153 U) ≤ w530770 (w904492.w628217.v892529 ξ (v343061 p s)) (w910430 x y X Y s) := by
  intro x y h h' ξ hξ
  refine w265864.w239418 hE S s hU hI fun η l par sub => ?_
  obtain ⟨first, second⟩ := w265864.w650371 S hE ((w516697 (sub.trans hI)).smul _) (w018765 hU.measurableSet hI)
    (w265864.w722576 sub)
  rw [← (w265864.w072178 hE S par (sub.trans hI)).1] at second
  rcases hξ with rfl | rfl | rfl
  exacts [first, second, w265864.w839061 first second]

omit hU hI in
private theorem w911996.w553759 {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {a : w617383 p m} (ha : w820074 a) :
    S.w966821 γ lam ι (.span _ {a}) = S.G γ (m + 1) (m + 1) (w357546 ι a) := by
  rw [← w103036, S.w530185 (w616680 _ _), S.w930692 hγ ha le_rfl]

omit hU hI in
private theorem w911996.w865744 {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : w234091 p m) {j : ℕ}
    (hj : j ≤ m + 1) : S.w966821 γ lam ι (v930599 g ![m + 1, j]) =
      S.G γ (m + 1) (m + 1) (w357546 ι (w080701.v099498 g 0)) ⊞₂ S.G γ (m + 1) j (w357546 ι (w080701.v099498 g 1)) := by
  rw [S.w530185 (w656289 _ _), S.w561859 hγ (Fin.forall_fin_two.2 ⟨le_rfl, hj⟩), w911996.w595411, w441121]
  rfl

omit hU hI in
private theorem w911996.w298167 {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : w234091 p m)
    (s : ZMod (p ^ (m + 1))) :
    S.w966821 γ lam ι (w788448 g s) = S.G γ (m + 1) (m + 1) (fun ω => w357546 ι (w080701.v099498 g 0) ω + s * w357546 ι (w080701.v099498 g 1) ω) ⊞₂
      S.G γ (m + 1) m (w357546 ι (w080701.v099498 g 1)) ∧
    S.w966821 γ lam ι (.span _ {w080701.v099498 g 0 + s • w080701.v099498 g 1}) =
      S.G γ (m + 1) (m + 1) fun ω => w357546 ι (w080701.v099498 g 0) ω + s * w357546 ι (w080701.v099498 g 1) ω := by
  obtain ⟨g', e₀, e, diag⟩ := w849368 g s
  have form : w357546 ι (w080701.v099498 g 0 + s • w080701.v099498 g 1) = fun ω => w357546 ι (w080701.v099498 g 0) ω + s * w357546 ι (w080701.v099498 g 1) ω := by
    rw [w357546, w964112, w246463]
  exact ⟨by rw [diag, S.w865744 hγ lam ι g' m.le_succ, e₀, e 1 one_ne_zero, form],
    by rw [S.w553759 hγ lam ι ⟨g', e₀⟩, form]⟩

theorem w911996.v929462 {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : v364617 p (w868153 U) lam) (g : w234091 p m) :
    let ζ := S.w966821 (m := m) (w868153 U) lam ι
    v090231 p (w592841 p) (w741632 (ζ (.span _ {w080701.v099498 g 0})) (ζ (w788448 g 1)) (ζ (.span _ {w080701.v099498 g 1}))) =
      v090231 p (w592841 p) (w741632 (ζ (w788448 g 0)) (ζ (.span _ {w080701.v099498 g 0 + w080701.v099498 g 1})) (ζ (.span _ {w080701.v099498 g 1}))) ∧
    ∀ s : ZMod p,
      w926984 p (w592841 p) (w741632 (ζ (.span _ {w080701.v099498 g 0})) (ζ (w788448 g 1)) (ζ (.span _ {w080701.v099498 g 1}))) (v343061 p s) =
        ζ (.span _ {w080701.v099498 g 0, w080701.v099498 g 1}) ⊞₂ ζ (w788448 g s.val) := by
  intro ζ
  obtain ⟨first, second, norm⟩ := (S.w370950 (m := m) (ι := ι) ok).w709763 g
  have hE : w369767 (v908891 (w357546 ι (w080701.v099498 g 0)) (w357546 ι (w080701.v099498 g 1))) :=
    (w536483 g 2).comp (w546029 (finTwoArrowEquiv _))
  have test := S.w594901 hU hI hE
  have one := S.w298167 ok.pf lam ι g 1
  have zero := (S.w298167 ok.pf lam ι g 0).1
  simp only [one_mul, one_smul] at one
  simp only [zero_mul, add_zero] at zero
  have eA : w741632 (ζ (.span _ {w080701.v099498 g 0})) (ζ (w788448 g 1)) (ζ (.span _ {w080701.v099498 g 1})) =
      w265864.w470140 S (w868153 U) (w357546 ι (w080701.v099498 g 0)) (w357546 ι (w080701.v099498 g 1)) := by
    simp only [ζ, S.w553759 ok.pf lam ι (w601781 g _), one.1, w265864.w470140, w027680]
  have eB : w741632 (ζ (w788448 g 0)) (ζ (.span _ {w080701.v099498 g 0 + w080701.v099498 g 1})) (ζ (.span _ {w080701.v099498 g 1})) =
      w265864.w332852 S (w868153 U) (w357546 ι (w080701.v099498 g 0)) (w357546 ι (w080701.v099498 g 1)) := by
    simp only [ζ, S.w553759 ok.pf lam ι (w601781 g _), one.2, zero, w265864.w332852, w646496]
  have w951878 : ∀ s : ZMod p, ζ (.span _ {w080701.v099498 g 0, w080701.v099498 g 1}) ⊞₂ ζ (w788448 g s.val) =
      w265864.w704305 S (w868153 U) (w357546 ι (w080701.v099498 g 0)) (w357546 ι (w080701.v099498 g 1)) s := fun s => by
    simp only [ζ, w623541, S.w865744 ok.pf lam ι g le_rfl, (S.w298167 ok.pf lam ι g _).1, w265864.w704305, w910430]
  rw [eA] at first ⊢
  rw [eB] at second ⊢
  have fib : ∀ {ξ : w250134 p W.M} (s : ZMod p), w225675 ξ ^ 2 ≤ (8 * m + 5) * w025060 p (w868153 U) (w868153 U) →
      (8 * m + 5) * w025060 p (w868153 U) (w868153 U) ≤
        w530770 (ξ.v892529 (v343061 p s)) (w265864.w704305 S (w868153 U) (w357546 ι (w080701.v099498 g 0)) (w357546 ι (w080701.v099498 g 1)) s) →
      ξ.v892529 (v343061 p s) = w265864.w704305 S (w868153 U) (w357546 ι (w080701.v099498 g 0)) (w357546 ι (w080701.v099498 g 1)) s := fun s short le =>
    w265864.w636099 (by rwa [w904492.w628217.w528274, w265864.w311569 S hE ok.pf]) (by rwa [w265864.w311569 S hE ok.pf])
  refine ⟨w265864.w557439 first second ?_, fun s => ?_⟩
  · rw [← w904492.w628217.w528274 _ (v343061 p (0 : ZMod p)),
      fib 0 (w265864.w433465 first second) (test 0 _ (.inr (.inr rfl))), w265864.w311569 S hE ok.pf]
  · rw [w951878, ← w865830, fib s first (test s _ (.inl rfl))]

end w357961.w560388
