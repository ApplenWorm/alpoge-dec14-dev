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

theorem w199202.w709763 {M : w322504.{0} (w702044 p)} {κ : ℝ} {ζ : w943200 p m → M.F} (h : w199202 m κ ζ)
    (g : w234091 p m) :
    w225675 (v090231 p (w592841 p) (w741632 (ζ (.span _ {w080701.v099498 g 0})) (ζ (w788448 g 1))
      (ζ (.span _ {w080701.v099498 g 1})))) ^ 2 ≤ (8 * m + 5) * κ ∧
    w225675 (v090231 p (w592841 p) (w741632 (ζ (w788448 g 0)) (ζ (.span _ {w080701.v099498 g 0 + w080701.v099498 g 1}))
      (ζ (.span _ {w080701.v099498 g 1})))) ^ 2 ≤ (8 * m + 5) * κ ∧
    ∀ s, w225675 (ζ (.span _ {w080701.v099498 g 0, w080701.v099498 g 1}) ⊞₂ ζ (w788448 g s)) ^ 2 =
      (8 * m + 5) * κ :=
  ⟨w265864.w630698 g h, w265864.w587979 g h, w265864.w578028 g h⟩

variable {W : w630197 p} {D : v873289 W} [W.IsDense] (S : w911996 D) {U : Set ℝ} (hU : IsOpen U)
  (hI : U ⊆ v383305 p)
include hU hI

theorem w911996.w594901 {X Y : w131897 → ZMod (p ^ (m + 1))} (hE : w369767 (v908891 X Y)) (s : ZMod p) :
    let x := S.G (w868153 U) (m + 1) (m + 1)
    let y := S.G (w868153 U) (m + 1) m
    let h := v090231 p (w592841 p) (w027680 x y X Y)
    let h' := v090231 p (w592841 p) (w646496 x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = v767560.mid h h' →
      (8 * m + 5) * w025060 p (w868153 U) (w868153 U) ≤ w530770 (w904492.w628217.v892529 ξ (v343061 p s)) (w910430 x y X Y s) := by
  intro x y h h' ξ hξ
  refine w265864.w239418 hE S s hU hI fun η l hl hw => ?_
  obtain ⟨hA, hB⟩ := w265864.w650371 S hE ((w516697 (hw.trans hI)).smul _)
    (w018765 hU.measurableSet hI) (w265864.w722576 hw)
  have hB' : w225675 (v090231 p (w592841 p) (w265864.w470140 S (w265864.w158275 η l) X Y)) ^ 2 ≤
      w530770 (v090231 p (w592841 p) (w265864.w470140 S (w265864.w158275 η l) X Y)) h' := by
    rw [(w265864.w072178 hE S hl (hw.trans hI)).1]; exact hB
  rcases hξ with e | e | e <;> rw [e]
  exacts [hA, hB', w265864.w839061 hA hB']

omit hU hI in
private theorem w911996.w553759 {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {a : w617383 p m}
    (ha : w820074 a) :
    S.w966821 γ lam ι (.span _ {a}) = S.G γ (m + 1) (m + 1) (w357546 ι a) := by
  rw [S.w530185 (Submodule.fg_span_singleton a), ← w103036, S.w930692 hγ ha le_rfl]

omit hU hI in
private theorem w911996.w865744 {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : w234091 p m) {j : ℕ}
    (hj : j ≤ m + 1) : S.w966821 γ lam ι (v930599 g ![m + 1, j]) =
      S.G γ (m + 1) (m + 1) (w357546 ι (w080701.v099498 g 0)) ⊞₂
        S.G γ (m + 1) j (w357546 ι (w080701.v099498 g 1)) := by
  have hj' : ∀ l, (![m + 1, j] : Fin 2 → ℕ) l ≤ m + 1 := fun l => by fin_cases l <;> simp [hj]
  rw [S.w530185 (w656289 g _), S.w561859 hγ hj', w911996.w595411, w441121]
  rfl

omit hU hI in
private theorem w911996.w298167 {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : w234091 p m)
    (s : ZMod (p ^ (m + 1))) :
    S.w966821 γ lam ι (w788448 g s) =
      S.G γ (m + 1) (m + 1) (fun ω => w357546 ι (w080701.v099498 g 0) ω + s * w357546 ι (w080701.v099498 g 1) ω) ⊞₂
        S.G γ (m + 1) m (w357546 ι (w080701.v099498 g 1)) ∧
    S.w966821 γ lam ι (.span _ {w080701.v099498 g 0 + s • w080701.v099498 g 1}) =
      S.G γ (m + 1) (m + 1) fun ω => w357546 ι (w080701.v099498 g 0) ω + s * w357546 ι (w080701.v099498 g 1) ω := by
  obtain ⟨g', h0, h1, he⟩ := w849368 g s
  have hf : w357546 ι (w080701.v099498 g' 0) =
      fun ω => w357546 ι (w080701.v099498 g 0) ω + s * w357546 ι (w080701.v099498 g 1) ω := by
    rw [h0]; simp only [w357546, w964112, w246463]
  constructor
  · rw [he, S.w865744 hγ lam ι g' m.le_succ, hf, h1 1 one_ne_zero]
  · rw [← h0, S.w553759 hγ lam ι (w601781 g' 0), hf]

theorem w911996.v929462 {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : v364617 p (w868153 U) lam) (g : w234091 p m) :
    let ζ := S.w966821 (m := m) (w868153 U) lam ι
    v090231 p (w592841 p)
        (w741632 (ζ (.span _ {w080701.v099498 g 0})) (ζ (w788448 g 1)) (ζ (.span _ {w080701.v099498 g 1}))) =
      v090231 p (w592841 p) (w741632 (ζ (w788448 g 0)) (ζ (.span _ {w080701.v099498 g 0 + w080701.v099498 g 1}))
        (ζ (.span _ {w080701.v099498 g 1}))) ∧
    ∀ s : ZMod p,
      w926984 p (w592841 p)
          (w741632 (ζ (.span _ {w080701.v099498 g 0})) (ζ (w788448 g 1)) (ζ (.span _ {w080701.v099498 g 1})))
          (v343061 p s) =
        ζ (.span _ {w080701.v099498 g 0, w080701.v099498 g 1}) ⊞₂ ζ (w788448 g s.val) := by
  intro ζ
  have hγ := ok.pf
  have core := (S.w370950 (ι := ι) ok).w709763 g
  have eL := (S.w298167 hγ lam ι g 1).2
  rw [one_smul] at eL
  simp only [ζ, eL, w623541, S.w865744 hγ lam ι g le_rfl, S.w553759 hγ lam ι (w601781 g _),
    fun s => (S.w298167 hγ lam ι g s).1, one_mul, zero_mul, add_zero] at core ⊢
  obtain ⟨n746359, w523663, w899990⟩ := core
  have lc := S.w594901 hU hI (X := w357546 ι (w080701.v099498 g 0)) (Y := w357546 ι (w080701.v099498 g 1))
    (w063112.w523873 (w536483 (ι := ι) g 2) (finTwoArrowEquiv _))
  simp only [w027680, w646496, w910430] at lc
  have fib (s : ZMod p) ξ hξ (hn : w225675 ξ ^ 2 ≤ _) := w265864.w636099
    (by rw [w904492.w628217.w528274]; exact hn.trans (w899990 _).ge) ((w899990 _).trans_le (lc s ξ hξ))
  refine ⟨w265864.w557439 n746359 w523663 ?_, fun s => by rw [← w865830 p, fib s _ (.inl rfl) n746359]⟩
  rw [← w904492.w628217.w528274 _ (v343061 p ((0 : ZMod p) : OnePoint (ZMod p))),
    fib 0 _ (.inr (.inr rfl)) (w265864.w433465 n746359 w523663)]
  exact (w899990 _).ge

end w357961.w560388
