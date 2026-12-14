import P.M14970
import P.M60356
import P.M33362

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w268939
open w080701 w816222 w703576

variable {p m : ℕ}

theorem w461981 (l : ℕ) : (hyp (1 : w234091 p m) l ⊓ low p m (l + 1) : w943200 p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, w804277.w528877, low, Finsupp.mem_supported',
      Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem w038213 {l k : ℕ} (hk : l + 1 ≤ k) : (v663444 k : w617383 p m) ∈ hyp (1 : w234091 p m) l := by
  rw [w804277.w528877]
  simp [Finsupp.single_apply]
  omega

end w268939

open w080701 w816222 w703576 w268939 in
theorem w051482 : w268939 := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := w357546 ι (v663444 l : w617383 p m)
  set I₀ := w490805 (p ^ (m + 1)) ι l
  set B := w381257 (Finset.range l) fun k => S.co (w868153 U) lam (m + 1) (w357546 ι (v663444 k : w617383 p m))
  have w644512 := w169297 S ok.pf (w575947 (ι := ι) (m := m) l) lam
  have w769438 : DependsOn E ({w573943 p m ι l} : Finset v642603) :=
      w108994 (Finset.mem_singleton_self _)
  have w490702 := w122478 (fun k => w169297 S ok.pf (w575947 (ι := ι) (m := m) k) lam) l
  have w118882 := w796235 (ι := ι) S ok.pf (le_refl (low p m l))
  have union : w490805 (p ^ (m + 1)) ι (l + 1) = {w573943 p m ι l} ∪ I₀ := by
    rw [w079041, Finset.union_comm]
    simp [w773382]
    rfl
  have w821279 : Disjoint ({w573943 p m ι l} : Finset v642603) I₀ := by
    simpa [w773382] using (w951611 (ι := ι) (p ^ (m + 1)) l).symm
  have w797486 : I₀ ⊆ w490805 (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have w731245 := (w118882.w658189 (w866709 _)).mono w797486
  have w655837 := (w490702.2.w658189 (w866709 _)).mono w797486
  have w690391 := (w458115 (Nat.lt_succ_self l) w644512.2).w658189 (w866709 _)
  have w257070 := (w866599 (W := W) ⟨_, w866709 I₀⟩).w658189 (w866709 I₀) |>.mono w797486
  have swap := (w986775 (w189271 (ι := ι) (m := m) l) w019281 w644512.1
      (by rw [w305512]; exact w644512.1)
    ((w140289 _).1.zero) w644512.2 w118882 w490702.2).2.2
  rw [w305512, w305512] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) l) =
      S.co (w868153 U) lam (m + 1) E ⊞₂ lam • w457746 W {w573943 p m ι l} := by
    rw [S.w710041 ok (d := l + 1) fun k hk => w038213 hk, w461981, w911996.w379132,
      S.w877366 ok (Nat.lt_succ_self l), range,
      w032158 w731245 ((w070183 _).1.box _ w690391 _ w655837), swap, w979680 S ok.pf ok.le l,
      ← w032158 w690391 ((w070183 _).1.smul lam _ w257070), ← w658576, w841144 w821279, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (w070183 _).1.box _ (w644512.2.w658189 w769438) _
      ((w070183 _).1.smul lam _ (w114564.w732726 _))

end w439130.w906888.w565755

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {D : v873289 W}

structure w206922 (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : w322504.{0} (w702044 p)
  X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))
  φ : Ω.tov747052.Hom W.M.tov747052
  hφ : w322504.w289513 φ
  val : ∀ N, w480725 N → w169362 hφ (X.ζ N) = S.w966821 (w868153 U) lam (Function.Embedding.refl ℕ) N
  Λ : w199645 X

def w585325 (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans
      ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def w102906 {A : Type} [Fintype A] (r : A → v608917 p) : w844553 p :=
  ∑ k, Finsupp.single (w585325 A k) (r k)

open Classical in
def v735729 {A : Type} [Fintype A] (m : ℕ) (Z : A → w131897 → ZMod (p ^ (m + 1))) : w354531 :=
  if h : ∃ g : w354531, ∀ k, w205776 g (w357546 (Function.Embedding.refl ℕ) (v663444 (w585325 A k) : w617383 p m)) =
      Z k then h.choose else 1

def w575309 {S : w911996 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : w206922 S U lam m) :
    w672285 W (m + 1) :=
  fun {_ _} _ _ Z w a => v735729 m Z • w080701.w381257 Finset.univ fun α =>
      w080701.w381257 Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • w169362 R.hφ (R.Λ.line (w102906 (w α)) ((j : ℕ) + 1))

end w439130.w906888.w565755

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

def w478375 : Prop := (w315844 fun X => Nonempty (w199645 X)) →
  w154204 fun S U lam m => Nonempty (w206922 S U lam m)

def w836408 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A]
    [DecidableEq A]
  (Z : A → w131897 → ZMod (p ^ (m + 1))), w369767 (fun ω α => Z α ω) →
    ∀ k, w205776 (v735729 m Z) (w357546 (Function.Embedding.refl ℕ) (v663444 (w585325 A k) : w617383 p m)) = Z k

def w474422 : Prop := w154204 fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : w206922 S U lam m) (h h' : w354531) (g : w234091 p m) (v : w844553 p) (j : ℕ), v 0 = 0 →
      v.v522967 → j ≤ m + 1 →
    g.1 (v663444 0) = v663444 0 → v481252 g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → w205776 h' (w357546 (Function.Embedding.refl ℕ) (v663444 l : w617383 p m)) =
      w205776 h (w357546 (Function.Embedding.refl ℕ) (g.1 (v663444 l)))) →
    h' • w169362 R.hφ (R.Λ.line v j) = h • w169362 R.hφ (R.Λ.line (w988010 g v) j)

def w507401 : Prop := w517719 → w474422

def w056589 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A]
    [Fintype A']
  [DecidableEq A'] (Z : A' → w131897 → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), w369767 (fun ω α => Z α ω) →
    w369767 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : w234091 p m, g.1 (v663444 0) = v663444 0 ∧ v481252 g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (v663444 (w585325 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (v663444 (w585325 A' β) : w617383 p m)

def w380269 : Prop := w154204 fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → w369767 (fun ω α => E α ω) →
    (∀ k, w499190 (fun j => a (α, j)) (k + i) ≤ w499190 (fun j => a (γ, j)) k) →
    S.v248192 (w868153 U) (m + 1) (Function.update E α fun ω =>
        E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.v248192 (w868153 U) (m + 1) E a

end w439130.w906888.w565755

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

def w839685 : Prop := w836408 → w154204 fun {p} _ _ {_} _ S U lam m => ∀ R :
    w206922 S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ (m + 1))) a,
      w369767 (fun ω α => E α ω) →
    w575309 R E 1 a = S.v248192 (w868153 U) (m + 1) E a

def w529491 : Prop := w154204 fun {p} _ _ {_} _ S U lam m => ∀ R : w206922 S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (v608917 p)) a, w369767 (fun ω α => Z α ω) → w012146 w →
    (∀ α l, (p : v608917 p) ^ (m + 1) ∣ w α l - w' α l) → w575309 R Z w a = w575309 R Z w' a

def w091798 : Prop := w836408 → w474422 → w154204 fun {p} _ _ {_} _ S U lam m => ∀ R :
    w206922 S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → w131897 → ZMod (p ^ (m + 1)))
      (w : Matrix σ A (v608917 p)) a
    (g : w354531), w369767 (fun ω α => Z α ω) → w012146 w → g • w575309 R Z w a =
        w575309 R (fun α => w205776 g (Z α)) w a

def w762519 : Prop := w836408 → w474422 → w056589 →
    w154204 fun {p} _ _ {_} _ S U lam m =>
  ∀ R : w206922 S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A']
      [DecidableEq A'] [Fintype σ]
    (Z : A' → w131897 → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (v608917 p)) a,
        w369767 (fun ω α => Z α ω) →
    w369767 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → w012146 w →
    w575309 R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      w575309 R Z (w * L.map (Int.cast : ℤ → v608917 p)) a

end w439130.w906888.w565755

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {D : v873289 W}

def w054315 {S : w911996 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : w206922 S U lam m) (h : w354531)
    (g : w234091 p m) (a : ℕ) :
    w816164 W.M :=
  w816164.map (R.hφ.comp (W.w610832 h)) (w816164.map (R.X.act.w880008 g) (R.X.w110838 a))

def w512938 : Prop := w154204 fun {p} _ _ {_} _ S U lam m => ∀ R : w206922 S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ (m + 1))) (h : w354531) (g : w234091 p m)
      (l : A),
    w369767 (fun ω α => Z α ω) → g.1 (v663444 0) = v663444 0 → v481252 g (hyp 1 0) = hyp 1 0 →
    (∀ k, w205776 h (w357546 (Function.Embedding.refl ℕ) (g.1 (v663444 (w585325 A k)))) = Z k) →
    ∀ a, (w054315 R h g (w585325 A l)).w746031 (S.v248192 (w868153 U) (m + 1) Z a)

def w102501 : Prop := w836408 → w474422 → w154204 fun {p} _ _ {_} _ S U lam m => ∀ R :
    w206922 S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ (m + 1))) (h : w354531) (g : w234091 p m)
      (l : A),
    w369767 (fun ω α => Z α ω) → g.1 (v663444 0) = v663444 0 → v481252 g (hyp 1 0) = hyp 1 0 →
    (∀ k, w205776 h (w357546 (Function.Embedding.refl ℕ) (g.1 (v663444 (w585325 A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (v608917 p)) a (t : (w702044 p)ˣ), w012146 w →
      w775657 p (fun D => w287216 ((w054315 R h g (w585325 A l)).tor p D (w717125 D t)) • w575309
          R Z w a)
        (w575309 R Z (w419834 l t w) a)

def w270200 : Prop := w836408 → w474422 → w512938 → w102501 → w268939 → w010852 →
  w154204 fun {p} _ _ {_} _ S U lam m => ∀ R : w206922 S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → w131897 → ZMod (p ^ (m + 1))),
    w369767 (fun ω α => Z α ω) → w369767 (fun ω α => Z' α ω) → ∃ V : B → w131897 → ZMod (p ^ (m + 1)),
      w369767 (fun ω α => Sum.elim Z V α ω) ∧ w369767 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, w849707 (S.v248192 (w868153 U) (m + 1)) (w575309 R) (Sum.elim Z V) (.inr b) N ∧
        w849707 (S.v248192 (w868153 U) (m + 1)) (w575309 R) (Sum.elim Z' V) (.inr b) N

def w057482 : Prop := w836408 → w474422 → w512938 → w102501 → w268939 →
    w010852 →
  w154204 fun {p} _ _ {_} _ S U lam m => ∀ R : w206922 S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
      (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, w849707 (S.v248192 (w868153 U) (m + 1)) (w575309 R)
        (Function.update (fun k => w357546 ι (v663444 (i k) : w617383 p m)) l
            (w357546 ι (∑ k, c k • v663444 (i k) : w617383 p m))) l N ∧
      N.up = S.w966821 (w868153 U) lam ι (v657442 (∑ k, c k • v663444 (i k) : w617383 p m)) ∧
      N.w807418 = S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) (i l))

end w439130.w906888.w565755

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

theorem w200813 (data : w478375) (w348724 : w836408) (move : w507401)
    (base : w839685)
    (congr : w529491) (w163620 : w091798) (names : w056589) (pull : w762519) (w990904 : w512938)
    (w493637 : w102501) (w215328 : w270200) (w381272 : w380269) (second : w057482)
    (w635548 : w268939)
    (w441847 : w010852) : w257092 := by
  intro _ w876644 lines p _ _ W _ D S U lam m hU hI ok
  have w998745 : w474422 := move w876644
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨w575309 R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base w348724 p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a w512847 w189426 hw
    exact pull w348724 w998745 names p W D S U lam m hU hI ok R Z L w a w512847 w189426 hw
  · intro A σ _ _ _ Z w a g w512847 hw
    exact w163620 w348724 w998745 p W D S U lam m hU hI ok R Z w a g w512847 hw
  · intro A σ _ _ _ Z w w' a w512847 hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a w512847 hw hc
  · intro A _ _ Z l w512847
    have e0 : (1 : w234091 p m).1 (v663444 0) = v663444 0 := rfl
    have e1 : v481252 (1 : w234091 p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, w205776 (v735729 m Z) (w357546 (Function.Embedding.refl ℕ)
        ((1 : w234091 p m).1 (v663444 (w585325 A k)))) = Z k :=
      w348724 p m Z w512847
    exact ⟨_, w990904 p W D S U lam m hU hI ok R Z _ 1 l w512847 e0 e1 spec,
      w493637 w348724 w998745 p W D S U lam m hU hI ok R Z _ 1 l w512847 e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' w512847 hZ'
    exact w215328 w348724 w998745 w990904 w493637 w635548 w441847 p W D S U lam m hU hI ok R Z Z' w512847 hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact w381272 p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second w348724 w998745 w990904 w493637 w635548 w441847 p W D S U lam m hU hI ok R ι i l c hc

end w439130.w906888.w565755

end

end

noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w560388

theorem w481549 : w478375 := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.w308583 hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.w868376; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end w439130.w906888.w565755

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w507401

theorem w514767 {Γ : Type} (a b : w354531) (Z : w131897 → Γ) : w205776 (a * b) Z = w205776 a (w205776 b Z) := by
  rfl

theorem w455801 {Γ : Type} (a : w354531) (Z : w131897 → Γ) : w205776 a⁻¹ (w205776 a Z) = Z := by
  rw [← w514767, inv_mul_cancel]
  rfl

end w507401

open w507401 in
theorem w559507 : w507401 := by
  intro w646408 p _ _ W _ D S U lam m hU hUI w112801 R h h' g v j w961853 hvu hj hg0 hgh w994600
  have key := w646408 w373451 p W D S U lam m hU hUI w112801
      (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val w961853 hvu hj hg0 hgh (fun l hl => by rw [w514767, w994600 l hl, w455801])
  rw [← key, smul_smul, mul_inv_cancel_left]

end w439130.w906888.w565755

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

private theorem w506080 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ]
    (α : σ) :
    w102906 ((1 : Matrix σ σ (v608917 p)) α) = w018176 (v663444 (w585325 σ α) : w617383 p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold w102906 w018176
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, v663444, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem w271377 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (v663444 (w585325 σ α) : w617383 p m) 0 = 0 := by
  simp [w585325]

private theorem w045233 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    w820074 (v663444 (w585325 σ α) : w617383 p m) :=
  w616397 (l := w585325 σ α) (by simp)

private theorem w518605 {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} [W.IsDense]
    (S : w911996 D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : v364617 p (w868153 U) lam) {m : ℕ} (g : w354531) {a : w617383 p m}
    (ha : w820074 a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.w966821 (w868153 U) lam (Function.Embedding.refl ℕ) (v642264 a i) =
      S.G (w868153 U) (m + 1) i (w205776 g (w357546 (Function.Embedding.refl ℕ) a)) := by
  rw [S.w530185 (w616680 a i), S.w930692 ok.pf ha hi, (S.w907751 ok.pf hi).eqv g _ (w308142 ha)]

theorem w008703 : w839685 := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold w575309 w911996.v248192
  rw [w080701.w093033]
  refine w080701.w660159 fun α _ => ?_
  rw [w080701.w093033]
  refine w080701.w660159 fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, w506080 m, R.Λ.int _ _ (w271377 m α) (w045233 m α) hj,
    R.val _ (.inl (w616680 _ _)), w518605 S ok _ (w045233 m α) hj, hC p m E hE α]

end w439130.w906888.w565755

end

end
