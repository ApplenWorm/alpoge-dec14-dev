module

public import P.M24852
import P.M85820
import P.M27840
import P.M94065

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784
open w903466
variable {r : w879198 (w142571 w656522) (w142571 w656522)}

theorem w356567 (I : Finset w656522) : w338030 I w142571.v665726 := w998952.w356567 I
theorem w338030.w745815 {I : Finset w656522} {x : w142571 w656522} (h : w338030 I x) (y : ℝ) : w338030 I (w745815 x y) := w998952.w090674 h y
theorem w338030.add {I I' : Finset w656522} {x x' : w142571 w656522} (h : w338030 I x) (h' : w338030 I' x') : w338030 (I ∪ I') (x.add x') :=
  w998952.w301955 h h'
theorem w338030.mono {I J : Finset w656522} {x : w142571 w656522} (h : w338030 I x) (w513829 : I ⊆ J) : w338030 J x := w998952.w261579 h w513829
theorem w338030.move {I : Finset w656522} {x : w142571 w656522} (h : w338030 I x) {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I) :
    w338030 I (x.move g) := w998952.w099556 h hg
theorem w020905 (x : w142571 w656522) : x.add w142571.v665726 = x ∧ w142571.v665726.add x = x := w998952.v617602 x
theorem w721492 (x x' : w142571 w656522) (y : ℝ) : w745815 (x.add x') y = (w745815 x y).add (w745815 x' y) := w998952.w721492 x x' y
theorem w338030.w047643 {I : Finset w656522} {x : w142571 w656522} (h : w338030 I x) : w142571.w882850 I x x := w998952.w443841 h.2
theorem w392374 (I : Finset w656522) (x : w142571 w656522) : 0 ≤ w142571.w401833 I x x :=
  w998952.w392374 I x

namespace w333854
variable (h : w333854 r) (ρ : w256928 r)
include h

private theorem v565515 {I : Finset w656522} {x : w142571 w656522} (hx : w338030 I x) :
    w180619 r (fun _ : Bool => w745815 x) (fun _ => w745815 x) fun _ _ => w142571.w401833 I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.w047643

theorem w936078 : Nonempty (w899978 ρ) := by
  classical
  obtain ⟨W⟩ := w180387 ρ.M _ _ le_sup_right
    ((w998952.w429548 (h.v565515 (w356567 ∅)) (fun _ => w998952.w902887 _) (fun _ => w998952.w902887 _) ρ true).trans_ne
      ENNReal.one_ne_top)
  have w567275 : ∀ x : w142571 w656522, x.v887503 → w023178 fun b => W.read Unit (w289474 ρ x 0 b) := fun x hx =>
    let ⟨_, on⟩ := hx.1
    w998952.w007730 (h.v565515 ⟨hx, on⟩) (fun _ => w998952.w902887 _) (fun _ => w998952.w902887 _) W true
  exact ⟨⟨W, fun x => if hx : x.v887503 then .v376620 _ (w567275 x hx) else 0, fun x hx b => by rw [dite_eq_left hx]⟩⟩

variable {ρ} (m : w899978 ρ)

theorem v296260 : m.W.N.v296260 = 1 :=
  w998952.w890710 (h.v565515 (w356567 ∅)) (fun _ => w998952.w902887 _) (fun _ => w998952.w902887 _) m.W true

theorem w632427 {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → w142571 w656522) (a : κ → ℝ)
    (g : Equiv.Perm (v257026 w656522)) (hx : ∀ i, (x i).v887503) (hg : w663204 g) :
    w322504.w553964 (w104239 v fun i => (m.F ((x i).move g)).step (a i)) =
      w322504.w553964 (w104239 v fun i => (m.F (x i)).step (a i)) := by
  have w043798 : ∀ i, ((x i).move g).v887503 := fun i => by
    obtain ⟨I, on⟩ := (hx i).1
    obtain ⟨J, hg⟩ := hg
    exact ((w338030.mono ⟨hx i, on⟩ subset_union_left).move (w359708.w880906 hg subset_union_right)).1
  have read : ∀ y : κ → w142571 w656522, (∀ i, (y i).v887503) → w322504.w553964 (w104239 v fun i => (m.F (y i)).step (a i)) = _ :=
    fun y hy => by
      simp only [fun i => m.step (y i) (hy i)]
      exact w562864.w746086 m.W le_sup_right v (fun i => w998952.w610237 ρ _ _ _ _)
        fun i => w998952.w924496 ρ _ (w998952.w902887 _) _ _
  rw [read _ w043798, read x hx, w998952.w235386 h ρ _ hx a hg]

theorem v666667 : w159699 w142571.v887503 m.F := fun I x x' hx hx' one p q s hp hq hs a b => by
  rw [m.step x hx, m.step x' hx']
  exact w998952.w425895 (h.chain I (fun j => cond j x' x) (Bool.rec hx hx') one) (fun _ => w998952.w902887 _)
    (fun _ => w998952.w902887 _) m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset w656522) (x x' : w142571 w656522) (hx : x.v887503) (hx' : x'.v887503) (hI : x.w892331 I)
    (hI' : x'.w892331 I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have frame := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hz := (w338030.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ ^ 2 = w142571.w401833 I x x := ⟨_, Real.sq_sqrt (w392374 I x)⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ ^ 2 = w142571.w401833 I' x' x' := ⟨_, Real.sq_sqrt (w392374 I' x')⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν ^ 2 = σ ^ 2 + τ ^ 2 := ⟨_, Real.sq_sqrt (by positivity)⟩
  rw [← hσ, ← hτ] at frame
  have gram := @w998952.w205011 _ _ _ _ _ _ _ _ _ _ frame (fun _ => w998952.w902887 _) (fun _ => w998952.w902887 _) m.W
  have w351761 : w530770 (m.F x) (m.F x) = σ ^ 2 :=
    gram (j := 0) (j' := 0) (p := σ) (q := σ) (s := 0) rfl (sq σ).symm (by simp) (m.step x hx) (m.step x hx)
  have w088866 : w530770 (m.F x') (m.F x') = τ ^ 2 :=
    gram (j := 1) (j' := 1) (p := τ) (q := τ) (s := 0) rfl (sq τ).symm (by simp) (m.step x' hx') (m.step x' hx')
  have w822624 : w530770 (m.F x) (m.F x') = 0 :=
    gram (j := 0) (j' := 1) (p := σ) (q := 0) (s := τ) rfl (mul_zero σ) (by simp) (m.step x hx) (m.step x' hx')
  have xz : w530770 (m.F x) (m.F (x.add x')) = σ ^ 2 :=
    gram (j := 0) (j' := 2) (p := σ) (q := σ) (s := τ) rfl (sq σ).symm rfl (m.step x hx) (m.step _ hz)
  have w162359 : w530770 (m.F x') (m.F (x.add x')) = τ ^ 2 :=
    gram (j := 1) (j' := 2) (p := τ) (q := τ) (s := σ) rfl (sq τ).symm (add_comm _ _) (m.step x' hx') (m.step _ hz)
  have w476996 : w530770 (m.F (x.add x')) (m.F (x.add x')) = σ ^ 2 + τ ^ 2 :=
    gram (j := 2) (j' := 2) (p := ν) (q := ν) (s := 0) hν ((sq ν).symm.trans hν) (by simpa using hν)
      (m.step _ hz) (m.step _ hz)
  have norm : w225675 (m.F x ⊞₂ m.F x') ^ 2 = σ ^ 2 + τ ^ 2 := by
    rw [w909958, ← w206583, ← w206583, w351761, w088866, w822624, mul_zero, add_zero]
  refine w966426 ?_ ?_
  · rw [← sq_le_sq₀ (w603083 _) (w603083 _), norm, ← w206583, w476996]
  · rw [norm, w044525, xz, w044525, w162359]

end w333854
end w357961.v174784
