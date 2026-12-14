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

theorem w338030.w745815 {I : Finset w656522} {x : w142571 w656522} (h : w338030 I x) (y : ℝ) : w338030 I (w745815 x y) :=
  w998952.w090674 h y

theorem w338030.add {I I' : Finset w656522} {x x' : w142571 w656522} (h : w338030 I x) (h' : w338030 I' x') :
    w338030 (I ∪ I') (x.add x') := w998952.w301955 h h'

theorem w338030.mono {I J : Finset w656522} {x : w142571 w656522} (h : w338030 I x) (w513829 : I ⊆ J) : w338030 J x :=
  w998952.w261579 h w513829

theorem w338030.move {I : Finset w656522} {x : w142571 w656522} (h : w338030 I x) {g : Equiv.Perm (v257026 w656522)}
    (hg : Renaming g I) : w338030 I (x.move g) := w998952.w099556 h hg

theorem w020905 (x : w142571 w656522) : x.add w142571.v665726 = x ∧ w142571.v665726.add x = x :=
  w998952.v617602 x

theorem w721492 (x x' : w142571 w656522) (y : ℝ) : w745815 (x.add x') y = (w745815 x y).add (w745815 x' y) :=
  w998952.w721492 x x' y

theorem w338030.w047643 {I : Finset w656522} {x : w142571 w656522} (h : w338030 I x) : w142571.w882850 I x x :=
  w998952.w443841 h.2

theorem w392374 (I : Finset w656522) (x : w142571 w656522) : 0 ≤ w142571.w401833 I x x :=
  w998952.w392374 I x

private theorem w044465 {J : Type} {x : J → w142571 w656522} : ∀ j, w745815 (x j) 0 = w142571.v665726 :=
  fun _ => w998952.w902887 _

namespace w333854
variable (h : w333854 r) (ρ : w256928 r)
include h

private theorem v565515 {I : Finset w656522} {x : w142571 w656522} (hx : w338030 I x) :
    w180619 r (fun _ : Bool => w745815 x) (fun _ => w745815 x) fun _ _ => w142571.w401833 I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.w047643

theorem w936078 : Nonempty (w899978 ρ) := by
  have h0 := v565515 h (w356567 ∅)
  obtain ⟨W⟩ := w180387 ρ.M _ _ le_sup_right
    (by rw [w998952.w429548 h0 w044465 w044465 ρ true]; simp)
  classical
  let F : w142571 w656522 → W.N.F := fun x => if hx : x.v887503 then
    w560912.v376620 _ (w998952.w007730 (v565515 h ⟨hx, hx.1.choose_spec⟩) w044465 w044465 W true) else 0
  exact ⟨⟨W, F, fun x hx b => by simp [F, hx]⟩⟩

variable {ρ} (m : w899978 ρ)

theorem v296260 : m.W.N.v296260 = 1 := w998952.w890710 (v565515 h (w356567 ∅)) w044465 w044465 m.W true

theorem w632427 {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → w142571 w656522)
    (a : κ → ℝ) (g : Equiv.Perm (v257026 w656522)) (hx : ∀ i, (x i).v887503) (hg : w663204 g) :
    w322504.w553964 (w104239 v fun i => (m.F ((x i).move g)).step (a i)) =
      w322504.w553964 (w104239 v fun i => (m.F (x i)).step (a i)) := by
  have hc : ∀ i, ((x i).move g).v887503 := fun i => by
    obtain ⟨I, hI⟩ := (hx i).1
    obtain ⟨J, w513829⟩ := hg
    exact ((w338030.mono ⟨hx i, hI⟩ subset_union_left).move
      (w359708.w880906 w513829 subset_union_right)).1
  have read := fun y : κ → w142571 w656522 => w562864.w746086 m.W le_sup_right v
    (fun i => w998952.w610237 ρ _ (w745815 (y i)) 0 (a i))
    (fun i => w998952.w924496 ρ _ (w998952.w902887 (y i)) 0 (a i))
  simp only [m.step _ (hc _), m.step _ (hx _)]
  rw [read, read, w998952.w235386 h ρ _ hx a hg]

theorem v666667 : w159699 w142571.v887503 m.F := by
  intro I x x' hx hx' hI p q s hp hq hs a b
  rw [m.step x hx, m.step x' hx']
  have hF := h.chain I (fun j => cond j x' x) (fun j => by cases j <;> assumption) hI
  exact w998952.w425895 hF w044465 w044465 m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset w656522) (x x' : w142571 w656522) (hx : x.v887503) (hx' : x'.v887503) (hI : x.w892331 I)
    (hI' : x'.w892331 I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have hF := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hc : ∀ j, (![x, x', x.add x'] j).v887503 := by
    have := (w338030.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
    intro j; fin_cases j <;> assumption
  have g := fun j j' p q s hp hq hs => w998952.w205011 hF w044465 w044465 m.W (j := j) (j' := j')
    (p := p) (q := q) (s := s) hp hq hs (m.step _ (hc j)) (m.step _ (hc j'))
  have h0 := w392374 I x
  have h1 := w392374 I' x'
  have h2 := add_nonneg h0 h1
  set u := w142571.w401833 I x x
  set w := w142571.w401833 I' x' x'
  have w351761 : w530770 (m.F x) (m.F x) = u := g 0 0 (√u) (√u) 0 (by simp [h0]) (by simp [h0]) (by simp [h0])
  have w580876 : w530770 (m.F x') (m.F x') = w := g 1 1 (√w) (√w) 0 (by simp [h1]) (by simp [h1])
    (by simp [h1])
  have w037897 : w530770 (m.F x) (m.F x') = 0 := g 0 1 (√u) 0 (√w) (by simp [h0]) (by simp) (by simp [h1])
  have xz : w530770 (m.F x) (m.F (x.add x')) = u := g 0 2 (√u) (√u) (√w) (by simp [h0]) (by simp [h0])
    (by simp [h0, h1])
  have yz : w530770 (m.F x') (m.F (x.add x')) = w := g 1 2 (√w) (√w) (√u) (by simp [h1])
    (by simp [h1]) (by simp [h0, h1, add_comm])
  have w476996 : w530770 (m.F (x.add x')) (m.F (x.add x')) = u + w := g 2 2 (√(u + w)) (√(u + w)) 0
    (by simp [h2]) (by simp [h2]) (by simp [h2])
  have hb : w225675 (m.F x ⊞₂ m.F x') ^ 2 = u + w := by
    rw [w909958, ← w206583, ← w206583, w351761, w580876, w037897]; ring
  refine w966426 ((sq_le_sq₀ (w603083 _) (w603083 _)).1 ?_) ?_
  · rw [hb, ← w206583, w476996]
  · rw [hb, w044525 _ (m.F x), w044525 _ (m.F x'), xz, yz]

end w333854
end w357961.v174784
