module

public import P.M98607
public import P.M03842

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.v287214

abbrev w716150 (I : Finset w656522) : Type := {x : w142571 w656522 // w338030 I x}
abbrev w874342 (I : Finset w656522) : Type := {p : w142571 w656522 × ℝ // w338030 I p.1 ∧ 0 < w894781 I p.1}
abbrev v735472 (I : Finset w656522) : Type := w716150 I ⊕ w874342 I

open Classical in
def w972127 (I : Finset w656522) (x : w142571 w656522) : v735472 I := .inl (if h : w338030 I x then ⟨x, h⟩ else ⟨w142571.v665726, w356567 I⟩)

open Classical in
def w200408 (I : Finset w656522) (x : w142571 w656522) (b : ℝ) : v735472 I :=
  if h : w338030 I x ∧ 0 < w894781 I x then .inr ⟨(x, b), h⟩ else w972127 I w142571.v665726

variable {F F' : Flat} {I : Finset w656522} {x : w142571 w656522}

theorem w254723 (hx : w338030 I x) : w972127 I x = .inl ⟨x, hx⟩ := by rw [w972127, dite_eq_left hx]

theorem w957936 (hx : w338030 I x) (hσ : 0 < w894781 I x) (b : ℝ) : w200408 I x b = .inr ⟨(x, b), hx, hσ⟩ :=
  dite_eq_left (And.intro hx hσ)

abbrev v061018 : Type := ℕ × ℕ × ℕ
abbrev v668078 : Ultrafilter v061018 := v480059 v706521 (v480059 v706521 v706521)
abbrev w542889 : Ultrafilter (ℕ × v061018) := v480059 v706521 v668078

theorem w443217 {p : v061018 → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (v706521 : Filter ℕ), p (n, Ξ, j)) : ∀ᶠ σ in (v668078 : Filter v061018), p σ :=
  w489524.2 ((h.filter_mono w359526).mono fun _ hn => w489524.2 (hn.filter_mono w359526))

theorem w178602 {p : ℕ × v061018 → Prop}
    (h : ∀ m, ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (v706521 : Filter ℕ), p (m, n, Ξ, j)) :
    ∀ᶠ z in (w542889 : Filter (ℕ × v061018)), p z :=
  w489524.2 (Eventually.of_forall fun m => w443217 (h m))

theorem w537964 : Tendsto (fun σ : v061018 => σ.2.2) v668078 v706521 :=
  (w084191 v706521 v706521).comp (w084191 v706521 (v480059 v706521 v706521))

theorem w643280 : Tendsto (fun z : ℕ × v061018 => z.2.2.2) w542889 v706521 :=
  w537964.comp (w084191 v706521 v668078)

theorem w413893 : Tendsto (fun σ : v061018 => σ.2.2) v668078 atTop := w537964.mono_right w359526

theorem w772540 : Tendsto (fun z : ℕ × v061018 => z.2.2.2) w542889 atTop :=
  w643280.mono_right w359526

theorem w024347 (I : Finset w656522) : ∀ᶠ z in (w542889 : Filter (ℕ × v061018)), #I ≤ z.2.2.2 :=
  w772540.eventually (eventually_ge_atTop #I)

theorem w780677 (m : ℕ) : (1 / (m + 1) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨Nat.one_div_pos_of_nat, div_le_one_of_le₀ (le_add_of_nonneg_left m.cast_nonneg) (by positivity)⟩

def w032579 (F : Flat) (I : Finset w656522) (p : w874342 I) (σ : v061018) : v879065 (w731238 I σ.2.2) :=
  w560616 F I p.1.1 p.1.2 (1 / (σ.1 + 1)) σ.2.1 σ.2.2

def w002935 (F : Flat) (I : Finset w656522) : v735472 I → ∀ z : ℕ × v061018, v879065 (w731238 I z.2.2.2)
  | .inl y, z => w928243 I z.2.2.2 y
  | .inr p, z => w836529 (w032579 F I) p z

def w449032 (F : Flat) (I : Finset w656522) (c : v735472 I) (z : ℕ × v061018) : v879065 (w731238 I z.2.2.2) := (w002935 F I c z).v388146

theorem w262067 (hx : w338030 I x) (z : ℕ × v061018) : w002935 F I (w972127 I x) z = w928243 I z.2.2.2 x := by
  rw [w254723 hx, w002935]

theorem w337419 (hx : w338030 I x) (z : ℕ × v061018) : (w449032 F I (w972127 I x) z).Eqv (w928243 I z.2.2.2 x) := by
  rw [w449032, w262067 hx]
  exact w602821

theorem w990066 (z : ℕ × v061018) : (w002935 F I (w972127 I w142571.v665726) z).w712604 := by
  rw [w262067 (w356567 I)]
  exact w328008

theorem w023597 (z : ℕ × v061018) : (w449032 F I (w972127 I w142571.v665726) z).w712604 := w240184 (w990066 z)

theorem w576484 (c : v735472 I) (z : ℕ × v061018) : (w449032 F I c z).v388146 = w002935 F I c z := v828228 _

theorem w488374 : w305079 (v668078 : Filter v061018) (w032579 F I) := fun p =>
  ⟨3, w443217 (Eventually.of_forall fun n => Eventually.of_forall fun Ξ =>
    ((w606605 (w780677 n).1.le Ξ).filter_mono w359526).mono fun _ hj =>
      hj.trans (by linarith [(w780677 n).2]))⟩

theorem w840086 : w023300 (w542889 : Filter (ℕ × v061018)) (w002935 F I)
  | .inl y => (w957591 I y).comp w772540
  | .inr p => w488374.w973558 p

theorem w592740 : w023300 (w542889 : Filter (ℕ × v061018)) (w449032 F I) := fun c => by
  simpa only [w449032, v879065.w351101] using w840086 c

theorem w191731 (hF : F.w735106) (p : w874342 I) :
    ∀ᶠ z in (w542889 : Filter (ℕ × v061018)), (w002935 F I (.inr p) z).w464261 F ≤ 0 :=
  (w024347 I).mono fun z hz => (w125605 hF (w780677 z.1).1.le _ hz).le

theorem w480109 (hF : F.w735106) (k : v735472 I) : ∃ y, w338030 I y ∧ ∀ᶠ z in (w542889 : Filter (ℕ × v061018)),
    ∀ u, (v908891 1 (w002935 F I k z) u).ex F 1 ≤ (v908891 1 (w928243 I z.2.2.2 y) u).ex F 1 := by
  rcases k with y | p
  · exact ⟨y, y.2, Eventually.of_forall fun _ _ => le_rfl⟩
  · refine ⟨w142571.v665726, w356567 I, (w191731 hF p).mono fun z hz u => (w624469 one_pos hz u).trans ?_⟩
    exact (w227563 one_pos w328008 (w759140 u)).ge

theorem w080356 (hm : w012116 F F') (hF : F.w735106) (hF' : F'.w735106) (c k : v735472 I) :
    ∃ B : ℝ, ∀ᶠ z in (w542889 : Filter (ℕ × v061018)), (v908891 1 (w002935 F I k z) (w449032 F' I c z)).ex F 1 ≤ B := by
  obtain ⟨y, hy, hk⟩ := w480109 hF k
  obtain ⟨x, hx, hc⟩ := w480109 hF' c
  obtain ⟨B, hB⟩ := w024411 F' hy hx one_pos
  refine ⟨B, ?_⟩
  filter_upwards [hk, hc, w772540.eventually hB] with z hk hc hB
  calc (v908891 1 (w002935 F I k z) (w449032 F' I c z)).ex F 1
      ≤ (v908891 1 (w928243 I z.2.2.2 y) (w002935 F' I c z).v388146).ex F 1 := hk _
    _ = (v908891 1 (w002935 F' I c z) (w928243 I z.2.2.2 y).v388146).ex F' 1 := w536594 hm _ _
    _ ≤ (v908891 1 (w928243 I z.2.2.2 x) (w928243 I z.2.2.2 y).v388146).ex F' 1 := hc _
    _ = (v908891 1 (w928243 I z.2.2.2 x) (w928243 I z.2.2.2 y)).ex F' 1 := w227563 one_pos (w759140 _) w602821
    _ ≤ B := hB

abbrev w091436 (F F' : Flat) (I : Finset w656522) (r : w879198 (v735472 I) (v735472 I)) : Prop :=
  w180259 F (w542889 : Filter (ℕ × v061018)) 1 (w449032 F' I) (w002935 F I) r

theorem w967734 (hm : w012116 F F') (hF : F.w735106) (hF' : F'.w735106) (I : Finset w656522) :
    ∃ r, w091436 F F' I r ∧ r.w633124 :=
  w564593 F w542889 one_pos _ _ w592740 w840086 (w080356 hm hF hF')

theorem w091436.v388146 (hm : w012116 F F') {r : w879198 (v735472 I) (v735472 I)} (h : w091436 F F' I r) :
    w091436 F' F I r.v388146 := by
  have h' : w180259 F' (w542889 : Filter (ℕ × v061018)) 1 (w449032 F I) (fun c z => (w449032 F' I c z).v388146) r.v388146 :=
    w180259.v388146 hm @h
  rwa [funext₂ w576484] at h'

end w357961.v174784.v287214
