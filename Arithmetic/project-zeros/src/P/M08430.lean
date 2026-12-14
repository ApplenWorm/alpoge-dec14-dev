module

public import P.M97387
public import P.M82560
public import P.M95018
public import P.M76954
public import P.M04222
public import P.M02714
public import P.M26583
public import P.M83062
public import P.M62551
public import P.M25131
public import P.M25209

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

namespace w589455

section Block

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓}

theorem w518810 : (v887503.o : B.T.tow738040.X) ∈ w779828 B := by
  have w563586 : B.T.o.pow Unit ∈ B.T.L Unit := B.T.w217317 Unit
  have w189081 : B.T.o ∈ B.T.C Unit := by
    have := B.T.w455080 Unit w563586
    rwa [v556251.w972527] at this
  refine ⟨B.v485645.w464316, w563586, 0, ?_⟩
  show B.T.w857491 0 B.T.o ≤ B.T.o.pow Unit ∧ B.T.o.pow Unit ≤ B.T.w857491 (-0) B.T.o
  rw [neg_zero, v556251.w033000 w189081, v556251.w972527]
  exact ⟨le_rfl, le_rfl⟩

theorem w120979 {n : B.T.tow738040.X} (hn : n ∈ w779828 B) {z : M.F} (hz : w636320 z) :
    w617739 B n z ∈ w779828 B := by
  obtain ⟨a, ha⟩ := hz
  exact ⟨by rw [w101591 hn.2]; exact hn.1, w126430 hn.2 ha⟩

theorem w645715 {w846178 : List M.F} (hb : ∀ z ∈ w846178, w636320 z) {n : B.T.tow738040.X}
    (hn : n ∈ w779828 B) : w846178.foldl (w617739 B) n ∈ w779828 B := by
  induction w846178 generalizing n with
  | nil => exact hn
  | cons z w846178 ih =>
    rw [List.foldl_cons]
    exact ih (fun w hw => hb w (List.mem_cons_of_mem z hw))
      (w120979 hn (hb z List.mem_cons_self))

theorem w352593 {w846178 : List M.F} (hc : ∀ z ∈ w846178, w106374 z) (hb : ∀ z ∈ w846178, w636320 z)
    {n : B.T.tow738040.X} (hn : n ∈ w779828 B) :
    dist (w846178.foldl (w617739 B) n) v887503.o ≤ dist n v887503.o + (w846178.map w225675).sum := by
  induction w846178 generalizing n with
  | nil => simp
  | cons z w846178 ih =>
    have h1 := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
      (fun w hw => hb w (List.mem_cons_of_mem z hw)) (w120979 hn (hb z List.mem_cons_self))
    have h2 := dist_triangle (w617739 B n z) n v887503.o
    have h3 := w496618 hn (hc z List.mem_cons_self)
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    linarith

theorem w288837 {w846178 : List M.F} (hc : ∀ z ∈ w846178, w106374 z) (hb : ∀ z ∈ w846178, w636320 z)
    {y : M.F} (hy : w106374 y) (c : ℝ) (hip : ∀ z ∈ w846178, -(c * w225675 z) ≤ w530770 y z)
    {n : B.T.tow738040.X} (hn : n ∈ w779828 B) :
    B.v485645.b y n - c * (w846178.map w225675).sum ≤ B.v485645.b y (w846178.foldl (w617739 B) n) := by
  induction w846178 generalizing n with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, mul_zero, sub_zero]; exact le_rfl
  | cons z w846178 ih =>
    have h1 := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
      (fun w hw => hb w (List.mem_cons_of_mem z hw)) (fun w hw => hip w (List.mem_cons_of_mem z hw))
      (w120979 hn (hb z List.mem_cons_self))
    have h2 := w784276 hn hy (hc z List.mem_cons_self)
    have h3 := hip z List.mem_cons_self
    have e : B.v485645.b y (List.foldl (w617739 B) n (z :: w846178)) =
        B.v485645.b y (List.foldl (w617739 B) (w617739 B n z) w846178) := rfl
    rw [e, List.map_cons, List.sum_cons]
    linarith

theorem w653310 {w846178 : List M.F} (hc : ∀ z ∈ w846178, w106374 z) (hb : ∀ z ∈ w846178, w636320 z)
    {y : M.F} (hy : w106374 y) (c : ℝ) (hip : ∀ z ∈ w846178, -(c * w225675 z) ≤ w530770 y z) :
    -(c * (w846178.map w225675).sum) ≤ B.v485645.b y (w846178.foldl (w617739 B) v887503.o) :=
  calc -(c * (w846178.map w225675).sum) = B.v485645.b y v887503.o - c * (w846178.map w225675).sum := by
        rw [B.v485645.w206923]; ring
    _ ≤ _ := w288837 hc hb hy c hip w518810

end Block

section Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w468274 (h : v166225 L) : w322504.w696799 (w354531 v642603) h.W.M := ⟨h.W.act, h.W.w610832⟩

theorem w343125 {h : v166225 L} (g : w354531 v642603) {z : h.W.M.F} (hz : ∃ I : Finset v642603, w518530 I ∧ w964890 I z) :
    (w468274 h).w392085 (v602423 g) z = z := by
  obtain ⟨I, hI, w372514⟩ := hz
  obtain ⟨J, w513829⟩ := g.2
  have w994600 : Renaming (v602423 g).1 (J.image (v642603.v602423 0)) := w332752 w513829
  have hd : Disjoint I (J.image (v642603.v602423 0)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn'
    exact hI _ hn m rfl
  exact w372514 (v602423 g) _ w994600 hd

theorem w827148 {h : v166225 L} {p : v921748 L} (g : w354531 v642603) {w846178 : List h.W.M.F}
    (hz : ∀ z ∈ w846178, (w468274 h).w392085 g z = z) {n : (h.w683382 p).T.tow738040.X} (hn : (h.w167406 p).w640331 g n = n) :
    (h.w167406 p).w640331 g (w846178.foldl (w617739 (h.w683382 p)) n) = w846178.foldl (w617739 (h.w683382 p)) n := by
  induction w846178 generalizing n with
  | nil => exact hn
  | cons z w846178 ih =>
    rw [List.foldl_cons]
    refine ih (fun w hw => hz w (List.mem_cons_of_mem z hw)) ?_
    rw [w750911 (h.w683382 p) (h.w167406 p) (w468274 h) (h.w774904 p), hn, hz z List.mem_cons_self]

theorem w625840 (h : Ext L) (y : h.W.M.F) : ((w590413 h).φ y).v463997 = y.v463997 := by
  show (w857936 (w203095 h) y).v463997 = y.v463997
  simp only [w857936, w560912.v463997, w322504.w186187]

theorem w691540 (h : Ext L) {x : w142571 v642603} (hx : x.v818032) {z : h.W.M.F}
    (hz : ∃ J : Finset v642603, w518530 J ∧ w964890 J z) : w530770 ((w590413 h).φ (h.W.F x)) z = 0 := by
  haveI := h.w175832
  obtain ⟨J, w513829, hzJ⟩ := hz
  obtain ⟨I, hI⟩ := hx
  have w372514 : w964890 I (h.W.F x) := w731240 (W := h.W) hI
  obtain ⟨g, hg⟩ := w905444 (w203095 h) I
  have heq : (w590413 h).φ (h.W.F x) = g • h.W.F x := hg _ w372514
  have hN : w521195 ((w590413 h).φ (h.W.F x)) := by
    intro q hq
    rw [heq, ← hq g, w058570.v050755, w058570.v050755, h.W.w808764]
    exact w090610 (W := h.W) ⟨I, hI⟩ q hq
  have hd : Disjoint (I.image (v642603.v602423 0)) J := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact w513829 _ hn' m rfl
  exact w450247 (W := h.W) hd hN (w166595 (w203095 h) w372514) hzJ

end Host

end w589455

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure v750023 (h : v166225 L) (p : v921748 L) where
  w846178 : List h.W.M.F
  w243281 : ∀ z ∈ w846178, w106374 z
  bdd : ∀ z ∈ w846178, w636320 z
  w278090 : ∀ z ∈ w846178, ∃ I : Finset v642603, w518530 I ∧ w964890 I z

namespace v750023

variable {h : v166225 L} {p : v921748 L} (s : v750023 h p)

def v749107 : (h.w683382 p).T.tow738040.X := s.w846178.foldl (w617739 (h.w683382 p)) v887503.o

def v725453 : ℝ := (s.w846178.map w225675).sum

theorem w017880 : 0 ≤ s.v725453 :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact dist_nonneg

theorem w296547 : s.v749107 ∈ w779828 (h.w683382 p) :=
  w589455.w645715 s.bdd w589455.w518810

theorem v062926 (g : w354531 v642603) : (h.w167406 p).app (v602423 g) s.v749107.pt.1 = s.v749107.pt.1 :=
  congrArg (fun n : (h.w683382 p).T.tow738040.X => n.pt.1)
    (w589455.w827148 (v602423 g) (fun z hz => w589455.w343125 g (s.w278090 z hz)) ((h.w167406 p).w823544 (v602423 g)))

theorem w311679 : dist s.v749107 v887503.o ≤ s.v725453 := by
  have := w589455.w352593 s.w243281 s.bdd (w589455.w518810 (B := h.w683382 p))
  rw [dist_self, zero_add] at this
  exact this

theorem w970292 {y : h.W.M.F} (hy : y.v463997 = 0) :
    -(w225675 (w962033 y) * s.v725453) ≤ (h.v485645 p).b ((w590413 h.toExt).φ y) s.v749107 := by
  have hc : w106374 ((w590413 h.toExt).φ y) := (w589455.w625840 h.toExt y).trans hy
  exact w589455.w653310 s.w243281 s.bdd hc (w225675 (w962033 y)) fun z hz => by
    obtain ⟨J, w513829, hzJ⟩ := s.w278090 z hz
    exact w712472.w537557 h.toExt hy (s.w243281 z hz) w513829 hzJ

theorem w593590 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032)
    (w339905 : w560912.w880964 (h.W.F x) (h.W.F x')) (n : (h.v485645 p).T.tow738040.X) (hn : (h.v485645 p).w907786 n = 0) :
    (h.v485645 p).b ((w590413 h.toExt).φ (h.W.F x)) n + (h.v485645 p).b ((w590413 h.toExt).φ (h.W.F x')) n ≤ 0 := by
  haveI := h.w175832
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  obtain ⟨g, hg⟩ := w905444 (w203095 h.toExt) (I ∪ I')
  have e1 : (w590413 h.toExt).φ (h.W.F x) = h.W.v481252 g (h.W.F x) :=
    hg _ ((w731240 (W := h.W) hI).mono Finset.subset_union_left)
  have e2 : (w590413 h.toExt).φ (h.W.F x') = h.W.v481252 g (h.W.F x') :=
    hg _ ((w731240 (W := h.W) hI').mono Finset.subset_union_right)
  obtain ⟨n', rfl⟩ : ∃ n' : (h.w683382 p).T.tow738040.X, n' = n := ⟨n, rfl⟩
  have hvol : (h.v485645 p).w907786 ((h.w167406 p).w640331 g⁻¹ n') = 0 := by
    rw [← hn]
    exact (h.w167406 p).w907786 g⁻¹ n'.pt.2
  have k := w135900.w619623 h p ⟨I, hI⟩ ⟨I', hI'⟩ w339905 _ hvol
  have e : (h.w167406 p).w640331 g ((h.w167406 p).w640331 g⁻¹ n') = n' := by
    rw [← (h.w167406 p).w726893, mul_inv_cancel, (h.w167406 p).w892693]
  have w456038 := h.w115964 p g (h.W.F x) ((h.w167406 p).w640331 g⁻¹ n')
  have w475049 := h.w115964 p g (h.W.F x') ((h.w167406 p).w640331 g⁻¹ n')
  rw [e] at w456038 w475049
  rw [e1, e2, w456038, w475049]
  exact k

theorem w740400 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032)
    (w339905 : w560912.w880964 (h.W.F x) (h.W.F x')) :
    0 ≤ (h.v485645 p).b ((w590413 h.toExt).φ (h.W.F x)) s.v749107 +
      (h.v485645 p).b ((w590413 h.toExt).φ (h.W.F x')) s.v749107 := by
  have key : ∀ {u : w142571 v642603}, u.v818032 → 0 ≤ (h.v485645 p).b ((w590413 h.toExt).φ (h.W.F u)) s.v749107 := by
    intro u hu
    have hc : w106374 ((w590413 h.toExt).φ (h.W.F u)) :=
      (w589455.w625840 h.toExt _).trans (h.W.w292090 hu).1
    have := w589455.w653310 (B := h.w683382 p) s.w243281 s.bdd hc 0
      (fun z hz => by rw [w589455.w691540 h.toExt hu (s.w278090 z hz)]; simp)
    rw [zero_mul, neg_zero] at this
    exact this
  exact add_nonneg (key hx) (key hx')

end v750023

end w920300.w196431
