module

public import P.M67837
public import P.M24241
public import P.M61145

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w159237
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}

theorem w853008 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (u : ℕ → X) :
    w381257 ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  rw [show w381257 ({0, 1} : Finset ℕ) u =
      w381257 {0, 1} fun i => if i ∈ ({0, 1} : Finset ℕ) then u i else 0 by
    unfold w381257; congr 1; exact List.map_congr_left fun i hi => by simp [Finset.mem_toList.1 hi],
    w439512.w269676 (by decide) subset_rfl fun i hi => by simp [hi]]
  simp

abbrev w442333 (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)

abbrev v231836 (g : w234091 p j) (s : OnePoint (ZMod p)) : v954643 p := w990774 p (w135277 (v099498 g 0)) (w135277 (v099498 g 1)) s

abbrev w181664 (q y : w583508 W (j + 1)) (g : w234091 p j) : OnePoint (ZMod p) → W.M.F :=
  w501155 q y (w864189 (v099498 g 0)) (w864189 (v099498 g 1))

theorem w590469 (g : w234091 p j) (s) : v231836 g s ≠ 0 := w018845 (w618105 g) s

theorem w160238.w314685 {g : w234091 p j} {β} {u : W.M.F} (hu : w160238 G g β u) : u ∈ w996485 G g :=
  w357961.w080701.w160238.v509008 hu

variable [W.IsDense] (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G)

abbrev V' (g : w234091 p j) : O.T.N.F := O.G' (v099498 g 0) ⊞₂ O.G' (v099498 g 1)

abbrev w441683 (g : w234091 p j) : O.T.N.F → Prop :=
  w632332 (O.G' (v099498 g 0)) (O.w186092 g 0) (O.G' (v099498 g 1)) (O.w186092 g 1)

include h hG

theorem w012529 : Eqv (G.up (j + 1)) := (w767388.w649889 h hG (n := j + 1) (Nat.le_succ j)).1.eqv

theorem v224196 (g : w234091 p j) : v033979 (O.G' (v099498 g 0)) (O.w186092 g 0) (O.G' (v099498 g 1)) (O.w186092 g 1) :=
  ⟨O.w043128 h hG g 0, O.w043128 h hG g 1,
    (O.w043128 h hG g 0).w083920.1 ((O.w258524 h hG g 0).2 _ (w840217 (w012529 h hG) g)).1⟩

theorem w931390 (g : w234091 p j) {γ} (hγ : w485894 p γ) {d : v954643 p} (hd : d ≠ 0) :
    w441683 O g (O.Z.F γ d) :=
  ⟨(O.w043128 h hG g 0).w083920.1 (O.w977092 h hG hγ g 0 hd).1,
    (O.w043128 h hG g 1).w083920.1 (O.w977092 h hG hγ g 1 hd).1⟩

theorem w708877 {y : W.M.F} (hy : w636820 p j y) : w441683 O 1 (O.w779923 y) :=
  ⟨(O.w043128 h hG 1 0).w083920.1 ((O.w258524 h hG 1 0).2 y (w636820.v187697 hy 0)).1,
    (O.w043128 h hG 1 1).w083920.1 ((O.w258524 h hG 1 1).2 y (w636820.v187697 hy 1)).1⟩

theorem w099306 (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := O.w099306 h hG ϱ

theorem w581719 (g : w234091 p j) : w225675 (V' O g) ^ 2 = 2 * (j * v489123 η) := by
  rw [V', w903466.w909958, ← w903466.w206583, ← w903466.w206583, O.w170861 h hG g 0, O.w170861 h hG g 1]
  change _ + 2 * w530770 (O.G' (v099498 g 0)) (O.w779923 _) = _
  rw [((O.w258524 h hG g 0).2 _ (w840217 (w012529 h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : w583508 W (j + 1)}

abbrev w344779 (O : w787681 D η l G) (γ : ℝ → ℝ≥0) (g : w234091 p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := v812354 p C fun v => O.Z.F γ (v231836 g v)

theorem w014851 (hγ : w485894 p γ) (g : w234091 p j) (C) (s) : w441683 O g (w344779 O γ g C s) :=
  (v224196 O h hG g).w844004 (fun v _ => w931390 O h hG g hγ (w590469 g v)) s

private theorem w144636 (g : w234091 p j) {x : O.T.N.F} (hx : w441683 O g x)
    (hi : ∀ i, w530770 x (O.G' (v099498 g i)) = 0) (c : ℝ≥0) :
    w225675 (x ⊞₂ c • V' O g) ^ 2 = 2 * c ^ 2 * (j * v489123 η) + w225675 x ^ 2 := by
  rw [w903466.w909958, w889675, mul_pow, w581719 O h hG g, w659468,
    (v224196 O h hG g).w554839 hx.1, hi 0, hi 1]
  ring

variable (hq : O.Lift ϱ γ q)
include hq

private theorem w139104 (g : w234091 p j) (i : ℕ) (s) : w530770 (O.Z.F γ (v231836 g s)) (O.G' (v099498 g i)) = 0 := by
  have k := O.w977092 h hG hq.w740982 g i (w590469 g s)
  have e : w530770 _ (O.G' (v099498 g i)) + w530770 _ (O.w186092 g i) = 0 := (O.w043128 h hG g i).w083920.1 k.1
  rw [w044525 _ (O.w186092 g i), k.2] at e; linarith

theorem w893720 (hq' : O.Lift ϱ γ' q') (g : w234091 p j) (s) :
    w160238 G g (w442333 ϱ) (w181664 q q' g s) ∧
    O.w779923 (w181664 q q' g s) = O.Z.F γ (v231836 g s) ⊞₂ O.Z.F γ' (v231836 g (v427928 s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', hg'⟩ := w220750 g s
  have w833458 : w181664 q q' g s = q (w864189 (v099498 g' 0)) ⊞₂ q' (w864189 (v099498 g' 1)) := by
    simp only [w181664, w501155, hg'.line, hg'.w212481]
  have hd₀ : w135277 (v099498 g' 0) ≠ 0 := hg'.w863929 ▸ w590469 g s
  have hd₁ : w135277 (v099498 g' 1) ≠ 0 := hg'.w838710 ▸ w590469 g (v427928 s)
  have w407711 := hq.w414198 h hG g' 0
  have hu₁ := hq'.w414198 h hG g' 1
  have hw : ∀ i, w442333 ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  refine ⟨w833458 ▸ w357961.w080701.w160238.congr h hG (w357961.w080701.w160238.box h hG w407711 hu₁)
    (w302057 h hG g' g {0, 1} {0, 1} hg'.span ϱ _ _ hw hw), ?_⟩
  rw [w833458, O.w500710 h hG w407711.v509008 hu₁.v509008, hq.w610311 h hG hd₀, hq'.w610311 h hG hd₁,
    (v224196 O h hG g').w703333 (w931390 O h hG g' hq.w740982 hd₀) (w931390 O h hG g' hq'.w740982 hd₁),
    hg'.w863929, hg'.w838710]
  congr 2
  simp only [V']
  rw [← O.w500710 h hG (w787681.w769052 h hG g' 0).v509008 (w787681.w769052 h hG g' 1).v509008,
    ← O.w500710 h hG (w787681.w769052 h hG g 0).v509008 (w787681.w769052 h hG g 1).v509008,
    hg'.line, hg'.w212481]
  have key := Le.v246168 (w012529 h hG) (w012529 h hG)
    (w767388.w649889 h hG (n := j + 1) (Nat.le_succ j)).2.1
  induction s using OnePoint.rec with
  | infty => simp only [w339665, w734374]; rw [w661912]
  | coe s =>
    simp only [w339665, w734374]
    simpa only [nsmul_eq_mul] using congrArg O.w779923 (key s.val (w533845 g))

theorem w838495 (g : w234091 p j) (s) :
    w160238 G g (w442333 ϱ) (w181664 q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.w779923 (w181664 q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (v231836 g s) ⊞₂ ϱ • V' O g := by
  have key := w893720 h hG hq (O.w099306 h hG ϱ) g s
  rwa [w646749 O.Z (w590469 g _), w360789] at key

theorem w957228 (g : w234091 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    v812354 p C (w181664 q (fun E => ϱ • G.up (j + 1) E) g) s ∈ w996485 G g ∧
    O.w779923 (v812354 p C (w181664 q (fun E => ϱ • G.up (j + 1) E) g) s) =
      w344779 O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (w838495 h hG hq g v).1
  refine ⟨(w357961.w080701.w160238.v892529 h hG C mem s).v509008, ?_⟩
  show O.T.w779923.w392085 (v812354 p C _ s) = _
  rw [w687943 h hG O.T C mem s, w996528 C s (fun v _ => (w838495 h hG hq g v).2)]
  exact (v224196 O h hG g).w708455 (fun v _ => w931390 O h hG g hq.w740982 (w590469 g v)) _ s

theorem split (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, w636820 p j (y v)) (s) :
    v812354 p C (fun v => w181664 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      v812354 p C (w181664 q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ v812354 p C y s := by
  have T := v224196 O h hG 1
  have w507001 := fun v => w931390 O h hG 1 hq.w740982 (w590469 (1 : w234091 p j) v)
  have w983981 := fun v w573381 => w708877 O h hG (hy v w573381)
  have w382937 := fun v (_ : v ∈ C) => (w838495 h hG hq 1 v).1
  have my := fun v w573381 => w112935 h hG 1 (hy v w573381)
  have w502479 := fun v w573381 => w160238.box h hG (w382937 v w573381) (my v w573381)
  have e : ∀ v ∈ C, O.w779923 (w181664 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      (O.Z.F γ (v231836 1 v) ⊞₂ O.w779923 (y v)) ⊞₂ ϱ • V' O 1 := fun v w573381 => by
    rw [O.w500710 h hG (w382937 v w573381).v509008 (my v w573381).v509008, (w838495 h hG hq 1 v).2,
      w661912 _ (O.w779923 (y v)), ← T.v084743 (w983981 v w573381) (w507001 v), w661912 (O.w779923 (y v))]
  have fx := w160238.v892529 h hG C w382937 s
  have w971534 := w160238.v892529 h hG C my s
  refine O.w208921 h hG (w160238.v892529 h hG C w502479 s).v509008 (w160238.box h hG fx w971534).v509008 ?_
  rw [O.w500710 h hG fx.v509008 w971534.v509008, (w957228 h hG hq 1 C s).2]
  change O.T.w779923.w392085 _ = _ ⊞₂ O.T.w779923.w392085 _
  rw [w687943 h hG O.T C w502479 s, w687943 h hG O.T C my s, w996528 C s e]
  show _ = _ ⊞₂ v812354 p C (fun v => O.w779923 (y v)) s
  rw [T.w708455 (z := fun v => O.Z.F γ (v231836 1 v) ⊞₂ O.w779923 (y v))
      (fun v w573381 => T.w365343 (w507001 v) (w983981 v w573381)),
    (O.Z.w075728 (w618105 1) hq.w740982 C _ (fun v w573381 => O.w738047 h hG (hy v w573381)) s).1]
  exact ((congrArg (· ⊞₂ _) (w661912 _ _)).trans
    (T.v084743 (T.w844004 w983981 s) (w014851 h hG hq.w740982 1 C s) _)).trans (w661912 _ _)

theorem w821170 (g : w234091 p j) (s) :
    w225675 (w181664 q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 =
      2 * ϱ ^ 2 * (j * v489123 η) + w225675 (O.Z.F γ (v231836 g s)) ^ 2 := by
  rw [← O.w864227, (w838495 h hG hq g s).2]
  exact w144636 h hG g (w931390 O h hG g hq.w740982 (w590469 g s))
    (w139104 h hG hq g · s) ϱ

theorem w496714 (g : w234091 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    w225675 (v812354 p C (w181664 q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * v489123 η) + w225675 (w344779 O γ g C s) ^ 2 := by
  rw [← O.w864227, (w957228 h hG hq g C s).2, w144636 h hG g (w014851 h hG hq.w740982 g C s) fun i =>
    w814126 (O.w043128 h hG g i) (fun v _ =>
      ⟨w139104 h hG hq g i v, (w044525 _ _).trans (O.w977092 h hG hq.w740982 g i (w590469 g v)).2⟩) s]
  push_cast; ring

theorem w265344 (g : w234091 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (v812354 p C (w181664 q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • w181664 q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (w344779 O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (v231836 g s)) := by
  rw [← O.w202994 h hG (w957228 h hG hq g C s).1
      ((w536074 h hG g).1.smul _ _ (w838495 h hG hq g s).1.v509008), (w957228 h hG hq g C s).2,
    O.w827884, (w838495 h hG hq g s).2, w658576 (C.card : ℝ≥0), smul_smul,
    ← O.Z.w306921 hq.w740982 _ (w590469 g s)]
  exact (v224196 O h hG g).w933315 ((v224196 O h hG g).w844004 (fun v _ =>
    w931390 O h hG g hq.w740982 (w590469 g v)) s)
    (w931390 O h hG g (hq.smul h hG (C.card : ℝ≥0)).w740982 (w590469 g s)) _

end w357961.w534253.w357961.w080701.w159237
