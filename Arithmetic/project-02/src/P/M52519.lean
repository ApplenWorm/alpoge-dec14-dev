module

public import P.M45358
public import P.M08575
public import P.M94000

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w159237
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}

theorem w853008 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (u : ℕ → X) :
    w381257 ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  have perm := Finset.toList_insert (a := 0) (s := ({1} : Finset ℕ)) (by simp)
  rw [Finset.toList_singleton] at perm
  rcases List.perm_pair.1 perm with e | e <;> simp [w381257, e, w661912]
abbrev w442333 (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)
private theorem w823618 (ϱ : ℝ≥0) (i : ℕ) : w442333 ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := by
  rcases i with _ | _ | i <;> simp
abbrev v231836 (g : w234091 p j) (s : OnePoint (ZMod p)) : v954643 p := w990774 p (w135277 (v099498 g 0)) (w135277 (v099498 g 1)) s
abbrev w181664 (q y : w583508 W (j + 1)) (g : w234091 p j) : OnePoint (ZMod p) → W.M.F := w501155 q y (w864189 (v099498 g 0)) (w864189 (v099498 g 1))
theorem w590469 (g : w234091 p j) (s) : v231836 g s ≠ 0 := w018845 (w618105 g) s
theorem w160238.w314685 {g : w234091 p j} {β} {u : W.M.F} (hu : w160238 G g β u) : u ∈ w996485 G g := subset_closure ⟨β, hu⟩

variable [W.IsDense] (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G)
abbrev V' (g : w234091 p j) : O.T.N.F := O.G' (v099498 g 0) ⊞₂ O.G' (v099498 g 1)
abbrev w441683 (g : w234091 p j) : O.T.N.F → Prop := w632332 (O.G' (v099498 g 0)) (O.w186092 g 0) (O.G' (v099498 g 1)) (O.w186092 g 1)
include h hG
theorem w012529 : Eqv (G.up (j + 1)) := (hG.w649889 h j.le_succ).1.eqv
theorem v224196 (g : w234091 p j) : v033979 (O.G' (v099498 g 0)) (O.w186092 g 0) (O.G' (v099498 g 1)) (O.w186092 g 1) :=
  ⟨(O.w258524 h hG g 0).1, (O.w258524 h hG g 1).1,
    ((O.w258524 h hG g 0).1.w584887 _).1 ((O.w258524 h hG g 0).2 _ (w840217 (w012529 h hG) g)).1⟩
theorem w931390 (g : w234091 p j) {γ} (hγ : w485894 p γ) {d : v954643 p} (hd : d ≠ 0) : w441683 O g (O.Z.F γ d) :=
  ⟨((O.w258524 h hG g 0).1.w584887 _).1 (O.w977092 h hG hγ g 0 hd).1,
    ((O.w258524 h hG g 1).1.w584887 _).1 (O.w977092 h hG hγ g 1 hd).1⟩
theorem w708877 {y : W.M.F} (hy : w636820 p j y) : w441683 O 1 (O.w779923 y) :=
  ⟨((O.w258524 h hG 1 0).1.w584887 _).1 ((O.w258524 h hG 1 0).2 _ (w636820.v187697 hy 0)).1,
    ((O.w258524 h hG 1 1).1.w584887 _).1 ((O.w258524 h hG 1 1).2 _ (w636820.v187697 hy 1)).1⟩
theorem w099306 (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.w823148 h hG).smul h hG ϱ
private theorem w352895 (g : w234091 p j) : V' O g = O.w779923 (w151294 G g {0, 1}) := by
  rw [w151294, w853008]
  exact (w526243 h hG O.T (w160238.w314685 ((O.w823148 h hG).w414198 h hG g 0))
    (w160238.w314685 ((O.w823148 h hG).w414198 h hG g 1))).2.1.symm
theorem w581719 (g : w234091 p j) : w225675 (V' O g) ^ 2 = 2 * (j * v489123 η) := by
  have one : ∀ i, w225675 (O.G' (v099498 g i)) ^ 2 = j * v489123 η := fun i => by
    have mem := w160238.w314685 ((O.w823148 h hG).w414198 h hG g i)
    rw [← w206583, (w526243 h hG O.T mem mem).2.2, (O.w823148 h hG).w552201 _ (w358161 g i), NNReal.coe_one, one_mul]
  rw [w909958, one, one, ((O.w258524 h hG g 0).2 _ (w840217 (w012529 h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : w583508 W (j + 1)}
theorem w893720 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (g : w234091 p j) (s) : w160238 G g (w442333 ϱ) (w181664 q q' g s) ∧
    O.w779923 (w181664 q q' g s) = O.Z.F γ (v231836 g s) ⊞₂ O.Z.F γ' (v231836 g (v427928 s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', f⟩ := w220750 g s
  have m := hq.w414198 h hG g' 0
  have m' := hq'.w414198 h hG g' 1
  have ind := w618105 g'
  rw [w181664, w501155, ← f.line, ← f.w212481]
  refine ⟨(m.box h hG m').congr h hG (w302057 h hG g' g _ _ f.span ϱ _ _ (w823618 ϱ) (w823618 ϱ)), ?_⟩
  rw [w787681.w779923, (w526243 h hG O.T (w160238.w314685 m) (w160238.w314685 m')).2.1]
  refine (congrArg₂ _ (hq.w610311 h hG (ind.ne_zero 0)) (hq'.w610311 h hG (ind.ne_zero 1))).trans ?_
  refine ((v224196 O h hG g').w703333 (w931390 O h hG g' hq.w740982 (ind.ne_zero 0))
    (w931390 O h hG g' hq'.w740982 (ind.ne_zero 1)) ϱ).trans ?_
  rw [w352895 O h hG, ← w019895 h hG g' g _ _ f.span, ← w352895 O h hG, v231836, v231836, ← f.w863929, ← f.w838710]
  rfl
theorem w838495 (hq : O.Lift ϱ γ q) (g : w234091 p j) (s) :
    w160238 G g (w442333 ϱ) (w181664 q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.w779923 (w181664 q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (v231836 g s) ⊞₂ ϱ • V' O g := by
  simpa only [w646749 _ (w590469 g _), w360789] using w893720 h hG hq (w099306 O h hG ϱ) g s
abbrev w344779 (O : w787681 D η l G) (γ : ℝ → ℝ≥0) (g : w234091 p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := v812354 p C fun v => O.Z.F γ (v231836 g v)
theorem w014851 (hγ : w485894 p γ) (g : w234091 p j) (C) (s) : w441683 O g (w344779 O γ g C s) :=
  (v224196 O h hG g).w844004 (fun v _ => w931390 O h hG g hγ (w590469 g v)) s
theorem w957228 (hq : O.Lift ϱ γ q) (g : w234091 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    v812354 p C (w181664 q (fun E => ϱ • G.up (j + 1) E) g) s ∈ w996485 G g ∧
    O.w779923 (v812354 p C (w181664 q (fun E => ϱ • G.up (j + 1) E) g) s) =
      w344779 O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (w838495 h hG hq g v).1
  refine ⟨w160238.w314685 (w160238.v892529 h hG C mem s), (w687943 h hG O.T C mem s).trans ?_⟩
  rw [w996528 C s fun v _ => (w838495 h hG hq g v).2]
  exact (v224196 O h hG g).w708455 (fun v _ => w931390 O h hG g hq.w740982 (w590469 g v)) ϱ s
theorem split (hq : O.Lift ϱ γ q) (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, w636820 p j (y v)) (s) :
    v812354 p C (fun v => w181664 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      v812354 p C (w181664 q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ v812354 p C y s := by
  have T := v224196 O h hG 1
  have w382937 := fun v => (w838495 h hG hq 1 v).1
  have my := fun v w573381 => w112935 h hG 1 (hy v w573381)
  have w502479 := fun v w573381 => (w382937 v).box h hG (my v w573381)
  have w507001 := fun v => w931390 O h hG 1 hq.w740982 (w590469 (1 : w234091 p j) v)
  have w983981 := fun v w573381 => w708877 O h hG (hy v w573381)
  obtain ⟨mem, w482450⟩ := w957228 h hG hq 1 C s
  have mem' := w160238.w314685 (w160238.v892529 h hG C my s)
  have label : ∀ v ∈ C, O.w779923 (w181664 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      O.Z.F γ (v231836 (1 : w234091 p j) v) ⊞₂ O.w779923 (y v) ⊞₂ ϱ • V' O 1 := fun v w573381 => by
    rw [w787681.w779923, (w526243 h hG O.T (w160238.w314685 (w382937 v)) (w160238.w314685 (my v w573381))).2.1, w661912,
      w661912 (O.Z.F γ _), T.v084743 (w983981 v w573381) (w507001 v)]
    exact congrArg _ (w838495 h hG hq 1 v).2
  refine dist_eq_zero.1 ((w526243 h hG O.T (w160238.w314685 (w160238.v892529 h hG C w502479 s))
    ((w536074 h hG 1).1.box _ mem _ mem')).1.symm.trans (dist_eq_zero.2 ?_))
  rw [w687943 h hG O.T C w502479 s, w996528 C s label, T.w708455 (fun v w573381 => T.w365343 (w507001 v) (w983981 v w573381)),
    (O.Z.w075728 (w618105 1) hq.w740982 C _ (fun v w573381 => O.w738047 h hG (hy v w573381)) s).1,
    (w526243 h hG O.T mem mem').2.1, w687943 h hG O.T C my s, w661912 (O.T.w779923.w392085 (v812354 p C _ s)),
    w661912 (v812354 p C _ s),
    T.v084743 (T.w844004 w983981 s) (w014851 h hG hq.w740982 1 C s)]
  exact congrArg _ w482450.symm
private theorem w602561 {g : w234091 p j} {u : W.M.F} (mem : u ∈ w996485 G g) {x : O.T.N.F} {c : ℝ≥0}
    (e : O.w779923 u = x ⊞₂ c • V' O g) (hx : w441683 O g x) (w775305 : ∀ i, w135277 (v099498 g i) ≠ 0 → w530770 x (O.G' (v099498 g i)) = 0) :
    w225675 u ^ 2 = 2 * c ^ 2 * (j * v489123 η) + w225675 x ^ 2 := by
  rw [← w206583, ← (w526243 h hG O.T mem mem).2.2, w206583, ← w787681.w779923, e, w909958, w659468,
    (v224196 O h hG g).w554839 hx.1, w775305 0 ((w618105 g).ne_zero 0), w775305 1 ((w618105 g).ne_zero 1), w889675, mul_pow,
    w581719 O h hG]
  ring
private theorem w026545 (hγ : w485894 p γ) {d : v954643 p} (hd : d ≠ 0) {a : w617383 p j} (ha : w135277 a ≠ 0) :
    w530770 (O.Z.F γ d) (O.G' a) = 0 := (w044525 _ _).trans (((O.w223809 h hG ha).w740982 hγ).1 _ hd)
theorem w821170 (hq : O.Lift ϱ γ q) (g : w234091 p j) (s) :
    w225675 (w181664 q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 = 2 * ϱ ^ 2 * (j * v489123 η) + w225675 (O.Z.F γ (v231836 g s)) ^ 2 :=
  w602561 h hG (w160238.w314685 (w838495 h hG hq g s).1) (w838495 h hG hq g s).2
    (w931390 O h hG g hq.w740982 (w590469 g s)) fun _ => w026545 h hG hq.w740982 (w590469 g s)
theorem w496714 (hq : O.Lift ϱ γ q) (g : w234091 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    w225675 (v812354 p C (w181664 q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * v489123 η) + w225675 (w344779 O γ g C s) ^ 2 := by
  obtain ⟨mem, w482450⟩ := w957228 h hG hq g C s
  exact_mod_cast w602561 h hG mem w482450 (w014851 h hG hq.w740982 g C s) fun i hi =>
    w814126 (O.w258524 h hG g i).1 (fun v _ => ⟨w026545 h hG hq.w740982 (w590469 g v) hi,
      (w044525 _ _).trans (O.w977092 h hG hq.w740982 g i (w590469 g v)).2⟩) s
theorem w265344 (hq : O.Lift ϱ γ q) (g : w234091 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (v812354 p C (w181664 q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • w181664 q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (w344779 O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (v231836 g s)) := by
  obtain ⟨mem, w482450⟩ := w957228 h hG hq g C s
  obtain ⟨mem', label⟩ := w838495 h hG hq g s
  rw [← (w526243 h hG O.T mem (w160238.w314685 (mem'.smul h hG _))).1, O.T.w827884, ← w787681.w779923, ← w787681.w779923, w482450, label,
    w658576 _ (O.Z.F γ _), smul_smul, ← O.Z.w306921 hq.w740982 _ (w590469 g s)]
  exact (v224196 O h hG g).w933315 (w014851 h hG hq.w740982 g C s)
    (w931390 O h hG g (hq.w740982.smul _) (w590469 g s)) _

end w357961.w080701.w159237
