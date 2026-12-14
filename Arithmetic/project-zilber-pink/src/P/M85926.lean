module

public import P.M54107
public import P.M63593
public import P.M34604

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.v287214

variable {F F' : Flat} {I : Finset w656522} {x : w142571 w656522} {r : w879198 (v735472 I) (v735472 I)}

theorem w091436.v772921 {r₀ : w879198 (w142571 w656522) (w142571 w656522)} (h : w091436 F F' I r)
    (h₀ : w375746 F r₀) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (w142571 w656522))
    (a : ι → Tag (w142571 w656522)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, w338030 I (b k).c) (ha : ∀ i, w338030 I (a i).c) :
    r.N (Tag.map (w972127 I) ∘ b) (Tag.map (w972127 I) ∘ a) m = r₀.N b a m := by
  apply NNReal.coe_injective
  refine tendsto_nhds_unique (h _ _ m) ?_
  refine ((h₀ I b a m hb ha).comp w643280).congr fun z =>
    w465261 one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, w262067 (hb k), one_mul]
    exact w759140 _
  · simp only [Function.comp, Tag.map, one_mul]
    exact w290393 (w136838 (w337419 (ha i) z)) _

theorem w091436.w821800 (hF : F.w735106) (h : w091436 F F' I r) (p : w874342 I) :
    r.w173425 (.inr p) (w972127 I w142571.v665726) :=
  w180259.w821800 F one_pos @h w840086 (.of_forall fun z => (w990066 z).2) (w191731 hF p)

theorem w091436.w339146 (h : w091436 F F' I r) (p : w874342 I) (hx : w338030 I x) :
    Tendsto (fun z : ℕ × v061018 => (v908891 1 (w002935 F I (.inr p) z) (w928243 I z.2.2.2 x)).ex F 1)
      w542889 (𝓝 (r.v122109 ⟨.inr p, 0⟩ ⟨w972127 I x, 0⟩)) :=
  (w180259.v122109 F @h _ _).congr fun z => w227563 one_pos (w759140 _) (w337419 hx z)

theorem w643028 {ϑ p : ℝ} (hp : p < ϑ) :
    ∀ᶠ n : ℕ in atTop, p < ϑ ^ (1 + (1 / (n + 1) : ℝ)) := by
  have e : Tendsto (fun n : ℕ => ϑ ^ (1 + (1 / (n + 1) : ℝ))) atTop
      (𝓝 (ϑ ^ (1 : ℝ))) := by
    refine tendsto_const_nhds.rpow ?_ (Or.inr one_pos)
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  exact (Real.rpow_one ϑ ▸ e).eventually_const_lt hp

theorem w091436.target (hF : F.w735106) (h : w091436 F F' I r) (hx : w338030 I x)
    (hσ : 0 < w894781 I x) (w573381 : w495768 F I x) (b : ℝ) :
    w266022 r (w972127 I w142571.v665726) (fun y => w972127 I (w745815 x y)) (w894781 I x) b
      (w200408 I x b) := by
  rw [w957936 hx hσ]
  constructor
  · exact w091436.w821800 hF @h _
  · intro y hy
    refine le_of_forall_gt_imp_ge_of_dense fun q hq => le_of_tendsto
      (w091436.w339146 @h _ (hx.w745815 y)) (w178602 fun m => .of_forall fun n => ?_)
    exact w451449 hF hx hσ w573381 (w780677 n).1 (w780677 m) hy hq
  · refine le_of_forall_lt_imp_le_of_dense fun q hq => ?_
    rw [w902887]
    refine ge_of_tendsto (w091436.w339146 @h _ (w356567 I))
      (w178602 fun m => (w643028 hq).mono fun n hn => ?_)
    filter_upwards [w562128 hF hx hσ w573381 (w780677 n).1 (w780677 m) hn]
      with Ξ w943557
    filter_upwards [w943557] with j hj
    exact hj.trans_eq (w227563 one_pos (w759140 _) (w136838 w328008))

theorem w317849 {C R : Type} {r : w879198 C R} {c₀ u : C} {pr : ℝ → R} {σ b : ℝ}
    (hσ : 0 < σ) (h : w266022 r.v388146 c₀ pr σ (-b) u) : w042823 r c₀ pr σ b u :=
  ⟨w141786.w173425.w883354 h.below,
    fun y hy => by simpa only [w397752, mul_neg] using h.kill y hy,
    (w384770 hσ b).trans (h.mass.trans_eq (w397752 r _ _))⟩

def w749219 (F : Flat) (I : Finset w656522) : Option (w874342 I) → ∀ σ : v061018, v879065 (w731238 I σ.2.2)
  | none, _ => v879065.v425603 _
  | some p, σ => (w032579 F I p σ).v388146

def w870159 (I : Finset w656522) (o : Option (w874342 I)) : v735472 I := o.elim (w972127 I w142571.v665726) .inr

theorem w333860 (I : Finset w656522) :
    ∀ᶠ σ in (v668078 : Filter v061018), Nonempty (w731238 I σ.2.2) :=
  (w413893.eventually_ge_atTop #I).mono fun _ => w731238.v221347

theorem w464016 : w305079 (v668078 : Filter v061018) (w749219 F I)
  | none => ⟨0, .of_forall fun _ => by simp [w749219, v879065.w570589, v879065.v425603]⟩
  | some p => by simpa only [w749219, v879065.w351101] using w488374 p

theorem w540928 (hm : w012116 F F') (hF' : F'.w735106) :
    w900533 F (v668078 : Filter v061018) (w749219 F' I)
      fun (_ : Unit) σ => v879065.v425603 (w731238 I σ.2.2) := by
  intro c _
  refine ⟨1, fun η hη => ?_⟩
  filter_upwards [w413893.eventually_ge_atTop #I] with σ hσ
  have := w731238.v221347 hσ
  cases c with
  | none =>
    exact (w227563 one_pos (v879065.w967461 η) (v879065.w967461 η)).trans_le
      (w465424 F zero_le_one 1).le
  | some p =>
    rw [w749219, ← w125658, w536594 hm]
    refine (w624469 one_pos (w125605 hF' hη.1.le _ hσ).le _).trans ?_
    exact (w227563 one_pos (w759140 _) (w240184 (v879065.w967461 η))).trans_le
      (w465424 F' zero_le_one 1).le

theorem w164590 (c : Option (w874342 I)) (z : ℕ × v061018) :
    (w449032 F I (w870159 I c) z).Eqv (w836529 (w749219 F I) c z) := by
  cases c with
  | none => exact w104452 (w023597 z) (w136838 (v879065.w967461 _))
  | some p => rw [w836529, w749219, ← w125658]; exact w759140 _

private theorem w091436.w341740 (hm : w012116 F F') (hF' : F'.w735106) (h : w091436 F F' I r)
    (p : w874342 I) : r.w170130 (.inr p) (w972127 I w142571.v665726) :=
  w141786.w173425.w883354 (w091436.w821800 hF' (w091436.v388146 hm @h) p)

theorem w091436.w088060 (hm : w012116 F F') (hF : F.w735106) (hF' : F'.w735106)
    (h : w091436 F F' I r) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → v735472 I) (v : Matrix ρ ι ℚ) {c : ℝ} (hc : 0 ≤ c) (ha : ∀ i, ∃ o, w870159 I o = a i) :
    (r.N (fun _ : ρ => ⟨w972127 I w142571.v665726, 0⟩)
        (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨w972127 I w142571.v665726, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨w972127 I w142571.v665726, 0⟩) (fun i => ⟨a i, 0⟩) v
        + Fintype.card ρ := by
  choose o ho using ha
  obtain rfl : a = fun i => w870159 I (o i) := funext fun i => (ho i).symm
  let r' : w879198 (Option (w874342 I)) Unit :=
    r.pull (Tag.v878620 (w870159 I)) (Tag.v878620 fun _ => w972127 I w142571.v665726)
  have hrk : w180259 F (A := fun z : ℕ × v061018 => w731238 I z.2.2.2) w542889 1
      (w836529 (w749219 F' I)) (fun _ _ => v879065.v425603 _) r' :=
    w180259.congr F one_pos (w180259.pull F @h (w870159 I) fun _ : Unit => w972127 I w142571.v665726)
      (fun c => .of_forall (w164590 c)) fun _ => .of_forall w990066
  have below : ∀ c, r'.w170130 c none := by
    rintro (_ | p) ι κ _ _ b a m t
    · exact le_rfl
    · have e : ∀ c, Tag.v878620 (w870159 I) ∘ (fun o : Option ι => o.elim ⟨c, t⟩ a) =
          fun o => o.elim ⟨w870159 I c, t⟩ (Tag.map (w870159 I) ∘ a) := by
        intro c; funext o; cases o <;> rfl
      simp only [r', w141786.pull, e]
      exact w091436.w341740 hm hF' @h p _ _ m t
  have pure := w734167 hF (w333860 I) w464016 (w540928 hm hF')
    (c₀ := none) (.of_forall fun _ => w759140 _) @hrk below o v hc
  simp only [r', w141786.pull, Sum.comp_elim] at pure
  exact pure

theorem w418958 {C R κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] {r : w879198 C R}
    {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ ρ ℚ} {c : ℝ}
    (h : (r.v388146.N (fun _ : ρ => ⟨c₀, 0⟩)
        (Sum.elim (fun k => ⟨b k, c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (Matrix.fromCols v.transpose 1) : ℝ) =
      (Real.exp c - 1) * r.v388146.N (fun _ : ρ => ⟨c₀, 0⟩) (fun k => ⟨b k, 0⟩) v.transpose
        + Fintype.card ρ) :
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (fun _ : ρ => ⟨c₀, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) v
        + Fintype.card ρ := by
  rw [r.w703749, r.w703749, Sum.comp_elim, Matrix.transpose_fromCols, Matrix.transpose_transpose,
    Matrix.transpose_one] at h
  simpa only [Function.comp_def, Tag.v480196, neg_zero] using h

theorem w697686 {c : v735472 I} {g : ℝ → ℝ}
    (h : c = w972127 I w142571.v665726 ∨ ∃ x b, w338030 I x ∧ 0 < w894781 I x ∧ c = w200408 I x (g b)) :
    ∃ o, w870159 I o = c := by
  obtain rfl | ⟨x, b, hx, hσ, rfl⟩ := h
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨(x, g b), hx, hσ⟩, (w957936 hx hσ _).symm⟩

structure v232698 (F F' : Flat) (r₀ : w879198 (w142571 w656522) (w142571 w656522)) : Prop where
  mirror : w012116 F F'
  w475112 : F.w735106
  w912898 : F'.w735106
  w374135 : w375746 F r₀
  w027661 : w333854 r₀

variable {r₀ : w879198 (w142571 w656522) (w142571 w656522)} (S : v232698 F F' r₀) (h : w091436 F F' I r)
include S h

theorem v232698.v466245 (x : w142571 w656522) (b : ℝ) (hx : w338030 I x) (hσ : 0 < w894781 I x) :
    w042823 r (w972127 I w142571.v665726) (fun y => w972127 I (w745815 x y)) (w894781 I x) b
      (w200408 I x (-b)) :=
  w317849 hσ <| w091436.target S.w912898 (w091436.v388146 S.mirror @h) hx hσ
    (w591986 S.mirror S.w374135 S.w027661 hx) (-b)

theorem v232698.target (x : w142571 w656522) (b : ℝ) (hx : w338030 I x) (hσ : 0 < w894781 I x) :
    w266022 r (w972127 I w142571.v665726) (fun y => w972127 I (w745815 x y)) (w894781 I x) b (w200408 I x b) :=
  w091436.target S.w475112 @h hx hσ (w977102 S.w374135 S.w027661 hx) b

omit S h in
def v232698.v075329 (S : v232698 F F' r₀) (h : w091436 F F' I r) (hs : r.w633124) :
    w448677 r₀ I where
  C := v735472 I
  R := v735472 I
  r := r
  pc := w972127 I
  pr := w972127 I
  w592866 x b := w200408 I x (-b)
  sτ := w200408 I
  w017790 := hs
  agree := w091436.v772921 @h S.w374135
  source := S.v466245 @h
  target := S.target @h
  w088060 a v _ hc ha :=
    w091436.w088060 S.mirror S.w475112 S.w912898 @h a v hc fun i => w697686 (ha i)
  w185196 b v _ hc hb := w418958 (w091436.w088060 S.mirror.symm S.w912898 S.w475112
    (w091436.v388146 S.mirror @h) b v.transpose hc fun k => w697686 (g := id) (hb k))

end w357961.v174784.v287214
