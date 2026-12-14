module

public import P.M62067

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w356819
open v879065
variable {A B ι : Type} [Fintype ι] {c : ι → v879065 A} {e : v879065 (ι × A)}

theorem w891432 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, w344779 (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, e.v764731 (n i y) ≤ (c i).v764731 y)
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2)
    (r : ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr : ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (w283160 : ∀ l, ι → e.X l)
    (hbl : ∀ l, e.d l = 0 ∨ ∀ i j, w283160 l i = w283160 l j)
    (hn : ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = w283160 l i) :
    e.Loc (w683382 c) := by
  refine Loc.w720720 n hT hw (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = w283160 l (x' none))
    (fun j x₁ x₂ x₁' x₂' h h' => ?_) fun i y x => ⟨fun H => funext fun l => ?_, ?_⟩
  · rcases j with q | l
    · simp only [Sum.elim_inl, h (g q) rfl, h' (some q) (hd q).symm]
    · have eq (q) (hq : g q = l) := h' (some q) ((hd q).symm.trans (congrArg e.d hq))
      have w779527 := (hbl l).elim (fun h0 => congrArg (w283160 l) (h' none h0.symm)) fun hc => hc _ _
      simp only [Sum.elim_inr, h l rfl, w779527]
      exact propext (imp_congr (forall₂_congr fun q hq => by rw [eq q hq]) Iff.rfl)
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (H (.inl ⟨i, l'⟩) (y l') (w711972 y l')).trans (hr i y l').symm
    · push_neg at hl
      exact (H (.inr l) fun ⟨j, l'⟩ hq =>
        w848586 y (fun hj => by subst hj; exact hl l' hq) l').trans (hn i y l hl).symm
  · rintro rfl (⟨j, l⟩ | l)
    · intro v w573381
      by_cases hj : j = i
      · subst hj
        obtain rfl := Option.some.inj ((w711972 y l).symm.trans w573381)
        exact hr _ y l
      · simp [w848586 y hj l] at w573381
    · exact fun H => hn i y l fun l' hl' =>
        Option.some_ne_none _ ((w711972 y l').symm.trans (H _ hl'))

theorem w595254 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, w344779 (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).v764731 y ≤ e.v764731 (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (w683382 c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (w683382 c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = v602423 c i y) : (w683382 c).Loc e := by
  refine Loc.v309051 (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (w801482 (w683382 c).d (fun o x x' => x o = φ x' o) (fun o x₁ x₂ x₁' x₂' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hn, w147781]) fun ω x y _ h => ?_
  · simp only [h o rfl, hφ o x₁' x₂' h']
  · obtain rfl := (w154526.1 h).trans (hn _ _)
    exact (w230208 y).trans_le (hw _ y)

theorem w974536 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, w344779 (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).v764731 y ≤ e.v764731 (n i y))
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2)
    (ρ : ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ : ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀ : e.L} (h₀ : e.d l₀ = 0) :
    (w683382 c).Loc (e.w501155 id Prod.fst e.d) := by
  classical
  let m (i) (y : ∀ l, (c i).X l) : ∀ l, (e.w501155 id Prod.fst e.d).X l := Sum.rec (n i y) fun _ => i
  refine w595254 m (fun ω x => ?_)
    (fun i y => (hw i y).trans_eq (w774410 _ _ _ _ (m i y)).symm)
    (fun x => Option.rec (x (.inr l₀)) fun q =>
      if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    (fun o x x' h => ?_) fun i y => (w404492 _).2
      ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans
      (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((w171781 _ _).symm.trans
      (congrArg w344779 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rcases o with _ | q
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i : ι) (v : e.X (g q)) => if i = q.1 then ρ q v else none)
        (h (.inr (g q)) (hd q)) (h (.inl (g q)) (hd q))

theorem w833860 (idx : (∀ l, e.X l) → ι)
    (hi : ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h : ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1) : (e.w501155 id Prod.fst fun _ : Unit => 0).Loc e := by
  refine Loc.w757327 (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => w344779 (x (.inr ()) = idx fun l => x (.inl l)))
    (w509897.v509008 (z := 0) fun x₁ x₂ _ _ h _ => by
      simp only [h (.inr ()) rfl, hi _ _ fun l => h (.inl l)])
    (fun ω x => ?_) fun _ x _ => (w774410 _ _ _ _ x).le
  show _ * e.T ω _ = _
  by_cases h0 : e.T ω (fun l => x (.inl l)) = 0
  · rw [h0, mul_zero, mul_zero]
  · exact congrArg (· * _) (congrArg w344779 (propext
      ⟨fun H => (H ()).trans (h ω _ h0).symm, fun H _ => H.trans (h ω _ h0)⟩))

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → v879065 A) (a' : ι' → v879065 B)

def w050333 : v879065 ((ι × ι') × A × B) :=
  ((w683382 a).mul (w683382 a')).v663963 fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

private def w939326 (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) :
    ∀ l, (w050333 a a').X l :=
  Sum.rec (v602423 a p.1 fun l => y (.inl l)) (v602423 a' p.2 fun l => y (.inr l))

private def w453569 : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (w050333 a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem w364918 (ω x) : (w050333 a a').T ω x =
    ∑ y, w344779 (x = w939326 a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (w147781 ..) (w147781 ..)).trans
    ((w968454 (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans
      (sum_congr rfl fun y _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)))
  refine (w171781 _ _).symm.trans (congrArg w344779 (propext
    ⟨fun h => funext (Sum.rec (congrFun h.1) (congrFun h.2)), ?_⟩))
  rintro rfl
  exact ⟨rfl, rfl⟩

private theorem w974665 (p y) :
    (w050333 a a').v764731 (w939326 a a' p y) = ((a p.1).mul (a' p.2)).v764731 y :=
  (v879065.w974871 (w683382 a) (w683382 a') _).trans ((congrArg₂ (· + ·) (w230208 _) (w230208 _)).trans
    (v879065.w974871 _ _ y).symm)

private theorem w543198 (q) :
    (w050333 a a').d (w453569 a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl

theorem w427137 : (w050333 a a').Loc (w683382 fun p : ι × ι' => (a p.1).mul (a' p.2)) := by
  refine w891432 (w939326 a a') (w364918 a a') (fun p y => (w974665 a a' p y).le)
    (w453569 a a') (w543198 a a')
    (fun q v => match q, v with | ⟨_, .inl _⟩, v => some v | ⟨_, .inr _⟩, v => some v)
    (fun i y l => by rcases l with l | l <;> exact w711972 _ l)
    (fun l i => match l with
      | .inl none => i.1 | .inr none => i.2 | .inl (some _) => none | .inr (some _) => none)
    (fun l => match l with
      | .inl none | .inr none => .inl rfl
      | .inl (some _) | .inr (some _) => .inr fun _ _ => rfl) fun i y l h => ?_
  rcases l with (_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)
  exacts [rfl, w848586 _ (fun hj => by subst hj; exact h (.inl l) rfl) l, rfl,
    w848586 _ (fun hj => by subst hj; exact h (.inr l) rfl) l]

theorem w165282 : (w683382 fun p : ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((w050333 a a').w501155 id Prod.fst (w050333 a a').d) := by
  refine w974536 (w939326 a a') (w364918 a a') (fun p y => (w974665 a a' p y).ge)
    (w453569 a a') (w543198 a a')
    (fun q v => match q, v with | ⟨_, .inl _⟩, v => v | ⟨_, .inr _⟩, v => v)
    (fun i y l => by rcases l with l | l <;> exact w711972 _ l) (l₀ := .inl none) rfl

theorem w721860 :
    ((w050333 a a').w501155 id Prod.fst fun _ : Unit => 0).Loc (w050333 a a') :=
  w833860 (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ hx => Prod.ext
      (congrFun (w513030 (left_ne_zero_of_mul hx)).choose_spec none)
      (congrFun (w513030 (right_ne_zero_of_mul hx)).choose_spec none)
end mul

section pi
variable {P : Type} [Fintype P] [DecidableEq P] (a : ι → v879065 A)

def w432519 (P : Type) [Fintype P] : v879065 ((P → ι) × (P → A)) :=
  (v879065.v361912 fun _ : P => w683382 a).v663963 fun ω p => (ω.1 p, ω.2 p)

omit [DecidableEq P] in
private def w327703 (f : P → ι) (y : ∀ l, (v879065.v361912 fun p => a (f p)).X l) : ∀ l, (w432519 a P).X l :=
  fun l => v602423 a (f l.1) (fun l' => y ⟨l.1, l'⟩) l.2

omit [DecidableEq P] in
private theorem w379218 (ω : (P → ι) × (P → A)) (x) : (w432519 a P).T ω x =
    ∑ y, w344779 (x = w327703 a ω.1 y) * (v879065.v361912 fun p => a (ω.1 p)).T ω.2 y := by
  classical
  refine (prod_congr rfl fun p _ => w147781 a _ _).trans ((Fintype.prod_sum _).trans
    (Fintype.sum_equiv (Equiv.piCurry _).symm _ _ fun Y => ?_))
  refine prod_mul_distrib.trans (congrArg (· * _) ((w091010 _).symm.trans (congrArg w344779
    (propext ⟨fun H => funext fun l => congrFun (H l.1) l.2, ?_⟩))))
  rintro rfl p
  rfl

omit [DecidableEq P] in
private theorem w748110 (f : P → ι) (y) :
    (w432519 a P).v764731 (w327703 a f y) = (v879065.v361912 fun p => a (f p)).v764731 y :=
  (v879065.w856518 (fun _ : P => w683382 a) (w327703 a f y)).trans
    ((sum_congr rfl fun p _ => w230208 fun l => y ⟨p, l⟩).trans (v879065.w856518 _ y).symm)

theorem w885217 : (w432519 a P).Loc (w683382 fun f : P → ι => v879065.v361912 fun p => a (f p)) := by
  refine w891432 (w327703 a) (w379218 a) (fun f y => (w748110 a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ v => some v)
    (fun _ _ l => w711972 _ l.2)
    (fun l f => match l with | ⟨p, none⟩ => f p | ⟨_, some _⟩ => none)
    (fun l => match l with | ⟨_, none⟩ => .inl rfl | ⟨_, some _⟩ => .inr fun _ _ => rfl)
    fun f y l h => ?_
  rcases l with ⟨p, _ | ⟨j, l⟩⟩
  exacts [rfl, w848586 _ (fun (hj : j = f p) => by subst hj; exact h ⟨p, l⟩ rfl) l]
end pi

end w357961.v174784.w356819
