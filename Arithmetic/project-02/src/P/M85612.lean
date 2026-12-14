module

public import P.M62067

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w356819
open v879065
variable {A B ι : Type} [Fintype ι] {c : ι → v879065 A} {e : v879065 (ι × A)}

theorem w891432 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, w344779 (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, e.v764731 (n i y) ≤ (c i).v764731 y)
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2) (r : ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr : ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (w283160 : ∀ l, ι → e.X l)
    (hbl : ∀ l, e.d l = 0 ∨ ∀ i j, w283160 l i = w283160 l j) (hn : ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = w283160 l i) :
    e.Loc (w683382 c) := by
  refine Loc.w720720 n hT hw (J := (Σ i, (c i).L) ⊕ e.L) (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = w283160 l (x' none)) ?_
    fun i y x => ⟨fun h => funext fun l => ?_, ?_⟩
  · rintro (q | l) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ (fun (a : e.X (g q)) (o : Option _) => ∀ v, o = some v → a = r q v) (h (g q) rfl)
        (h' (some q) (hd q).symm)
    · refine congrArg₂ (· → ·) (forall_congr fun q => propext (imp_congr_right fun hq => ?_))
        (congrArg₂ (· = ·) (h l rfl) ?_)
      · rw [h' (some q) ((hd q).symm.trans (congrArg e.d hq))]
      · exact (hbl l).elim (fun h0 => congrArg (w283160 l) (h' none h0.symm)) fun hb => hb _ _
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (h (.inl ⟨i, l'⟩) _ (w711972 y l')).trans (hr i y l').symm
    · refine (h (.inr l) fun ⟨j, l'⟩ hq => w848586 y ?_ l').trans (hn i y l (not_exists.1 hl)).symm
      rintro rfl
      exact hl ⟨l', hq⟩
  · rintro rfl (⟨j, l⟩ | l)
    · intro v w573381
      by_cases hj : j = i
      · subst hj
        obtain rfl : y l = v := Option.some.inj ((w711972 y l).symm.trans w573381)
        exact hr j y l
      · cases (w848586 y hj l).symm.trans w573381
    · intro h
      exact hn i y l fun l' hl => by cases (w711972 y l').symm.trans (h ⟨i, l'⟩ hl)

theorem w595254 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, w344779 (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, (c i).v764731 y ≤ e.v764731 (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (w683382 c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (w683382 c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = v602423 c i y) : (w683382 c).Loc e := by
  refine Loc.v309051 (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (w801482 (w683382 c).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_) fun _ _ => funext_iff)
    (fun ω x => by simp only [hn, w147781]) fun ω x y _ h => ?_
  · simp only [hφ o x x' h', h o rfl]
  · obtain rfl := (w154526.1 h).trans (hn _ _)
    exact (w230208 y).trans_le (hw _ y)

theorem w974536 (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, w344779 (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, (c i).v764731 y ≤ e.v764731 (n i y))
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2) (ρ : ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ : ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀ : e.L} (h₀ : e.d l₀ = 0) :
    (w683382 c).Loc (e.w501155 id Prod.fst e.d) := by
  classical
  refine w595254 (e := e.w501155 id Prod.fst e.d) (fun i y => Sum.rec (n i y) fun _ => i) (fun ω x => ?_)
    (fun i y => (hw i y).trans (w774410 e id Prod.fst e.d (Sum.rec (n i y) fun _ => i)).ge)
    (fun x => Option.rec (x (.inr l₀)) fun q => if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    ?_ fun i y => (w404492 _).2 ⟨rfl, fun j l hj => ite_eq_right hj.symm,
      fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((w171781 _ _).symm.trans (congrArg w344779 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rintro (_ | q) x x' h
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i : ι) (v : e.X (g q)) => if i = q.1 then ρ q v else none) (h (.inr (g q)) (hd q))
        (h (.inl (g q)) (hd q))

theorem w833860 (idx : (∀ l, e.X l) → ι) (hi : ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h : ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1) : (e.w501155 id Prod.fst fun _ : Unit => 0).Loc e := by
  refine Loc.w757327 (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => w344779 (x (.inr ()) = idx fun l => x (.inl l)))
    (w509897.v509008 (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, hi _ _ fun l hl => h (.inl l) hl])
    (fun ω x => ?_) fun _ x _ => (w774410 e id Prod.fst (fun _ : Unit => 0) x).le
  by_cases h0 : e.T ω (fun l => x (.inl l)) = 0
  · exact (mul_eq_zero_of_right _ h0).trans (mul_eq_zero_of_right _ h0).symm
  · rw [h _ _ h0]
    exact congrArg (w344779 · * _) (propext Unique.forall_iff)

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → v879065 A) (a' : ι' → v879065 B)

def w050333 : v879065 ((ι × ι') × A × B) :=
  ((w683382 a).mul (w683382 a')).v663963 fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

private def w939326 (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) : ∀ l, (w050333 a a').X l :=
  Sum.rec (v602423 a p.1 fun l => y (.inl l)) (v602423 a' p.2 fun l => y (.inr l))

private def w453569 : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (w050333 a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem w364918 (ω x) : (w050333 a a').T ω x =
    ∑ y, w344779 (x = w939326 a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (w147781 ..) (w147781 ..)).trans
    ((w968454 (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans (sum_congr rfl fun y _ => ?_))
  refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((w171781 ..).symm.trans (congrArg w344779 (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

private theorem w974665 (p y) : (w050333 a a').v764731 (w939326 a a' p y) = ((a p.1).mul (a' p.2)).v764731 y :=
  (w974871 (w683382 a) (w683382 a') _).trans ((congrArg₂ (· + ·) (w230208 _) (w230208 _)).trans (w974871 ..).symm)

private theorem w543198 (q) : (w050333 a a').d (w453569 a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl

theorem w427137 : (w050333 a a').Loc (w683382 fun p : ι × ι' => (a p.1).mul (a' p.2)) := by
  refine w891432 (w939326 a a') (w364918 a a') (fun p y => (w974665 a a' p y).le) (w453569 a a')
    (w543198 a a') (fun | ⟨_, .inl _⟩ => some | ⟨_, .inr _⟩ => some) ?_
    (fun | .inl none => Prod.fst | .inr none => Prod.snd | .inl (some _) => fun _ => none
         | .inr (some _) => fun _ => none) ?_ ?_
  · rintro p y (l | l)
    exacts [w711972 _ l, w711972 _ l]
  · rintro ((_ | q) | (_ | q))
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl, Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro ⟨i, i'⟩ y ((_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)) h
    · rfl
    · exact w848586 _ (by rintro rfl; exact h (.inl l) rfl) l
    · rfl
    · exact w848586 _ (by rintro rfl; exact h (.inr l) rfl) l

theorem w165282 : (w683382 fun p : ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((w050333 a a').w501155 id Prod.fst (w050333 a a').d) := by
  refine w974536 (w939326 a a') (w364918 a a') (fun p y => (w974665 a a' p y).ge) (w453569 a a')
    (w543198 a a') (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) ?_ (l₀ := .inl none) rfl
  rintro p y (l | l)
  exacts [w711972 _ l, w711972 _ l]

theorem w721860 : ((w050333 a a').w501155 id Prod.fst fun _ : Unit => 0).Loc (w050333 a a') :=
  w833860 (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ h => Prod.ext
      (not_not.1 fun hx => left_ne_zero_of_mul h (w503394 hx))
      (not_not.1 fun hx => right_ne_zero_of_mul h (w503394 hx))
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
  refine (prod_congr rfl fun p _ => w147781 a (ω.1 p, ω.2 p) fun l => x ⟨p, l⟩).trans ((Fintype.prod_sum _).trans ?_)
  refine Eq.symm (Fintype.sum_equiv (M := ℚ) (Equiv.piCurry fun p => (a (ω.1 p)).X) _ _ fun y => ?_)
  refine Eq.symm (prod_mul_distrib.trans (congrArg (· * _) ((w091010 _).symm.trans (congrArg w344779 ?_))))
  exact propext ⟨fun h => funext fun l => congrFun (h l.1) l.2, fun h p => h ▸ rfl⟩

omit [DecidableEq P] in
private theorem w748110 (f : P → ι) (y) : (w432519 a P).v764731 (w327703 a f y) = (v879065.v361912 fun p => a (f p)).v764731 y :=
  (w856518 (fun _ : P => w683382 a) (w327703 a f y)).trans
    ((sum_congr rfl fun p _ => w230208 fun l' => y ⟨p, l'⟩).trans (w856518 (fun p => a (f p)) y).symm)

theorem w885217 : (w432519 a P).Loc (w683382 fun f : P → ι => v879065.v361912 fun p => a (f p)) := by
  refine w891432 (w327703 a) (w379218 a) (fun f y => (w748110 a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ => some) (fun f y l => w711972 _ l.2)
    (fun | ⟨p, none⟩ => fun f => f p | ⟨_, some _⟩ => fun _ => none) ?_ ?_
  · rintro ⟨p, _ | q⟩
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro f y ⟨p, _ | ⟨j, l⟩⟩ h
    · rfl
    · exact w848586 _ (fun hj => by obtain rfl : j = f p := hj; exact h ⟨p, l⟩ rfl) l
end pi

end w357961.v174784.w356819
