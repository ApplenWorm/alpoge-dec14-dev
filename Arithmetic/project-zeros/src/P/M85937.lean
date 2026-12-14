module

public import P.M40072
public import P.M53265

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace w357961.v174784.w114273
variable {ρ κ Ω Ω' M : Type} {E : Finset ℝ}

abbrev w034878 (κ : Type) (E : Finset ℝ) (Ω : Type) : Type := Option (κ × E) → Setoid Ω

def w915689 : Option (κ × E) → w992292 E
  | none => .inl true
  | some q => .inr q.2

def v763995 (R : w034878 κ E Ω) (i : κ) : w992292 E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))

def v498322 (r : ρ) (i : κ) : w992292 E → κ ⊕ ρ
  | .inl true => .inr r
  | _ => .inl i

def w614606 (R : w034878 κ E Ω) (S : Finset (w992292 E)) (M : Type) : w034878 κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (w915689 q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩

theorem w258237 {R : w034878 κ E Ω} {S : Finset (w992292 E)} {q} {a b : Ω × M} :
    w614606 R S M q a b ↔ R q a.1 b.1 ∧ (w915689 q ∈ S → a.2 = b.2) := Iff.rfl

theorem w369235 {R : w034878 κ E Ω} {S : Finset (w992292 E)} (ho : .inl false ∈ S) (i : κ)
    (p : w992292 E) (a b : Ω × M) :
    v763995 (w614606 R S M) i p a b ↔ v763995 R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | e
  · change (⊥ : Setoid (Ω × M)) a b ↔ (⊥ : Setoid Ω) a.1 b.1 ∧ _
    simp only [Setoid.bot_def, ho, true_implies]
    exact Prod.ext_iff
  all_goals exact Iff.rfl

structure v479324 (ρ κ : Type) (E : Finset ℝ) : Type 1 where
  φ : w315049 (w992292 E)
  v : Matrix ρ κ ℤ
  P : v394223 (w992292 E)
  w745381 : P.X → ℝ
  ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0

namespace v479324
variable (C : v479324 ρ κ E)

def w223371 (R : w034878 κ E Ω) : (ρ × κ × Ω) ⊕ C.P.U → w992292 E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (v498322 r i p, {ω' | v763995 R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)

theorem w270074 (R : w034878 κ E Ω) (r r' : ρ) (i i' : κ) (ω ω' : Ω) (p : w992292 E) :
    C.w223371 R (.inl (r, i, ω)) p = C.w223371 R (.inl (r', i', ω')) p ↔
      v498322 r i p = v498322 r' i' p ∧ v763995 R i p ω ω' := by
  simp only [w223371, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun hi => ?_
  have hs : v763995 R i' p = v763995 R i p := by rcases p with (_ | _) | _ <;> simp_all [v763995, v498322]
  rw [hs]
  set s := v763995 R i p
  refine ⟨fun h => ?_, fun h => Set.ext fun x => ⟨s.trans' (s.symm' h), s.trans' h⟩⟩
  have : ω' ∈ {x | s ω' x} := s.refl' ω'
  rwa [← h] at this

theorem w106330 (R : w034878 κ E Ω) : Function.Injective (C.w223371 R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨hi : Sum.inl i = .inl i', h0 : (⊥ : Setoid Ω) ω ω'⟩ :=
      (C.w270074 R r r' i i' ω ω' _).1 (congrFun h (.inl false))
    obtain ⟨hr : Sum.inr r = .inr r', -⟩ :=
      (C.w270074 R r r' i i' ω ω' _).1 (congrFun h (.inl true))
    rw [Setoid.bot_def] at h0
    cases hi; cases hr; rw [h0]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · exact congrArg _ (C.P.inj (funext fun p => Sum.inr_injective (congrFun h p)))

variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']

def w917848 (R : w034878 κ E Ω) : v394223 (w992292 E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.w223371 R
  inj := C.w106330 R

def wt (R : w034878 κ E Ω) (β : κ → ℝ) : (C.w917848 R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.w745381

def v494687 (R : w034878 κ E Ω) (β : κ → ℝ) : ℝ := (C.w917848 R).val C.φ (.inl false) (C.wt R β)

theorem w757812 [Nonempty Ω] (R : w034878 κ E Ω) : ∃ u, (C.w917848 R).c u ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  simp only [w917848]
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  exacts [⟨.inl (r, i, ω), Int.cast_ne_zero.2 h⟩, ⟨.inr u, h⟩]

theorem w868780 [Nonempty Ω] (R : w034878 κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, β i ≤ β' i + c) :
    C.v494687 R β ≤ C.v494687 R β' + c := by
  refine v394223.w255996 _ _ (C.w757812 R) ?_
  rintro (⟨r, i, ω⟩ | u)
  exacts [h i, le_add_of_nonneg_right hc]

theorem w321003 [Nonempty Ω'] {R' : w034878 κ E Ω'} {R : w034878 κ E Ω} (e : Ω' → Ω)
    (he : Function.Injective e) (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) :
    C.v494687 R' β ≤ C.v494687 R β := by
  have hs : ∀ i p a b, v763995 R i p (e a) (e b) → v763995 R' i p a b := by
    rintro i ((_ | _) | _) a b hab
    · change (⊥ : Setoid Ω) (e a) (e b) at hab
      change (⊥ : Setoid Ω') a b
      rw [Setoid.bot_def] at hab ⊢
      exact he hab
    all_goals exact h _ _ _ hab
  refine v394223.v570682 (N := C.w917848 R) (N' := C.w917848 R') _ _
    (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id) (by rintro (_ | _) <;> rfl) ?_ ?_ (C.w757812 R')
    (by rintro (_ | _) <;> exact le_rfl)
  · rintro (⟨r, i, a⟩ | u) (⟨r', i', b⟩ | u') v w573381
    · exact (C.w270074 R' r r' i i' a b v).2
        (((C.w270074 R r r' i i' (e a) (e b) v).1 w573381).imp_right (hs _ _ _ _))
    all_goals simp_all [w917848, w223371]
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', a⟩ | u', hu⟩ := hu (.inl false)
      · obtain ⟨-, rfl⟩ := (C.w270074 R r' r i' i (e a) ω _).1 hu
        exact ⟨.inl (r, i, a), rfl⟩
      · cases hu
    · exact ⟨.inr u, rfl⟩

theorem w737682 [Nonempty Ω'] {R' : w034878 κ E Ω'} {R : w034878 κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.v494687 R' β = C.v494687 R β := by
  have : Nonempty Ω := .map e ‹_›
  refine le_antisymm (C.w321003 e e.injective (fun q a b => (h q a b).1) β)
    (C.w321003 e.symm e.symm.injective (fun q a b hab => ?_) β)
  simpa using (h q _ _).2 hab

theorem w796751 [Nonempty Ω] [Fintype M] [Nonempty M] (R : w034878 κ E Ω) {S : Finset (w992292 E)}
    (ho : .inl false ∈ S) (β : κ → ℝ) :
    C.v494687 (w614606 R S M) β = C.v494687 R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 : C.v494687 (w614606 R S M) β =
      ((C.w917848 R).cat Sum.isLeft ho m₀).val C.φ _ fun a => C.wt R β a.1 :=
    v394223.v994837 _ _ (Sum.elim (fun x => ⟨(.inl (x.1, x.2.1, x.2.2.1), x.2.2.2), .inl rfl⟩)
      fun u => ⟨(.inr u, m₀), .inr rfl⟩) ?hs (by rintro (_ | _) <;> rfl) ?hl (C.w757812 _)
      (by rintro (_ | _) <;> rfl)
  have h2 := v394223.w370080 (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl)
    (C.w757812 R) (C.wt R β)
  rw [h1, h2]
  unfold v494687
  refine le_antisymm ?_ ?_ <;>
    refine (v394223.w255996 (c := 0) _ _ (C.w757812 R) ?_).trans (add_zero _).le <;>
    rintro (_ | _) <;> simp [w917848, wt, w223371, v498322]
  case hs =>
    rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, hm⟩
    · exact ⟨.inl (r, i, ω, m), rfl⟩
    · obtain rfl : m = m₀ := hm.resolve_left (by simp [w917848, w223371])
      exact ⟨.inr u, rfl⟩
  case hl =>
    rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') v
    · simp only [v394223.cat, w917848, Sum.elim_inl, Prod.mk.injEq]
      rw [w270074, w270074, w369235 ho]
      by_cases w573381 : v ∈ S <;> simp [w573381, and_assoc]
    all_goals simp [v394223.cat, w917848, w223371]

theorem w522746 [Nonempty Ω] (R : w034878 κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (w992292 E)) (ho : ∀ k, .inl false ∈ S k)
    {R' : w034878 κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, w915689 p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.v494687 R' β = C.v494687 R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω with
  | zero =>
    rw [C.w737682 (R := R) (Equiv.prodUnique Ω _) fun p a b => by simp [h]]
    simp
  | succ q ih =>
    have : ∀ k, Nonempty (Fin (n k)) := fun k => ⟨⟨0, hn k⟩⟩
    let e := (Equiv.prodAssoc Ω (Fin (n 0)) (∀ k : Fin q, Fin (n k.succ))).trans
      ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.w737682 e (R := R') (R' := fun p => (R' p).comap e) (fun _ _ _ => Iff.rfl),
      ih (w614606 R (S 0) _) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        ?_,
      w796751 _ _ (ho 0)]
    · congr 1
      funext i
      rw [Fin.sum_univ_succ, Fintype.card_fin]
      ring
    · rintro p ⟨⟨ω, m⟩, f⟩ ⟨⟨ω', m'⟩, f'⟩
      simp [e, h, Setoid.comap_rel, w258237, Fin.forall_fin_succ, and_assoc]

end v479324
end w357961.v174784.w114273
