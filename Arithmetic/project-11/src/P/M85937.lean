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

theorem w369235 {R : w034878 κ E Ω} {S : Finset (w992292 E)} (ho : .inl false ∈ S) (i : κ) (p : w992292 E)
    (a b : Ω × M) : v763995 (w614606 R S M) i p a b ↔ v763995 R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | _
  · exact Prod.ext_iff.trans (and_congr_right fun _ => ⟨fun h _ => h, fun h => h ho⟩)
  · rfl
  · rfl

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
  have w394419 (Y : Setoid Ω) : {a | Y ω a} = {a | Y ω' a} ↔ Y ω ω' :=
    ⟨fun h => (Set.ext_iff.1 h ω').2 (Y.refl' _),
      fun h => Set.ext fun _ => ⟨fun h' => Y.trans' (Y.symm' h) h', fun h' => Y.trans' h h'⟩⟩
  simp only [w223371, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  have hs : v763995 R i' p = v763995 R i p := by
    rcases p with (_ | _) | _
    · rfl
    · rfl
    · rw [show i = i' from Sum.inl.inj h]
  rw [hs, w394419]

theorem w106330 (R : w034878 κ E Ω) : Function.Injective (C.w223371 R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨h1, h2⟩ := (C.w270074 R ..).1 (congrFun h (.inl false))
    obtain ⟨h3, -⟩ := (C.w270074 R ..).1 (congrFun h (.inl true))
    rw [show i = i' from Sum.inl.inj h1, show ω = ω' from h2, show r = r' from Sum.inr.inj h3]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · rw [C.P.inj (funext fun p => Sum.inr.inj (congrFun h p))]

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
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  · exact ⟨.inl (r, i, Classical.arbitrary Ω), Int.cast_ne_zero.2 h⟩
  · exact ⟨.inr u, h⟩

theorem w868780 [Nonempty Ω] (R : w034878 κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, β i ≤ β' i + c) :
    C.v494687 R β ≤ C.v494687 R β' + c := by
  refine v394223.w255996 _ _ (C.w757812 R) ?_
  rintro (⟨r, i, ω⟩ | u)
  · exact h i
  · exact le_add_of_nonneg_right hc

theorem w321003 [Nonempty Ω'] {R' : w034878 κ E Ω'} {R : w034878 κ E Ω} (e : Ω' → Ω) (he : Function.Injective e)
    (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) : C.v494687 R' β ≤ C.v494687 R β := by
  refine v394223.v570682 (N := C.w917848 R) (N' := C.w917848 R') _ _ (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id)
    ?_ ?_ ?_ (C.w757812 R') ?_
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') p hp
    · obtain ⟨h1, h2⟩ := (C.w270074 R ..).1 hp
      refine (C.w270074 R' ..).2 ⟨h1, ?_⟩
      rcases p with (_ | _) | _
      exacts [he h2, h _ _ _ h2, h _ _ _ h2]
    · cases hp
    · cases hp
    · exact congrArg Sum.inr (Sum.inr.inj hp)
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', ω'⟩ | u', h'⟩ := hu (.inl false)
      · obtain rfl : e ω' = ω := ((C.w270074 R ..).1 h').2
        exact ⟨.inl (r, i, ω'), rfl⟩
      · cases h'
    · exact ⟨.inr u, rfl⟩
  · rintro (_ | _) <;> exact le_rfl

theorem w737682 [Nonempty Ω'] {R' : w034878 κ E Ω'} {R : w034878 κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.v494687 R' β = C.v494687 R β :=
  have : Nonempty Ω := ⟨e (Classical.arbitrary Ω')⟩
  le_antisymm (C.w321003 e e.injective (fun q a b => (h q a b).1) β)
    (C.w321003 e.symm e.symm.injective (fun q a b h' => by simpa using (h q _ _).2 h') β)

theorem w796751 [Nonempty Ω] [Fintype M] [Nonempty M] (R : w034878 κ E Ω) {S : Finset (w992292 E)} (ho : .inl false ∈ S)
    (β : κ → ℝ) : C.v494687 (w614606 R S M) β = C.v494687 R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 := v394223.w370080 (N := C.w917848 R) (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl) (C.w757812 R)
    (C.wt R β)
  refine Eq.trans ?_ (h1.trans (le_antisymm ?_ ?_))
  · refine v394223.v994837 (N := (C.w917848 R).cat Sum.isLeft ho m₀) (N' := C.w917848 (w614606 R S M)) _ _
      (Sum.elim (fun u => ⟨(.inl (u.1, u.2.1, u.2.2.1), u.2.2.2), .inl rfl⟩) fun u => ⟨(.inr u, m₀), .inr rfl⟩)
      ?_ ?_ ?_ (C.w757812 _) ?_
    · rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, h⟩
      · exact ⟨.inl (r, i, ω, m), rfl⟩
      · obtain rfl : m = m₀ := h.resolve_left Bool.false_ne_true
        exact ⟨.inr u, rfl⟩
    · rintro (_ | _) <;> rfl
    · rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') p
      · refine Prod.ext_iff.trans (((C.w270074 R ..).and Iff.rfl).trans
          (Iff.trans ?_ (C.w270074 (w614606 R S M) ..).symm))
        rw [w369235 ho, and_assoc]
        by_cases hp : p ∈ S <;> simp [v394223.cat, hp]
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => congrArg Sum.inr (Sum.inr.inj (congrArg Prod.fst h)),
          fun h => Prod.ext (congrArg Sum.inr (Sum.inr.inj h)) rfl⟩
    · rintro (_ | _) <;> rfl
  all_goals
    refine (v394223.w255996 _ _ (C.w757812 R) (c := 0) ?_).trans_eq (add_zero _)
    rintro (_ | _) <;> simp [w917848, wt, w223371, v498322]

theorem w522746 [Nonempty Ω] (R : w034878 κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (w992292 E)) (ho : ∀ k, .inl false ∈ S k) {R' : w034878 κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, w915689 p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.v494687 R' β = C.v494687 R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω β with
  | zero =>
    simp only [univ_eq_empty, sum_empty, add_zero]
    exact C.w737682 (Equiv.prodUnique _ _) (fun p a b => by simp [h]) β
  | succ q ih =>
    have h0 : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    have hq : Nonempty (∀ k : Fin q, Fin (n k.succ)) := ⟨fun k => ⟨0, hn _⟩⟩
    let e : (Ω × Fin (n 0)) × (∀ k : Fin q, Fin (n k.succ)) ≃ Ω × ∀ k, Fin (n k) :=
      (Equiv.prodAssoc ..).trans ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.w737682 (R' := fun p => (R' p).comap e) e (fun _ _ _ => Iff.rfl),
      ih (w614606 R (S 0) (Fin (n 0))) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        fun p a b => (h p _ _).trans (by simp [e, w258237, Fin.forall_fin_succ, and_assoc]),
      C.w796751 R (ho 0)]
    congr 1
    funext i
    rw [Fin.sum_univ_succ, Fintype.card_fin]
    ring

end v479324
end w357961.v174784.w114273
