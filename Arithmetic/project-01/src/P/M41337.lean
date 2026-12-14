module

public import P.M95204

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.v921000
open Flat (w844658)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ) (y : P → v297605)
  {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem w569882 {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out (s := s) x))

open Classical in
private theorem w029191 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    w692556 S q (fun _ a => Quotient.mk σ a.out) (w536946 w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x) then w x else 0 := by
  simp only [w692556, w536946]
  rw [← sum_const_zero (s := (univ : Finset Ω)), ← sum_ite_irrel]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const_zero, ← ite_and]
  obtain ⟨o, ho⟩ := hS
  refine w229764 ⟨fun hz p => ⟨hz.2 p, ?_⟩, fun hz => ⟨fun u hu => ?_, fun p => (hz p).1⟩⟩
  · rw [(hz u).1, (hz q).2 rfl, w569882 (h u hu)]
  · rintro rfl
    rw [← hz.1 o ho, hz.2 o, w569882 (h o ho)]

omit [Fintype P] in
theorem w101017 {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = w907786 y S := by
  have := hS.coe_sort
  rw [G.w385255, w604035]

private theorem w641986 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    w255801 G w y (w860049 κ {q} σ) ≤ w255801 G w y κ + (w907786 y (insert q S) - w907786 y S) * v923614 σ := by
  classical
  have tell := G.w542858 (w536946 w fun p => Quotient.mk (κ p)) y S hS (fun _ a => Quotient.mk σ a.out)
    (fun z hz u hu v w573381 => by
      obtain ⟨x, hx⟩ := w585215 hz
      rw [hx u, hx v, w569882 (h u hu), w569882 (h v w573381)]) q
  rw [w101017 G y hS, w101017 G y (insert_nonempty q S), ← Nat.card_eq_fintype_card] at tell
  refine le_trans (G.v163401 (v949032.sub' (fun p (a : Quotient (w860049 κ {q} σ p)) =>
    (Quotient.mk (κ p) a.out, Quotient.mk σ a.out)) fun z => Eq.symm ?_) y) tell
  refine (w029191 w hS h q _).trans (sum_congr rfl fun x _ => w229764 (forall_congr' fun p => ?_))
  have hz : z p = Quotient.mk _ x ↔ w860049 κ {q} σ p (z p).out x := Quotient.eq_mk_iff_out
  dsimp only
  rw [hz, Quotient.eq, Quotient.eq]
  generalize (z p).out = x'
  by_cases hp : p = q
  · rw [w515047 κ σ (mem_singleton.2 hp)]
    exact and_congr_right fun _ => imp_iff_right hp
  · rw [w061417 κ σ (notMem_singleton.2 hp)]
    simp [hp]

theorem w561069 {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    w255801 G w y (w860049 κ N σ) ≤ w255801 G w y κ + (w907786 y (N ∪ S) - w907786 y S) * v923614 σ := by
  induction N using Finset.induction_on with
  | empty => simp [w293096]
  | insert q N _ ih =>
    have step := w641986 G w y (κ := w860049 κ N σ) (σ := σ) (hS.mono (subset_union_right (s₁ := N)))
      (fun u hu => (mem_union.1 hu).elim (fun hN => by simp [w860049, hN]) fun hu => (w944201 ..).trans (h u hu)) q
    rw [w708058, insert_union]
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def w285412 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def v746880 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop := ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem w169290 : w285412 Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] in
theorem w285412.v467638 {s s' : Setoid Ω} (h : w285412 Γ s) (h' : w285412 Γ s') : w285412 Γ (s ⊓ s') :=
  fun g x x' hx => ⟨h g x x' hx.1, h' g x x' hx.2⟩

omit [Fintype Ω] [Fintype P] in
theorem w285412.w860049 (h : ∀ p, w285412 Γ (κ p)) (hσ : w285412 Γ σ) (N : Finset P) (p : P) : w285412 Γ (w860049 κ N σ p) := by
  unfold v921000.w860049
  split_ifs
  exacts [(h p).v467638 hσ, h p]

omit [Fintype Ω] in
theorem v746880.mono {s s' : Setoid Ω} (h : v746880 Γ s) (hs : s ≤ s') : v746880 Γ s' :=
  fun x x' => (h x x').imp fun _ hg => hs hg

@[reducible] def w285412.v492508 {s : Setoid Ω} (h : w285412 Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def w285412.v639631 {s : Setoid Ω} (h : w285412 Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.v492508
  MulAction.toPermHom Γ (Quotient s)

omit [Fintype Ω] in
theorem w285412.v158400 {s : Setoid Ω} (h : w285412 Γ s) (g : Γ) (x : Ω) :
    h.v639631 g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

private theorem w638304 (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, w285412 Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : w285412 Γ σ) (hσ' : v746880 Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (q : P) :
    w255801 G w y κ + (w907786 y (insert q S) - w907786 y S) * v923614 σ ≤ w255801 G w y (w860049 κ {q} σ) := by
  classical
  let := hσ.v492508
  have : MulAction.IsPretransitive Γ (Quotient σ) := ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
    (hσ' x x').imp fun _ hg => Quotient.sound hg⟩
  have key := w583283 G (I := Quotient σ) (fun p => (hκ p).v639631) (w536946 w fun p => Quotient.mk (κ p))
    (w039969 h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g z => ?_) S (fun p hp z a => ?_)
    hu (fun _ a => Quotient.mk σ a.out) (fun g a => ?_) y q
  · rw [w604035, w604035, ← Nat.card_eq_fintype_card] at key
    refine key.trans (G.v163401 (w173961 w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
      z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' hx hz => ?_) fun z => ?_) y)
    · have hx' := Quotient.exact hx
      refine ⟨hz.1.trans (Quotient.sound (w944201 κ {q} σ p hx')), fun hp => (hz.2 hp).trans (Quotient.sound ?_)⟩
      have hle : w860049 κ {q} σ p ≤ σ := by simp [w860049, hp]
      exact hle hx'
    · rw [w029191 w (singleton_nonempty u) (by simpa using h)]
      exact sum_congr rfl fun x _ => w229764 Iff.rfl
  · rw [w536946, w536946, ← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x _ => ?_
    rw [MulAction.toPerm_apply, hw]
    exact w229764 (forall_congr' fun p => by rw [← (hκ p).v158400, Equiv.apply_eq_iff_eq])
  · congr 1
    refine Function.update_eq_self_iff.2 (Quotient.inductionOn₂ a (z p) fun x x' => Quotient.sound ?_)
    rw [hS p hp]
    trivial
  · induction a using Quotient.inductionOn
    rw [(hκ u).v158400, w569882 h, w569882 h]
    rfl

theorem w600275 (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0) (hκ : ∀ p, w285412 Γ (κ p))
    (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : w285412 Γ σ) (hσ' : v746880 Γ σ) {S : Finset P}
    (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ) (N : Finset P) :
    w255801 G w y κ + (w907786 y (N ∪ S) - w907786 y S) * v923614 σ ≤ w255801 G w y (w860049 κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [w293096]
  | insert q N _ ih =>
    have step := w638304 G y (κ := w860049 κ N σ) hw h0 (w285412.w860049 hκ hσ N)
      (fun x x' hx => hsep x x' fun p => w944201 κ N σ p (hx p)) hσ hσ' (S := N ∪ S)
      (fun p hp => by rw [mem_union, not_or] at hp; simp [w860049, hp.1, hS p hp.2])
      (mem_union_right _ hu) ((w944201 ..).trans h) q
    rw [w708058, insert_union]
    linarith

end w357961.v174784.v921000
