module

public import P.M16093
public import P.M07456

@[expose] public section

namespace w357961.v810778.w421218
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma w610647 {α β : Type} [LT α] [LT β] (a a' : α) (b b' : β) :
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := Prod.Lex.toLex_lt_toLex

lemma w768100 {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : v568754 f σ) (b i) (c : Fin n)
    (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j)) (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  obtain rfl | l := i.le_last.eq_or_lt
  · rfl
  refine ((H _ _ ((w610647 ..).2 (.inr ⟨rfl, l⟩))).resolve_left fun o => ?_).1
  have place : ∀ j, ∃ u, σ (toLex (b, u)) = toLex (c, j) ∧ u ≠ .last β := fun j => by
    obtain ⟨⟨a, u⟩, e⟩ := σ.surjective (toLex (c, j))
    change σ (toLex (a, u)) = _ at e
    have a1 := H (toLex (a, u)) (toLex (b, i))
    have a2 := H (toLex (b, .last β)) (toLex (a, u))
    rw [e, h2, w610647] at a1 a2
    have := (h1 j).not_gt
    obtain rfl : a = b := by grind
    exact ⟨u, e, fun r => o.ne (by rw [← r, e, h2])⟩
  choose π p1 p2 using place
  obtain ⟨j, e⟩ := Finite.surjective_of_injective (f := π) (fun j j' e =>
    congrArg Prod.snd ((p1 j).symm.trans (e ▸ p1 j') : (c, j) = (c, j'))) (.last β)
  exact p2 j e

variable {G B β L h : ℕ} {Kv : Type}

abbrev w470272 (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev v921748 (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev w488775 (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev w529675 (G B β : ℕ) := w488775 G B ×ₗ Fin (β + 1)

def v219170 (r : Fin L) (v : w470272 L h Kv → F) : ℕ := w733006 fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → w470272 L h Kv → F} {Y : I' → w470272 L h Kv → F} {src : I' → I}

lemma w475170 (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) : w954241 Y ↔ w954241 X := by
  refine ⟨fun H p q => ?_, fun H p q a b => ?_⟩
  · obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    rw [e, e']
    exact H p' q'
  · have := H (src p) (src q)
    rw [← h1 p a, ← h1 q b] at this
    exact this a b

lemma w335877 [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      v219170 r (Y p) ≤ v219170 r (Y q) ∧ (v219170 r (Y p) = v219170 r (Y q) → src p < src q))
    (c : v393366 (r.1 + 1 ≤ ·.1.1) X) : v393366 (r.1 ≤ ·.1.1) Y := by
  intro p q u l1 w079641 a1 a2 a3 w560602 ⟨t, j⟩ ht
  obtain ⟨w747348, w583709⟩ := h2 p q l1 a1 a2
  obtain ⟨w462446, w810668⟩ := h2 q u w079641 a2 a3
  have e : v219170 r (Y p) = v219170 r (Y u) := congrArg w733006 (funext fun b => w560602 (r, b) le_rfl)
  obtain e' | ht := ht.eq_or_lt
  · obtain rfl : r = t := Fin.ext e'
    exact congrFun (w323031 (w747348.antisymm (e ▸ w462446))) j
  have := c _ _ _ (w583709 (by omega)) (w810668 (by omega))
  rw [← h1 p a1, ← h1 q a2, ← h1 u a3] at this
  exact this a1 a2 a3 (fun t o => w560602 t (Nat.le_of_succ_le o)) _ ht
end

lemma w570772 : B + 1 ≤ 2 ^ h + B + 1 := by simp

def ext (x : w529675 G B β × w470272 L h Kv → F) (g : Fin (G + 1)) (y : v921748 (2 ^ h + B) β × w470272 L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => w687516 h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma w568480 (g : Fin (G + 1)) (y : v921748 (2 ^ h + B) β × w470272 L h Kv) : w843220 (ext · g y) :=
  w843220.v740925 (fun _ => .v910903 _) fun _ => .const _

lemma w702476 (x : w529675 G B β × w470272 L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE w570772 b, i), t) = x (toLex (toLex (g, b), i), t) := dite_eq_left b.2

lemma w736558 (x : w529675 G B β × w470272 L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => w687516 h (b.1 - (B + 1)) t.2) 0 := dite_eq_right (not_lt.2 o)

structure v424760 (r : Fin L) (x : w529675 G B β × w470272 L h Kv → F) (σ : Fin (G + 1) → Equiv.Perm (v921748 (2 ^ h + B) β))
    (a : w488775 G (2 ^ h + B) → Fin (β + 1) → w470272 L h Kv → F) (ρ : Equiv.Perm (w488775 G (2 ^ h + B))) : Prop where
  hσ : ∀ g, v568754 (fun p => v219170 r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : v568754 (fun u => v219170 r (a u (.last β))) ρ

namespace v424760
variable {r : Fin L} {x : w529675 G B β × w470272 L h Kv → F} {σ : Fin (G + 1) → Equiv.Perm (v921748 (2 ^ h + B) β)}
  {a : w488775 G (2 ^ h + B) → Fin (β + 1) → w470272 L h Kv → F} {ρ : Equiv.Perm (w488775 G (2 ^ h + B))}
  (P : v424760 r x σ a ρ)
include P

lemma w570199 {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE w570772 c, j) := by
  rw [P.ha] at o
  generalize σ _ _ = y at o ⊢
  exact ⟨⟨y.1, not_le.1 fun q => zero_ne_one ((w736558 _ _ _ _ _ q).symm.trans o)⟩, y.2, rfl⟩

lemma w140556 {u i} (o : a u i (.inr none) = 1) : v219170 r (a u i) = v219170 r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := toLex.surjective u
  obtain ⟨c, j, e⟩ := P.w570199 o
  have lt : v219170 r (a (toLex (g, b)) i) < 2 ^ h := w513146 _
  rw [P.ha, P.ha]
  refine w768100 (P.hσ g) b i ⟨v219170 r (a (toLex (g, b)) i) + (B + 1), by omega⟩
    (fun k => e.trans_lt ((w610647 ..).2 (.inl (Nat.lt_add_left _ c.2)))) fun k => ?_
  rw [← P.ha]
  refine (congrArg w733006 (funext fun t => (w736558 _ _ _ _ _ (by simp; omega)).trans ?_)).trans (w042790 lt)
  simp only [Sum.elim_inl, Nat.add_sub_cancel]

lemma order {p q : w529675 G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : v219170 r (a (ρ p.1) p.2) < v219170 r (a (ρ q.1) q.2) ∨
      v219170 r (a (ρ p.1) p.2) = v219170 r (a (ρ q.1) q.2) ∧ toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  rw [P.w140556 a1, P.w140556 a2, w610647]
  rcases (w610647 p.1 q.1 p.2 q.2).1 l with o | o
  · exact (P.hρ _ _ o).imp id (.imp id .inl)
  · exact .inr ⟨o.1 ▸ rfl, .inr ⟨o.1 ▸ rfl, o.2⟩⟩

lemma v466245 : ∃ src : w488775 G (2 ^ h + B) → Fin (β + 1) → w529675 G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → v219170 r (a u i) = v219170 r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! w582664 w233073 k using fun g b i => P.w570199 (g := g) (b := b) (i := i)
  refine ⟨fun u i => toLex (toLex (u.1, w582664 u.1 u.2 i), w233073 u.1 u.2 i), fun u i o => ?_, fun u i v j a1 a2 e l => ?_⟩
  · exact (P.ha ..).trans ((congrArg _ (k _ _ _ o)).trans (funext fun t => w702476 ..))
  obtain ⟨⟨γ, u⟩, rfl⟩ := toLex.surjective u
  obtain ⟨⟨γ', v⟩, rfl⟩ := toLex.surjective v
  simp only [w610647, toLex_inj, Prod.mk.injEq] at l ⊢
  by_cases q : γ < γ'
  · exact .inl (.inl q)
  obtain rfl : γ = γ' := by tauto
  rw [P.ha, P.ha] at e
  have := ((P.hσ γ (toLex (u, i)) (toLex (v, j)) ((w610647 ..).2 (by tauto))).resolve_left e.not_lt).2
  rw [k _ _ _ a1, k _ _ _ a2, w610647] at this
  exact this.imp (fun o => .inr ⟨rfl, o⟩) fun o => ⟨⟨rfl, Fin.castLE_injective _ o.1⟩, o.2⟩

lemma w069986 (p : w529675 G B β) : ∃ u : w529675 G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨y, e⟩ := (σ p.1.1).surjective (toLex (Fin.castLE w570772 p.1.2, p.2))
  obtain ⟨g, e'⟩ := ρ.surjective (toLex (p.1.1, y.1))
  exact ⟨(g, y.2), (e' ▸ (P.ha ..).trans ((congrArg _ e).trans (funext fun t => w702476 ..))).symm⟩

theorem spec : (w954241 (fun p : w529675 G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ w954241 x.curry) ∧
    (v393366 (r.1 + 1 ≤ ·.1.1) x.curry → v393366 (r.1 ≤ ·.1.1) fun p : w529675 G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, s1, s2⟩ := P.v466245
  refine ⟨w475170 (fun p => s1 _ _) P.w069986, w335877 r (fun p => s1 _ _) fun p q l a1 a2 => ?_⟩
  have o := P.order l a1 a2
  exact ⟨o.elim (·.le) (·.1.le), fun e => s2 _ _ _ _ a1 a2 e (o.resolve_left e.not_lt).2⟩
end v424760

end
end w357961.v810778.w421218
