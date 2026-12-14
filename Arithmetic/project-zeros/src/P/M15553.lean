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
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := by
  exact Prod.Lex.toLex_lt_toLex

private lemma v598741 {α : Type} (u : Lex α) : ∃ s, u = toLex s := ⟨_, (toLex_ofLex u).symm⟩

lemma w768100 {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : v568754 f σ) (b i)
    (c : Fin n) (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j))
    (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  by_contra w713276
  have hl := (H (toLex (b, i)) (toLex (b, .last β)) ((w610647 _ _ _ _).2
    (.inr ⟨rfl, (Fin.le_last i).lt_of_ne fun e => w713276 (e ▸ rfl)⟩))).resolve_right (w713276 ·.1)
  have key : ∀ j, ∃ u : Fin (β + 1), u ≠ .last β ∧ σ (toLex (b, u)) = toLex (c, j) := by
    intro j
    obtain ⟨⟨p, u⟩, hp⟩ := v598741 (σ.symm (toLex (c, j)))
    rw [Equiv.symm_apply_eq, eq_comm] at hp
    have e := hp ▸ h2 j
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, i)) with l | l | l
    · rcases H _ _ l with d | d
      · omega
      · exact absurd (hp ▸ d.2) (h1 j).not_gt
    · exact absurd (hp ▸ l ▸ h1 j) (lt_irrefl _)
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, .last β)) with m | m | m
    · rw [w610647] at l m
      obtain rfl : p = b := by grind
      exact ⟨u, by grind, hp⟩
    · rw [m] at e; omega
    · have := H _ _ m; omega
  choose u hu hσ using key
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective (f := u) (fun j j' e =>
    congrArg Prod.snd (toLex.injective ((hσ j).symm.trans (e ▸ hσ j')))) (.last β)
  exact hu j hj

variable {G B β L h : ℕ} {Kv : Type}

abbrev w470272 (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev v921748 (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev w488775 (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev w529675 (G B β : ℕ) := w488775 G B ×ₗ Fin (β + 1)

def v219170 (r : Fin L) (v : w470272 L h Kv → F) : ℕ := w733006 fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → w470272 L h Kv → F} {Y : I' → w470272 L h Kv → F} {src : I' → I}

lemma w475170 (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) :
    w954241 Y ↔ w954241 X := by
  constructor
  · intro c p q hp hq ht
    obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    simp only [e, e'] at hp hq ht ⊢
    exact c p' q' hp hq ht
  · intro c p q hp hq ht
    have e := h1 p hp
    have e' := h1 q hq
    simp only [e, e'] at hp hq ht ⊢
    exact c _ _ hp hq ht

lemma w335877 [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      v219170 r (Y p) ≤ v219170 r (Y q) ∧ (v219170 r (Y p) = v219170 r (Y q) → src p < src q))
    (c : v393366 (r.1 + 1 ≤ ·.1.1) X) : v393366 (r.1 ≤ ·.1.1) Y := by
  intro p q u w837989 w705934 hp hq hu e ⟨t, b⟩ ht
  have w446849 : v219170 r (Y p) = v219170 r (Y u) := congrArg w733006 (funext fun b => e _ le_rfl)
  obtain ⟨d1, s1⟩ := h2 p q w837989 hp hq
  obtain ⟨d2, s2⟩ := h2 q u w705934 hq hu
  have dpq : v219170 r (Y p) = v219170 r (Y q) := by omega
  rcases Nat.eq_or_lt_of_le ht with h | h
  · obtain rfl : t = r := Fin.ext h.symm
    exact congrFun (w323031 dpq) b
  · have a1 := s1 dpq
    have a2 := s2 (by omega)
    simp only [h1 p hp, h1 q hq, h1 u hu] at hp hq hu e ⊢
    exact c _ _ _ a1 a2 hp hq hu (fun t ht => e t (Nat.le_of_succ_le ht)) (t, b) h
end

lemma w570772 : B + 1 ≤ 2 ^ h + B + 1 :=
  Nat.succ_le_succ (Nat.le_add_left _ _)

def ext (x : w529675 G B β × w470272 L h Kv → F) (g : Fin (G + 1)) (y : v921748 (2 ^ h + B) β × w470272 L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => w687516 h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma w568480 (g : Fin (G + 1)) (y : v921748 (2 ^ h + B) β × w470272 L h Kv) : w843220 (ext · g y) := by
  unfold ext; exact w843220.v740925 (fun _ => w843220.v910903 _) fun _ => w843220.const _

lemma w702476 (x : w529675 G B β × w470272 L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE w570772 b, i), t) = x (toLex (toLex (g, b), i), t) := by
  simp [ext, b.isLt]

lemma w736558 (x : w529675 G B β × w470272 L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => w687516 h (b.1 - (B + 1)) t.2) 0 := by
  simp [ext, show ¬ (b : ℕ) < B + 1 by omega]

private lemma w916571 (r : Fin L) (x : w529675 G B β × w470272 L h Kv → F) (g) (b : Fin (2 ^ h + B + 1))
    (j) (o : B < b.1) (hb : b.1 - (B + 1) < 2 ^ h) :
    v219170 r ((ext x g).curry (toLex (b, j))) = b.1 - (B + 1) := by
  unfold v219170
  simp only [Function.curry, w736558 x g b j _ o, Sum.elim_inl]
  exact w042790 hb

structure v424760 (r : Fin L) (x : w529675 G B β × w470272 L h Kv → F)
    (σ : Fin (G + 1) → Equiv.Perm (v921748 (2 ^ h + B) β))
    (a : w488775 G (2 ^ h + B) → Fin (β + 1) → w470272 L h Kv → F) (ρ : Equiv.Perm (w488775 G (2 ^ h + B))) :
    Prop where
  hσ : ∀ g, v568754 (fun p => v219170 r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : v568754 (fun u => v219170 r (a u (.last β))) ρ

namespace v424760
variable {r : Fin L} {x : w529675 G B β × w470272 L h Kv → F}
  {σ : Fin (G + 1) → Equiv.Perm (v921748 (2 ^ h + B) β)}
  {a : w488775 G (2 ^ h + B) → Fin (β + 1) → w470272 L h Kv → F} {ρ : Equiv.Perm (w488775 G (2 ^ h + B))}
  (P : v424760 r x σ a ρ)
include P

lemma w570199 {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE w570772 c, j) := by
  rw [P.ha] at o
  obtain ⟨⟨b', j⟩, hs⟩ : ∃ q, σ g (toLex (b, i)) = toLex q := ⟨_, (toLex_ofLex _).symm⟩
  by_cases hb : b'.1 < B + 1
  · exact ⟨⟨b'.1, hb⟩, j, hs⟩
  · simp [Function.curry, hs, w736558 x g b' j _ (show B < b'.1 by omega)] at o

lemma w140556 {u i} (o : a u i (.inr none) = 1) : v219170 r (a u i) = v219170 r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := v598741 u
  obtain ⟨c, j, hc⟩ := P.w570199 o
  have hd : v219170 r (a (toLex (g, b)) i) < 2 ^ h := w513146 _
  rw [P.ha, P.ha]
  rw [P.ha] at hd
  refine w768100 (P.hσ g) b i ⟨B + 1 + v219170 r ((ext x g).curry (σ g (toLex (b, i)))), by omega⟩
    (fun j' => ?_) fun j' => ?_
  · have := c.2
    refine lt_of_eq_of_lt hc ((w610647 _ _ _ _).2 (.inl ?_))
    simp only [Fin.lt_iff_val_lt_val, Fin.coe_castLE]
    omega
  · refine (w916571 r x g _ j' (Nat.lt_add_right _ (Nat.lt_succ_self B))
      (by simpa using hd)).trans ?_
    simp

lemma order {p q : w529675 G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : v219170 r (a (ρ p.1) p.2) < v219170 r (a (ρ q.1) q.2) ∨
      v219170 r (a (ρ p.1) p.2) = v219170 r (a (ρ q.1) q.2) ∧
        toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  obtain ⟨⟨u, i⟩, rfl⟩ := v598741 p
  obtain ⟨⟨v, j⟩, rfl⟩ := v598741 q
  rw [P.w140556 a1, P.w140556 a2]
  rcases (w610647 u v i j).1 l with l | ⟨rfl, m⟩
  · rcases P.hρ u v l with h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr ⟨h, (w610647 _ _ _ _).2 (.inl h')⟩
  · exact .inr ⟨rfl, (w610647 _ _ _ _).2 (.inr ⟨rfl, m⟩)⟩

lemma v466245 : ∃ src : w488775 G (2 ^ h + B) → Fin (β + 1) → w529675 G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → v219170 r (a u i) = v219170 r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! c k hcj using fun g b i (o : a (toLex (g, b)) i (.inr none) = 1) => P.w570199 o
  refine ⟨fun u i => toLex (toLex ((ofLex u).1, c (ofLex u).1 (ofLex u).2 i),
      k (ofLex u).1 (ofLex u).2 i),
    fun u i o => ?_, fun u i v j ou w628036 hd l => ?_⟩
  · obtain ⟨⟨g, b⟩, rfl⟩ := v598741 u
    funext t
    simp only [P.ha, Function.curry, hcj g b i o, w702476]
    rfl
  obtain ⟨⟨g, b⟩, rfl⟩ := v598741 u
  obtain ⟨⟨g', b'⟩, rfl⟩ := v598741 v
  show toLex (toLex (g, c g b i), k g b i) < toLex (toLex (g', c g' b' j), k g' b' j)
  simp only [w610647, toLex_inj, Prod.mk.injEq] at l ⊢
  rcases l with (m | ⟨rfl, m⟩) | ⟨⟨rfl, m0⟩, m⟩
  · exact .inl (.inl m)
  all_goals
    have hs := P.hσ g (toLex (b, i)) (toLex (b', j))
      ((w610647 _ _ _ _).2 (by first | exact .inl m | exact .inr ⟨m0, m⟩))
    rw [P.ha, P.ha, hcj _ _ _ ou, hcj _ _ _ w628036] at hd
    rw [hcj _ _ _ ou, hcj _ _ _ w628036] at hs
    beta_reduce at hs
    rcases hs with hs | ⟨-, hs⟩
    · omega
    rcases (w610647 _ _ _ _).1 hs with hs | ⟨hs, hs'⟩
    · exact .inl (.inr ⟨rfl, hs⟩)
    · exact .inr ⟨⟨rfl, Fin.ext (by simpa using congrArg Fin.val hs)⟩, hs'⟩

lemma w069986 (p : w529675 G B β) : ∃ u : w529675 G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨⟨q, i⟩, rfl⟩ := v598741 p
  obtain ⟨⟨g, b⟩, rfl⟩ := v598741 q
  obtain ⟨⟨b', i'⟩, e⟩ := v598741 ((σ g).symm (toLex (Fin.castLE w570772 b, i)))
  rw [Equiv.symm_apply_eq, eq_comm] at e
  refine ⟨toLex (ρ.symm (toLex (g, b')), i'), funext fun t => ?_⟩
  show _ = a (ρ (ρ.symm (toLex (g, b')))) i' t
  simp only [Equiv.apply_symm_apply, P.ha, Function.curry, e, w702476]

theorem spec : (w954241 (fun p : w529675 G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ w954241 x.curry) ∧
    (v393366 (r.1 + 1 ≤ ·.1.1) x.curry →
      v393366 (r.1 ≤ ·.1.1) fun p : w529675 G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, h1, h2⟩ := P.v466245
  refine ⟨w475170 (fun p o => h1 _ _ o) P.w069986,
    w335877 r (fun p o => h1 _ _ o) fun p q l w802905 w538570 => ?_⟩
  rcases P.order l w802905 w538570 with d | ⟨d, d'⟩
  · exact ⟨d.le, fun e => absurd e d.ne⟩
  · exact ⟨d.le, fun _ => h2 _ _ _ _ w802905 w538570 d d'⟩
end v424760

end
end w357961.v810778.w421218
