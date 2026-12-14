module

public import P.M15553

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
attribute [local instance] Val.v509967

def w730619 (N v h s a : ℕ) {X : Type} (P : (X → F) → w654877) : Prop :=
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] (w983981 : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, v568754 (fun p => w733006 fun b => x (p, w983981 b)) (σ x)) ∧ w841702 s a (v639631 σ) P

lemma w404475 {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    w730619 N v h (N * (5 * (h + τ) + 3)) (N * τ) (w682678 (J := Fin (2 * N)) (w613442 := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ w983981 hI w573381 => w342600 w983981 hI hN w573381

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → w654877} {P₂ : (X₂ → F) → w654877}

def w163308 (σ : (v921748 (2 ^ h + B) β × w470272 L h Kv → F) → Equiv.Perm (v921748 (2 ^ h + B) β))
    (x : w529675 G B β × w470272 L h Kv → F) (y : w529675 G (2 ^ h + B) β × w470272 L h Kv) : F :=
  v639631 σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def w614348 {W : Type} (a : w529675 G B β × W → F) (z : w488775 G B × Fin (β + 1) × W) : F := a (toLex (z.1, z.2.1), z.2.2)

def w142721 {W : Type} (π : (w488775 G B × Fin (β + 1) × W → F) → Equiv.Perm (w488775 G B)) (a : w529675 G B β × W → F)
    (y : w529675 G B β × W) : F := v639631 π (w614348 a) (y.1.1, y.1.2, y.2)

lemma w280263 {σ : (v921748 (2 ^ h + B) β × w470272 L h Kv → F) → Equiv.Perm (v921748 (2 ^ h + B) β)}
    (H : w841702 s₁ a₁ (v639631 σ) P₁) :
    w841702 ((G + 1) * s₁) ((G + 1) * a₁) (w163308 (G := G) σ) (w278476 (Fin (G + 1)) P₁) := by
  refine (((w333211.v227210 (Fin (G + 1)) H).mono (by simp) (by simp)).comp
    (fun (x : w529675 G B β × w470272 L h Kv ⊕ w529675 G (2 ^ h + B) β × w470272 L h Kv → F) k =>
      k.2.elim (ext (fun i => x (.inl i)) k.1) fun i => x (.inr (toLex (toLex (k.1, i.1.1), i.1.2), i.2))) ?_).congr
    fun x => ?_
  · rintro ⟨g, i | i⟩
    exacts [(w568480 g i).w876644 Sum.inl, .v910903 _]
  · simp only [w278476, w781523, funext_iff, Sum.elim_inl, Sum.elim_inr]
    exact w279204 ⟨fun H g i => H (toLex (toLex (g, i.1.1), i.1.2), i.2),
      fun H y => H y.1.1.1 (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma w932013 {W : Type} {π : (w488775 G B × Fin (β + 1) × W → F) → Equiv.Perm (w488775 G B)}
    (H : w841702 s₂ a₂ (v639631 π) P₂) : w841702 s₂ a₂ (w142721 π) P₂ := by
  refine (w333211.comp H (fun (x : w529675 G B β × W ⊕ w529675 G B β × W → F) k =>
    x (k.map (fun z => (toLex (z.1, z.2.1), z.2.2)) fun z => (toLex (z.1, z.2.1), z.2.2))) fun _ => .v910903 _).congr
    fun x => ?_
  simp only [funext_iff, Sum.map_inl, Sum.map_inr]
  exact w279204 ⟨fun H z => H (toLex (z.1, z.2.1), z.2.2), fun H y => H (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma w399507 (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (w529675 G B β × w470272 L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_fin, Fintype.card_sum, Fintype.card_option]
  gcongr
  omega

lemma w937787 (H₁ : w730619 (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : w730619 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (w529675 G B β × w470272 L h Kv → F) → w654877,
      w333211 (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (w278476 (Fin r) (v908891 (w278476 (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, v393366 (r ≤ ·.1.1) x.curry → Φ x = v777704 (w954241 x.curry) := by
  induction r with
  | zero =>
    intro _ B l
    obtain ⟨Φ, h1, h2, h3⟩ := w465834 (I := w529675 G B β) (w613442 := Fin L × Fin h) (Kv := Kv)
    have := w399507 (G := G) (β := β) hb (show B + 1 ≤ n by omega)
    have e : card (w529675 G B β) * (card (Fin L × Fin h) + card Kv + 1) = card (w529675 G B β × w470272 L h Kv) := by
      rw [Fintype.card_prod (w529675 G B β), Fintype.card_sum, Fintype.card_option, add_assoc]
    exact ⟨Φ, (w333211.v376620 h1 h2 fun _ => by simp [w278476]).mono (by omega) (Nat.zero_le _), by simpa using h3⟩
  | succ r ih =>
    intro l B hB
    rw [add_one_mul] at hB
    obtain ⟨Φ, w674330, w399631⟩ := ih (by omega) (2 ^ h + B) (by omega)
    obtain ⟨σ, s1, s2⟩ := H₁ (v921748 (2 ^ h + B) β) (w470272 L h Kv) (fun b => .inl (⟨r, l⟩, b))
      (by simp; omega) (by simp; omega)
    obtain ⟨π, p1, p2⟩ := H₂ (w488775 G (2 ^ h + B)) (Fin (β + 1) × w470272 L h Kv) (fun b => (.last β, .inl (⟨r, l⟩, b)))
      (by simp; omega) (by simp; omega)
    have c := w399507 (G := G) (β := β) hb (show 2 ^ h + B + 1 ≤ n by omega)
    refine ⟨_, ((w280263 s2).use ((w932013 p2).use w674330)).v084743.v189870.mono (by linarith) (by linarith),
      fun x hx => ?_⟩
    have P : v424760 ⟨r, l⟩ x (fun g => σ (ext x g)) (fun u i t => w163308 σ x (toLex (u, i), t))
        (π (w614348 (w163308 σ x))) :=
      ⟨fun g => s1 _, fun _ _ _ => rfl, p1 (w614348 (w163308 σ x))⟩
    exact (w399631 (w142721 π (w163308 σ x)) (P.spec.2 hx)).trans (w279204 P.spec.1)

variable {J w613442 : Type} [Fintype J] [Fintype w613442]

def w889972 (f : w529675 G B β → Option J) (f' : Fin L × Fin h → Option w613442) (x : J × (w613442 ⊕ Kv) ⊕ Unit → F)
    (y : w529675 G B β × w470272 L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma w602610 (f : w529675 G B β → Option J) (f' : Fin L × Fin h → Option w613442) (y : w529675 G B β × w470272 L h Kv) :
    w843220 (w889972 f f' · y) := by
  obtain ⟨p, t⟩ := y
  unfold w889972
  dsimp only
  cases f p
  · exact .const _
  rcases t with t | _ | k
  · dsimp only [Sum.elim_inl, Option.elim_some]
    cases f' t
    exacts [.const _, .v910903 _]
  exacts [.const _, .v910903 _]

lemma w489212 {f : w529675 G B β → Option J} {f' : Fin L × Fin h → Option w613442} (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (w613442 ⊕ Kv) → F) : v777704 (w954241 (w889972 f f' (Sum.elim x 0)).curry) = v648205 x := by
  have tag : ∀ i j, (∀ t, ((f' t).elim 0 fun t => x (i, .inl t)) = (f' t).elim 0 fun t => x (j, .inl t)) ↔
      ∀ t, x (i, .inl t) = x (j, .inl t) := fun i j => by
    rw [← hf'.forall (p := fun t => (t.elim 0 fun t => x (i, .inl t)) = t.elim 0 fun t => x (j, .inl t))]
    simp [Option.forall]
  refine w279204 ⟨fun H i j e k => ?_, fun H p q => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    have := H p q
    simp only [Function.curry, w889972, hp, hq, Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr,
      tag] at this
    exact this trivial trivial e (some k)
  · simp only [Function.curry, w889972]
    rcases f p with _ | i
    · simp
    rcases f q with _ | j
    · simp
    simp only [Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr, tag, Option.forall, true_and]
    exact fun _ _ => H i j

lemma w487573 (H₁ : w730619 (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : w730619 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (w513829 : card J ≤ (G + 1) * (B + 1) * (β + 1)) (w573381 : card w613442 + 1 ≤ L * h) (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    w333211 (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) (v648205 (J := J) (w613442 := w613442) (Kv := Kv))
      (w278476 (Fin L) (v908891 (w278476 (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, w674330, w399631⟩ := w937787 (Kv := Kv) H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := w529675 G B β) (by simpa using w513829)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option w613442) (β := Fin L × Fin h) (by simpa using w573381)
  refine (w674330.v107255 _ (w602610 (Function.partialInv e) (Function.invFun e'))).congr fun x => ?_
  rw [w399631 _ fun _ _ _ _ _ _ _ _ _ t o => absurd t.1.2 o.not_gt]
  exact (w489212 (fun j => ⟨e j, Function.partialInv_left e.injective j⟩)
    (Function.invFun_surjective e'.injective) x).symm

end
end w357961.v810778.w421218
