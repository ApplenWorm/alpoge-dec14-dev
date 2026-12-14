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
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    (w983981 : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, v568754 (fun p => w733006 fun b => x (p, w983981 b)) (σ x)) ∧ w841702 s a (v639631 σ) P

lemma w404475 {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    w730619 N v h (N * (5 * (h + τ) + 3)) (N * τ)
      (w682678 (J := Fin (2 * N)) (w613442 := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ w983981 hI w573381 => w342600 w983981 hI hN w573381

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → w654877}
  {P₂ : (X₂ → F) → w654877}

def w163308 (σ : (v921748 (2 ^ h + B) β × w470272 L h Kv → F) → Equiv.Perm (v921748 (2 ^ h + B) β))
    (x : w529675 G B β × w470272 L h Kv → F) (y : w529675 G (2 ^ h + B) β × w470272 L h Kv) : F :=
  v639631 σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def w614348 {W : Type} (a : w529675 G B β × W → F) (z : w488775 G B × Fin (β + 1) × W) : F :=
  a (toLex (z.1, z.2.1), z.2.2)

def w142721 {W : Type} (π : (w488775 G B × Fin (β + 1) × W → F) → Equiv.Perm (w488775 G B))
    (a : w529675 G B β × W → F)
    (y : w529675 G B β × W) : F := v639631 π (w614348 a) (y.1.1, y.1.2, y.2)

lemma w280263 {σ : (v921748 (2 ^ h + B) β × w470272 L h Kv → F) → Equiv.Perm (v921748 (2 ^ h + B) β)}
    (H : w841702 s₁ a₁ (v639631 σ) P₁) :
    w841702 ((G + 1) * s₁) ((G + 1) * a₁) (w163308 (G := G) σ) (w278476 (Fin (G + 1)) P₁) := by
  refine ((H.v227210 (Fin (G + 1))).comp (fun x q => q.2.elim (ext (fun i => x (.inl i)) q.1)
    fun p => x (.inr (toLex (toLex (q.1, p.1.1), p.1.2), p.2))) ?_).congr (fun x => ?_)
    |>.mono (by simp) (by simp)
  · rintro ⟨g, y | p⟩
    exacts [(w568480 g y).w876644 _, .v910903 _]
  simp only [w278476, w781523]
  exact w279204 ⟨fun h g => funext fun k => congrFun h _,
    fun h => funext fun y => congrFun (h y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma w932013 {W : Type} {π : (w488775 G B × Fin (β + 1) × W → F) → Equiv.Perm (w488775 G B)}
    (H : w841702 s₂ a₂ (v639631 π) P₂) : w841702 s₂ a₂ (w142721 π) P₂ :=
  (H.comp (fun x => x ∘ Sum.map (fun z => (toLex (z.1, z.2.1), z.2.2))
    fun z => (toLex (z.1, z.2.1), z.2.2)) fun _ => .v910903 _).congr fun x =>
    w279204 ⟨fun h => funext fun k => congrFun h _,
      fun h => funext fun y => congrFun h (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma w399507 (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (w529675 G B β × w470272 L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_option]
  gcongr <;> omega

lemma w937787 (H₁ : w730619 (n * (β + 1)) b h s₁ a₁ P₁)
    (H₂ : w730619 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (w529675 G B β × w470272 L h Kv → F) → w654877,
      w333211 (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (w278476 (Fin r) (v908891 (w278476 (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, v393366 (r ≤ ·.1.1) x.curry → Φ x = v777704 (w954241 x.curry) := by
  induction r with
  | zero =>
    intro _ B hB
    obtain ⟨Φ, p, sg, e⟩ := w465834 (I := w529675 G B β) (w613442 := Fin L × Fin h) (Kv := Kv)
    refine ⟨Φ, (w333211.v376620 p sg fun _ => Fin.prod_univ_zero _).mono ?_ (Nat.zero_le _),
      fun x hx => e x (by simpa using hx)⟩
    have := w399507 (G := G) (β := β) hb (by omega : B + 1 ≤ n)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option] at this ⊢
    linarith
  | succ r ih =>
    intro hr B hB
    have hB' : 2 ^ h + B + 1 + r * 2 ^ h ≤ n := by linarith
    obtain ⟨Φ, hL, hΦ⟩ := ih (by omega) _ hB'
    obtain ⟨σ, hs, hσ⟩ := H₁ (v921748 (2 ^ h + B) β) (w470272 L h Kv) (fun c => .inl (⟨r, hr⟩, c))
      (by simp; first | omega | (gcongr <;> omega)) (by simp; omega)
    obtain ⟨π, hp, hπ⟩ := H₂ (w488775 G (2 ^ h + B)) (Fin (β + 1) × w470272 L h Kv)
      (fun c => (.last β, .inl (⟨r, hr⟩, c))) (by simp; first | omega | (gcongr <;> omega))
      (by simp; first | omega | (gcongr <;> omega))
    refine ⟨_, ((w280263 (G := G) hσ).use ((w932013 hπ).use hL)).v084743.v189870.mono
      (by linarith)
      (by linarith [w399507 (G := G) (B := 2 ^ h + B) (β := β) (n := n) hb (by omega)]),
      fun x hx => ?_⟩
    have P : v424760 ⟨r, hr⟩ x (fun g => σ (ext x g))
      (fun u i => (w163308 σ x).curry (toLex (u, i))) (π (w614348 (w163308 σ x))) :=
      ⟨fun g => hs (ext x g), fun _ _ _ => rfl, hp (w614348 (w163308 σ x))⟩
    exact (hΦ (w142721 π (w163308 σ x)) (P.spec.2 hx)).trans (w279204 P.spec.1)

variable {J w613442 : Type} [Fintype J] [Fintype w613442]

def w889972 (f : w529675 G B β → Option J) (f' : Fin L × Fin h → Option w613442)
    (x : J × (w613442 ⊕ Kv) ⊕ Unit → F)
    (y : w529675 G B β × w470272 L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma w602610 (f : w529675 G B β → Option J) (f' : Fin L × Fin h → Option w613442)
    (y : w529675 G B β × w470272 L h Kv) :
    w843220 (w889972 f f' · y) := by
  obtain ⟨p, t | _ | k⟩ := y <;> simp only [w889972, Sum.elim_inl, Sum.elim_inr] <;> cases f p <;>
    try cases f' t
  all_goals first | exact .const 0 | exact .const 1 | exact .v910903 _

lemma w489212 {f : w529675 G B β → Option J} {f' : Fin L × Fin h → Option w613442}
    (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (w613442 ⊕ Kv) → F) :
    v777704 (w954241 (w889972 f f' (Sum.elim x 0)).curry) = v648205 x := by
  refine w279204 ⟨fun H i j e k => ?_, fun H p q hp hq e k => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    simpa [w889972, hp, hq] using H p q (by simp [w889972, hp]) (by simp [w889972, hq])
      (fun t => by simp [w889972, hp, hq, e]) (some k)
  rcases hi : f p with _ | i <;> rcases hj : f q with _ | j <;> simp [w889972, hi, hj] at hp hq ⊢
  rcases k with _ | k
  · rfl
  refine H i j (fun t => ?_) k
  obtain ⟨u, hu⟩ := hf' (some t)
  simpa [w889972, hi, hj, hu] using e u

lemma w487573 (H₁ : w730619 (n * (β + 1)) b h s₁ a₁ P₁)
    (H₂ : w730619 ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (w513829 : card J ≤ (G + 1) * (B + 1) * (β + 1)) (w573381 : card w613442 + 1 ≤ L * h)
    (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    w333211 (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂)))
      (v648205 (J := J) (w613442 := w613442) (Kv := Kv))
      (w278476 (Fin L) (v908891 (w278476 (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, hL, hΦ⟩ := w937787 H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := w529675 G B β)
    (by simpa using w513829)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option w613442) (β := Fin L × Fin h)
    (by simpa using w573381)
  exact (hL.v107255 (w889972 (Function.partialInv e) (Function.invFun e'))
    (w602610 _ _)).congr fun x => ((hΦ _ fun _ _ _ _ _ _ _ _ _ t ht =>
      (Nat.not_le.2 t.1.2 ht).elim).trans (w489212 (fun j => ⟨e j, Function.partialInv_left
        e.injective j⟩) (Function.invFun_surjective e'.injective) x)).symm

end
end w357961.v810778.w421218
