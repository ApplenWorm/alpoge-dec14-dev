module
public import P.M54787

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace w432953
open v900361

section vars
variable (Q B R X w613442 w173335 w961230 w102026 : Type)
abbrev v052606 := Q × R ⊕ Q × (Bool ⊕ w613442) ⊕ B × (Bool ⊕ w613442) ⊕ B × (R ⊕ X) ⊕ Q × w173335 × w102026 ⊕ B × w961230 × w102026
abbrev v973332 := Q × X ⊕ v052606 Q B R X w613442 w173335 w961230 w102026
variable {Q B R X w613442 w173335 w961230 w102026}
def w835325 (q : Q) : R ⊕ X → v973332 Q B R X w613442 w173335 w961230 w102026 := Sum.elim (fun r => .inr (.inl (q, r))) fun i => .inl (q, i)
def w811915 (q : Q) (t : Bool ⊕ w613442) : v973332 Q B R X w613442 w173335 w961230 w102026 := .inr (.inr (.inl (q, t)))
def w765420 (b : B) (t : Bool ⊕ w613442) : v973332 Q B R X w613442 w173335 w961230 w102026 := .inr (.inr (.inr (.inl (b, t))))
def w292590 (b : B) (i : R ⊕ X) : v973332 Q B R X w613442 w173335 w961230 w102026 := .inr (.inr (.inr (.inr (.inl (b, i)))))
def w484984 (q : Q) (i : w173335 × w102026) : v973332 Q B R X w613442 w173335 w961230 w102026 := .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
def w452443 (b : B) (i : w961230 × w102026) : v973332 Q B R X w613442 w173335 w961230 w102026 := .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
def w293067 {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : v188849 T → ι → F) (j : v188849 T × I) (l : Λ) : F := z j.1 (v j.2 l)
end vars

variable {Q B R X w613442 w173335 w961230 w102026 N : Type} {T : ℕ}

def w312279 (e : R ↪ N) (p : R ⊕ X → F) : N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
lemma w691322 [Val] (e : R ↪ N) : (w312279 (X := X) e).Injective := by
  intro p q h
  funext i
  rcases i with r | i
  · simpa [w312279, e.injective.extend_apply] using congrFun h (.inl (e r))
  · simpa [w312279] using congrFun h (.inr i)
lemma w482708 [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    w843220 fun z : ι → F => w312279 e (fun i => z (v i)) n := by
  rcases n with m | i
  · exact w046022 e (fun r => v (.inl r)) m
  · exact ⟨v (.inr i), id, fun _ => rfl⟩

def v651521 (e : R ↪ N) (z : v973332 Q B R X w613442 w173335 w961230 w102026 → F) :
    (Q ⊕ B) × ((Bool ⊕ w613442) ⊕ N ⊕ X) ⊕ (Q × w173335 ⊕ B × w961230) × w102026 → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (w811915 q t)) (w312279 e fun i => z (w835325 q i)) p.2)
      fun b => Sum.elim (fun t => z (w765420 b t)) (w312279 e fun i => z (w292590 b i)) p.2)
    fun p => p.1.elim (fun q => z (w484984 q.1 (q.2, p.2))) fun b => z (w452443 b.1 (b.2, p.2))
lemma w314719 [Val] (e : R ↪ N) (k) : w843220 fun z : v973332 Q B R X w613442 w173335 w961230 w102026 → F => v651521 e z k := by
  rcases k with ⟨q | b, (t | n)⟩ | ⟨⟨q, j⟩ | ⟨b, j⟩, w⟩
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (v973332 Q B R X w613442 w173335 w961230 w102026) := ⟨w811915 q (.inl true)⟩
    exact w482708 e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (v973332 Q B R X w613442 w173335 w961230 w102026) := ⟨w765420 b (.inl true)⟩
    exact w482708 e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · exact ⟨_, id, fun _ => rfl⟩

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype w613442] [Fintype w173335] [Fintype w961230] [Fintype w102026]

def w643579 {w173335 : Type} [Fintype w173335] (E : (w102026 → F) → w654877) (w : w173335 × w102026 → F) : w654877 := ∏ j, E fun i => w (j, i)

lemma w287412 (e : R ↪ N) (E : (w102026 → F) → w654877) (z : v188849 T → v973332 Q B R X w613442 w173335 w961230 w102026 → F) :
    both w362597 (w174206 E) (fun g => v651521 e (z g)) =
      v777704 (w868128 (w293067 w811915 z) (w293067 w765420 z) (fun j => w312279 e (w293067 w835325 z j)) fun j => w312279 e (w293067 w292590 z j)) *
        ((∏ j, w643579 E (w293067 w484984 z j)) * ∏ j, w643579 E (w293067 w452443 z j)) := by
  unfold both w362597 w174206
  rw [w005883]
  congr 1
  · apply w279204
    rw [w343378 (ι := Unit) (fun _ => (Equiv.prodSumDistrib (v188849 T) Q B).symm) (fun _ => Equiv.injective _)
      (fun j _ => ⟨(), Equiv.prodSumDistrib _ _ _ j, by simp⟩) (fun _ _ _ _ _ => rfl), forall_const]
    unfold w868128
    apply iff_of_eq
    congr 1 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [w643579, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def v034729 (cd : ℕ → w613442 → F) (w501155 : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ w173335 × w102026 → F) → w654877)
    (R₁ : ((R ⊕ X) ⊕ w961230 × w102026 → F) → w654877) (z : v188849 T → v973332 Q B R X w613442 w173335 w961230 w102026 → F) : w654877 :=
  v777704 (∀ j, ∑ q, w361913 w501155 (fun r => w293067 w835325 z q (.inl r)) j ≤ σ) *
    w917848 cd R₀ R₁ (fun q => ¬ w767388 σ₁ w501155 fun r => w293067 w835325 z q (.inl r)) (w293067 w835325 z) (w293067 w811915 z) (w293067 w765420 z) (w293067 w292590 z)
      (w293067 w484984 z) (w293067 w452443 z)

variable {cd : ℕ → w613442 → F} {w501155 : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ w173335 × w102026 → F) → w654877}
  {R₁ : ((R ⊕ X) ⊕ w961230 × w102026 → F) → w654877}

lemma w578553 (h₀ : ∀ x, w849728 (R₀ x)) (h₁ : ∀ x, w849728 (R₁ x)) (z : v188849 T → v973332 Q B R X w613442 w173335 w961230 w102026 → F) :
    w849728 (v034729 cd w501155 σ σ₁ R₀ R₁ z) := by
  unfold v034729 w917848 w117493 w346881
  refine w849728.mul (w849728.v777704 _) (w849728.mul (w849728.v777704 _) (w849728.mul (w849728.v227210 fun j => ?_) (w849728.v227210 fun j => ?_)))
  · exact w849728.mul (w849728.v777704 _) (w849728.v947633 (w849728.v777704 _) (h₀ _))
  · exact w849728.v947633 (h₁ _) (w849728.v777704 _)

lemma w358225 {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → w654877) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [w237577]
  exact w647255 (fun a : G → S × Λ → F => ∑ b : G → A → F, f fun g => Sum.elim (a g) (b g))

private def mk (κ : v188849 T × Q → R → F) (c : v188849 T × Q → Bool ⊕ w613442 → F) (c' : v188849 T × B → Bool ⊕ w613442 → F)
    (y : v188849 T × B → R ⊕ X → F) (w : v188849 T × Q → w173335 × w102026 → F) (w' : v188849 T × B → w961230 × w102026 → F) :
    v188849 T → v052606 Q B R X w613442 w173335 w961230 w102026 → F := fun g =>
  Sum.elim (fun l => κ (g, l.1) l.2) <| Sum.elim (fun l => c (g, l.1) l.2) <| Sum.elim (fun l => c' (g, l.1) l.2) <|
    Sum.elim (fun l => y (g, l.1) l.2) <| Sum.elim (fun l => w (g, l.1) l.2) fun l => w' (g, l.1) l.2

private lemma v896712 (Φ : (v188849 T → v052606 Q B R X w613442 w173335 w961230 w102026 → F) → w654877) :
    ∑ u, Φ u = ∑ κ, ∑ c, ∑ c', ∑ y, ∑ w, ∑ w', Φ (mk κ c c' y w w') := by
  rw [w358225]; refine sum_congr rfl fun κ _ => ?_
  rw [w358225]; refine sum_congr rfl fun c _ => ?_
  rw [w358225]; refine sum_congr rfl fun c' _ => ?_
  rw [w358225]; refine sum_congr rfl fun y _ => ?_
  rw [w358225]; refine sum_congr rfl fun w _ => ?_
  exact w647255 _

theorem w797887 (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (v188849 T × B))
    (hcd : ∀ a < card (v188849 T × B), ∀ b < card (v188849 T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (w102026 → F) → w654877} (hE : E 0 = 1) {V : (R → F) → (X → F) → w654877}
    (h₀ : ∀ κ, w767388 σ₁ w501155 κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * w643579 E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * w643579 E w) (x : v188849 T → Q × X → F) :
    ∑ u : v188849 T → v052606 Q B R X w613442 w173335 w961230 w102026 → F, v034729 cd w501155 σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both w362597 (w174206 E) (fun g => v651521 e (Sum.elim (x g) (u g))) =
      ∑ κ : v188849 T × Q → R → F, v777704 (∀ j, ∑ q, w361913 w501155 (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have hw : ∀ (J : Type) [Fintype J], w643579 (w102026 := w102026) (w173335 := J) E 0 = 1 := fun J _ => prod_eq_one fun _ _ => hE
  rw [v896712]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ (c : v188849 T × Q → Bool ⊕ w613442 → F) (c' : v188849 T × B → Bool ⊕ w613442 → F) (y : v188849 T × B → R ⊕ X → F)
      (w : v188849 T × Q → w173335 × w102026 → F) (w' : v188849 T × B → w961230 × w102026 → F), w293067 w835325 (fun g => Sum.elim (x g) (mk κ c c' y w w' g)) =
      fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i) := by
    intro c c' y w w'; funext j l; rcases l with r | i <;> rfl
  trans v777704 (∀ j, ∑ q, w361913 w501155 (κ q) j ≤ σ) * ∑ c, ∑ c' : v188849 T × B → Bool ⊕ w613442 → F, ∑ y, ∑ w, ∑ w',
    w917848 cd R₀ R₁ (fun q => ¬ w767388 σ₁ w501155 (κ q)) (fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i)) c c' y w w' *
      (v777704 (w868128 c c' (fun j => w312279 e (Sum.elim (κ j) fun i => x j.1 (j.2, i))) fun j => w312279 e (y j)) *
        ((∏ j, w643579 E (w j)) * ∏ j, w643579 E (w' j)))
  · simp only [mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => sum_congr rfl fun y _ => sum_congr rfl fun w _ =>
      sum_congr rfl fun w' _ => ?_
    rw [w287412, v034729, hp, mul_assoc]
    rfl
  · by_cases hB : ∀ j, ∑ q, w361913 w501155 (κ q) j ≤ σ
    · rw [w078902 (w650698 hl hσ hB) hcd R₀ R₁ (hw w173335) (hw w961230) (w691322 e)]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      split_ifs with h
      · exact (h₀ _ h _).symm
      · exact (h₁ _ _).symm
    · simp only [w689352 hB, zero_mul]

theorem w411729 {w x s₀ s₁ : ℕ} (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : w613442 ≃ Fin w)
    (h₀ : w646382 s₀ R₀) (h₁ : w646382 s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    w152878 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (w173335 × w102026) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (w961230 × w102026)))))) (x * T ^ 2)
      (v034729 (T := T) (Q := Q) (B := B) (v775217 e) w501155 σ σ₁ R₀ R₁) := by
  subst hw
  have w246440 : card (v188849 T) = 2 ^ T := by simp
  have w216465 : card w613442 = T + T := by simpa using Fintype.card_congr e
  have h5 : 100 * T ≤ T ^ 5 := by
    have : 100 ≤ T ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hT 4)
    rw [pow_succ]; exact Nat.mul_le_mul_right T this
  have hA : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have w290141 : card Q + card B + 1 ≤ 2 ^ T :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (h3.trans h4)
  have lit : ∀ {ι : Type} (i : ι), w843220 fun v : ι → F => v i := fun i => ⟨i, id, fun _ => rfl⟩
  have hb := w379299.v376620 (I := Unit) (w741851 (σ := σ) hl hR (κ := fun (v : v973332 Q B R X w613442 w173335 w961230 w102026 → F) q r => v (w835325 q (.inl r)))
    fun q r => lit _)
  have hc : w152878 (x * T ^ 4) (x * T ^ 2) fun z : v188849 T → v973332 Q B R X w613442 w173335 w961230 w102026 → F =>
      v777704 (w678231 (v775217 e) (w293067 w811915 z) (w293067 w765420 z)) := by
    refine (w379299.v425603 (I := Unit) (κ := Q × (Bool ⊕ w613442) ⊕ B × (Bool ⊕ w613442)) hT
      (f := fun _ y => v777704 (w678231 (v775217 e) (fun (j : v188849 T × Q) t => y (j.1, .inl (j.2, t)))
        fun (j : v188849 T × B) t => y (j.1, .inr (j.2, t))))
      (fun _ => ?_) ?_ h4).w876644 (Sum.elim (fun p => w811915 p.1 p.2) fun p => w765420 p.1 p.2)
    · rcases isEmpty_or_nonempty (Q ⊕ B) with hE | hE
      · have : IsEmpty Q := ⟨fun q => hE.false (.inl q)⟩
        have : IsEmpty B := ⟨fun b => hE.false (.inr b)⟩
        exact @w516496.mono Val.v509967 _ _ _ _ _ (@w051011 Val.v509967 _ _) le_rfl fun y =>
          (w147641 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩).symm
      · have : Nonempty (v188849 T × (Q × (Bool ⊕ w613442) ⊕ B × (Bool ⊕ w613442))) := by
          obtain ⟨q | b⟩ := hE
          exacts [⟨(0, .inl (q, .inl true))⟩, ⟨(0, .inr (b, .inl true))⟩]
        refine @w550935 Val.v509967 _ _ _ _ (@w368529 Val.v509967 _ (v188849 T × Q) (v188849 T × B) _ _ _ _ _ _ e ?_ ?_ _ _ (fun _ _ => lit _)
          (fun _ _ => lit _)) ?_
        · simp only [Fintype.card_prod, w246440, pow_add]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        · simp only [Fintype.card_prod, w246440, pow_add]
          exact Nat.mul_le_mul_left _ (by omega)
        · simp only [Fintype.card_prod, w246440]
          calc 10 * (2 ^ T * card Q + 2 ^ T * card B + 1) * (T + T + 1)
              = (2 ^ T * card Q + 2 ^ T * card B + 1) * (10 * (T + T + 1)) := by ring
            _ ≤ 2 ^ T * (card Q + card B + 1) * T ^ 5 := Nat.mul_le_mul (by nlinarith) (by omega)
            _ = 2 ^ T * ((card Q + card B + 1) * T ^ 5) := by ring
            _ ≤ x * 2 ^ T := by rw [mul_comm x]; exact Nat.mul_le_mul_left _ h3
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, w216465]
      have : (card Q + card B) * (2 + (T + T)) < (card Q + card B + 1) * T ^ 5 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
      nlinarith
  have hq : ∀ q : Q, w516496 (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (w173335 × w102026) + 10 * s₀))
      fun v : v973332 Q B R X w613442 w173335 w961230 w102026 → F => v777704 (v (w811915 q (.inl true)) = 1 ↔ ¬ w767388 σ₁ w501155 fun r => v (w835325 q (.inl r))) *
        w117493 R₀ (v (w811915 q (.inl true))) (fun i => v (w835325 q i)) fun i => v (w484984 q i) := by
    intro q
    have : Nonempty (v973332 Q B R X w613442 w173335 w961230 w102026) := ⟨w811915 q (.inl true)⟩
    have w574969 : card R < 2 ^ (T + 1) := by
      have : 0 < card Q := Fintype.card_pos_iff.mpr ⟨q⟩
      rw [pow_succ]; nlinarith
    exact w516496.mul (w728454 (σ := σ₁) hl w574969 (κ := fun v r => v (w835325 q (.inl r))) (fun r => lit _) (lit (w811915 q (.inl true))))
      (w189750 h₀ (lit (w811915 q (.inl true))) (fun i => lit (w835325 q i)) fun i => lit (w484984 q i))
  have hbq : ∀ b : B, w516496 (10 * s₁ + 10 * (card (R ⊕ X) + card (w961230 × w102026)))
      fun v : v973332 Q B R X w613442 w173335 w961230 w102026 → F => w346881 R₁ (v (w765420 b (.inl true))) (fun i => v (w292590 b i)) fun i => v (w452443 b i) := by
    intro b
    have : Nonempty (v973332 Q B R X w613442 w173335 w961230 w102026) := ⟨w765420 b (.inl true)⟩
    exact w919392 h₁ (lit (w765420 b (.inl true))) (fun i => lit (w292590 b i)) fun i => lit (w452443 b i)
  have hf := w379299.v807956 (I := Unit) (T := T) (w516496.mul (w613196 hq) (w613196 hbq))
  refine (hb.mul (hc.mul hf)).mono le_rfl (by simp) fun _ z => ?_
  rw [v034729, w917848, Fintype.prod_prod_type, Fintype.prod_prod_type, ← prod_mul_distrib]
  rfl

end w432953

end
end w357961.v810778
