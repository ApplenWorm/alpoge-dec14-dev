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
lemma w691322 [Val] (e : R ↪ N) : (w312279 (X := X) e).Injective := fun p p' h => by
  have h1 := (w286000 e (fun r => p (.inl r)) fun r => p' (.inl r)).1 fun n => congrFun h (.inl n)
  funext i
  cases i with
  | inl r => exact h1 r
  | inr i => exact congrFun h (.inr i)
lemma w482708 [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    w843220 fun z : ι → F => w312279 e (fun i => z (v i)) n := by
  cases n with
  | inl n => exact w046022 e (fun r => v (.inl r)) n
  | inr i => exact w843220.v910903 _

def v651521 (e : R ↪ N) (z : v973332 Q B R X w613442 w173335 w961230 w102026 → F) :
    (Q ⊕ B) × ((Bool ⊕ w613442) ⊕ N ⊕ X) ⊕ (Q × w173335 ⊕ B × w961230) × w102026 → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (w811915 q t)) (w312279 e fun i => z (w835325 q i)) p.2)
      fun b => Sum.elim (fun t => z (w765420 b t)) (w312279 e fun i => z (w292590 b i)) p.2)
    fun p => p.1.elim (fun q => z (w484984 q.1 (q.2, p.2))) fun b => z (w452443 b.1 (b.2, p.2))
lemma w314719 [Val] (e : R ↪ N) (k) : w843220 fun z : v973332 Q B R X w613442 w173335 w961230 w102026 → F => v651521 e z k := by
  rcases k with ⟨q | b, t | n⟩ | ⟨q | b, i⟩
  · exact w843220.v910903 _
  · exact haveI : Nonempty (v973332 Q B R X w613442 w173335 w961230 w102026) := ⟨w811915 q (.inl true)⟩; w482708 e (w835325 q) n
  · exact w843220.v910903 _
  · exact haveI : Nonempty (v973332 Q B R X w613442 w173335 w961230 w102026) := ⟨w765420 b (.inl true)⟩; w482708 e (w292590 b) n
  · exact w843220.v910903 _
  · exact w843220.v910903 _

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype w613442] [Fintype w173335] [Fintype w961230] [Fintype w102026]

def w643579 {w173335 : Type} [Fintype w173335] (E : (w102026 → F) → w654877) (w : w173335 × w102026 → F) : w654877 := ∏ j, E fun i => w (j, i)

lemma w287412 (e : R ↪ N) (E : (w102026 → F) → w654877) (z : v188849 T → v973332 Q B R X w613442 w173335 w961230 w102026 → F) :
    both w362597 (w174206 E) (fun g => v651521 e (z g)) =
      v777704 (w868128 (w293067 w811915 z) (w293067 w765420 z) (fun j => w312279 e (w293067 w835325 z j)) fun j => w312279 e (w293067 w292590 z j)) *
        ((∏ j, w643579 E (w293067 w484984 z j)) * ∏ j, w643579 E (w293067 w452443 z j)) := by
  unfold both
  congr 1
  · let ε := (Equiv.prodSumDistrib (v188849 T) Q B).symm
    rw [w362597, w005883, w343378 (I := fun _ : Unit => v188849 T × Q ⊕ v188849 T × B) (fun _ => ε) (fun _ => ε.injective)
      (fun j _ => ⟨(), ε.surjective j⟩) fun _ _ _ _ _ => rfl, Unique.forall_iff, w868128]
    congr 2 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [w174206, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def v034729 (cd : ℕ → w613442 → F) (w501155 : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ w173335 × w102026 → F) → w654877)
    (R₁ : ((R ⊕ X) ⊕ w961230 × w102026 → F) → w654877) (z : v188849 T → v973332 Q B R X w613442 w173335 w961230 w102026 → F) : w654877 :=
  v777704 (∀ j, ∑ q, w361913 w501155 (fun r => w293067 w835325 z q (.inl r)) j ≤ σ) *
    w917848 cd R₀ R₁ (fun q => ¬ w767388 σ₁ w501155 fun r => w293067 w835325 z q (.inl r)) (w293067 w835325 z) (w293067 w811915 z) (w293067 w765420 z) (w293067 w292590 z)
      (w293067 w484984 z) (w293067 w452443 z)

variable {cd : ℕ → w613442 → F} {w501155 : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ w173335 × w102026 → F) → w654877}
  {R₁ : ((R ⊕ X) ⊕ w961230 × w102026 → F) → w654877}

lemma w578553 (h₀ : ∀ x, w849728 (R₀ x)) (h₁ : ∀ x, w849728 (R₁ x)) (z : v188849 T → v973332 Q B R X w613442 w173335 w961230 w102026 → F) :
    w849728 (v034729 cd w501155 σ σ₁ R₀ R₁ z) :=
  (w849728.v777704 _).mul ((w849728.v777704 _).mul ((w849728.v227210 fun _ => (w849728.v777704 _).mul ((w849728.v777704 _).v947633 (h₀ _))).mul
    (w849728.v227210 fun _ => (h₁ _).v947633 (w849728.v777704 _))))

lemma w358225 {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → w654877) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [w237577, w647255]

theorem w797887 (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (v188849 T × B))
    (hcd : ∀ a < card (v188849 T × B), ∀ b < card (v188849 T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (w102026 → F) → w654877} (hE : E 0 = 1) {V : (R → F) → (X → F) → w654877}
    (h₀ : ∀ κ, w767388 σ₁ w501155 κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * w643579 E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * w643579 E w) (x : v188849 T → Q × X → F) :
    ∑ u : v188849 T → v052606 Q B R X w613442 w173335 w961230 w102026 → F, v034729 cd w501155 σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both w362597 (w174206 E) (fun g => v651521 e (Sum.elim (x g) (u g))) =
      ∑ κ : v188849 T × Q → R → F, v777704 (∀ j, ∑ q, w361913 w501155 (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have w579066 : ∀ (w173335 : Type) [Fintype w173335], w643579 E (0 : w173335 × w102026 → F) = 1 := fun w173335 _ => prod_eq_one fun _ _ => hE
  simp only [w287412, w358225, w647255 (X := v188849 T) (S := B) (Λ := w961230 × w102026)]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ u : v188849 T → _ → F, w293067 w835325 (fun g => Sum.elim (x g) (Sum.elim (fun l => κ (g, l.1) l.2) (u g)) :
      v188849 T → v973332 Q B R X w613442 w173335 w961230 w102026 → F) = fun q => Sum.elim (κ q) fun i => x q.1 (q.2, i) := fun u => by
    funext q i
    cases i <;> rfl
  simp only [v034729, hp, Sum.elim_inl, mul_assoc, ← mul_sum]
  by_cases hκ : ∀ j, ∑ q, w361913 w501155 (κ q) j ≤ σ
  swap
  · simp only [w689352 hκ, zero_mul]
  congr 1
  refine (w078902 (w650698 hl hσ hκ) hcd R₀ R₁ (w579066 w173335) (w579066 w961230) (w691322 e) _).trans (prod_congr rfl fun q _ => ?_)
  split_ifs with a
  exacts [(h₀ _ a _).symm, (h₁ ..).symm]

theorem w411729 {w x s₀ s₁ : ℕ} (hl : ∀ r j, w501155 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : w613442 ≃ Fin w)
    (h₀ : w646382 s₀ R₀) (h₁ : w646382 s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    w152878 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (w173335 × w102026) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (w961230 × w102026)))))) (x * T ^ 2)
      (v034729 (T := T) (Q := Q) (B := B) (v775217 e) w501155 σ σ₁ R₀ R₁) := by
  have hw' : card w613442 = T + T := by rw [Fintype.card_congr e, Fintype.card_fin, hw]
  have T5 : 100 * T ≤ T ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by omega : 100 ≤ T).trans (Nat.le_self_pow (by simp) T))
  have hx : (card Q + card B + 1) * (100 * T) ≤ x := (Nat.mul_le_mul_left _ T5).trans h3
  have hq : card Q + card B + 1 ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ (by omega)).trans (hx.trans h4)
  have p0 := Nat.two_pow_pos T
  have w246440 : ∀ (I : Type) [Fintype I], card (v188849 T × I) = 2 ^ T * card I := fun I _ => by simp
  have c0 : w646382 (x * 2 ^ T) fun y : v188849 T × ((Q ⊕ B) × (Bool ⊕ w613442)) → F =>
      v777704 (w678231 (v775217 e) (fun (j : v188849 T × Q) t => y (j.1, .inl j.2, t))
        fun (j : v188849 T × B) t => y (j.1, .inr j.2, t)) := by
    let := Val.v509967
    rcases isEmpty_or_nonempty (Q ⊕ B) with h | h
    · have : IsEmpty Q := ⟨fun q => h.elim (.inl q)⟩
      have : IsEmpty B := ⟨fun q => h.elim (.inr q)⟩
      exact w987486 w051011 fun y => w147641 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    refine w550935 (w368529 e ?_ ?_ (fun _ _ => w843220.v910903 _) fun _ _ => w843220.v910903 _) ?_
    · rw [w246440, hw, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by omega) p0
    · rw [w246440, hw, pow_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [w246440, w246440, hw]
      calc _ ≤ 10 * (2 ^ T * (card Q + card B + 1)) * (10 * T) := by gcongr <;> [nlinarith; omega]
        _ = (card Q + card B + 1) * (100 * T) * 2 ^ T := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hx
  have c1 := (w379299.v425603 (I := Unit) hT (fun _ => c0) (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, hw']
    nlinarith) h4).w876644 (κ := v973332 Q B R X w613442 w173335 w961230 w102026) fun p => p.1.elim w811915 w765420 p.2
  have c2 : w516496 (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (w173335 × w102026) + 10 * s₀)))
      fun z : v973332 Q B R X w613442 w173335 w961230 w102026 → F => ∏ q, v777704 (z (w811915 q (.inl true)) = 1 ↔
        ¬ w767388 σ₁ w501155 fun r => z (w835325 q (.inl r))) *
        w117493 R₀ (z (w811915 q (.inl true))) (fun i => z (w835325 q i)) fun i => z (w484984 q i) := w613196 fun q => by
    have : Nonempty (v973332 Q B R X w613442 w173335 w961230 w102026) := ⟨w811915 q (.inl true)⟩
    have : card R ≤ card Q * card R := Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨q⟩)
    exact (w728454 hl (by rw [pow_succ]; omega) (fun _ => w843220.v910903 _) (w843220.v910903 _)).mul
      (w189750 h₀ (w843220.v910903 _) (fun _ => w843220.v910903 _) fun _ => w843220.v910903 _)
  have w915672 : w516496 (card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (w961230 × w102026))))
      fun z : v973332 Q B R X w613442 w173335 w961230 w102026 → F => ∏ b,
        w346881 R₁ (z (w765420 b (.inl true))) (fun i => z (w292590 b i)) fun i => z (w452443 b i) := w613196 fun b => by
    have : Nonempty (v973332 Q B R X w613442 w173335 w961230 w102026) := ⟨w765420 b (.inl true)⟩
    exact w919392 h₁ (w843220.v910903 _) (fun _ => w843220.v910903 _) fun _ => w843220.v910903 _
  refine ((w379299.v376620 (w741851 (σ := σ) hl hR (κ := fun (z : v973332 Q B R X w613442 w173335 w961230 w102026 → F) q r => z (w835325 q (.inl r)))
    fun _ _ => w843220.v910903 _)).mul (c1.mul (w379299.v807956 (c2.mul w915672)))).mono le_rfl (by simp) fun _ z => ?_
  simp only [v034729, w917848, Fintype.prod_prod_type, prod_mul_distrib (s := (univ : Finset (v188849 T)))]
  rfl

end w432953

open v900361 w432953 in
theorem w077169 [Val] {P : w110169} {k σ₁ nR T w103826 x : ℕ} {w851052 sz : Bool → ℕ} {X w102026 Q R : Type} [Fintype X] [Fintype w102026]
    [Fintype Q] [Fintype R] {E : (w102026 → F) → w654877} {f : (X → F) → w654877} {w501155 : R → Option (ℕ × Bool)}
    {V : (R → F) → (X → F) → w654877} (hV : v162585 P k f w501155 V) (hR : card R ≤ nR)
    (h : ∀ w641148, ∃ w283858 : ((R ⊕ X) ⊕ Fin (w851052 w641148) × w102026 → F) → w654877, w646382 (sz w641148) w283858 ∧ (∀ x, w849728 (w283858 x)) ∧
      ∀ κ, w641148 = true ∨ w767388 σ₁ w501155 κ → ∀ x,
        V κ x = ∑ w, w283858 (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (w103826 * 2 ^ T))
    (h3 : (card Q + w103826 + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    v930451 P.w196953 P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + w851052 false * card w102026 + nR + (k + 1) * T) +
            w103826 * (sz true + w851052 true * card w102026 + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + w851052 false * card w102026 + 3 * T) + w103826 * (nR + card X + w851052 true * card w102026 + 3 * T)⟩
      (w174206 (T := T) (J := Q) f) (both (w362597 (J := Q ⊕ Fin w103826) (w613442 := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (w174206 (J := Q × Fin (w851052 false) ⊕ Fin w103826 × Fin (w851052 true)) E)) := by
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left w103826 hR
  have w246440 : card (v188849 T × Fin w103826) = w103826 * 2 ^ T := by simp [mul_comm]
  have hW : w103826 ≤ 2 ^ T := by
    have : 0 < T ^ 5 := Nat.pow_pos (by omega)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  refine ⟨v052606 Q (Fin w103826) R X (Fin T ⊕ Fin T) (Fin (w851052 false)) (Fin (w851052 true)) w102026, inferInstance,
    v034729 (v775217 finSumFinEquiv) w501155 P.σ σ₁ R₀ R₁, v651521 e, ?_,
    (w411729 hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl fun _ _ => rfl,
    fun z => ⟨by simpa using (w578553 s₀ s₁ z).w847700, (w578553 s₀ s₁ z).f670928⟩, w314719 e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T), Nat.mul_le_mul_left w103826 (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      have : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left k this]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c, 2 * k * (T + 1) ^ 2 = d,
      w851052 false * card w102026 = u, w851052 true * card w102026 = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm w103826, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := v188849 T × Q) (by simpa [mul_comm] using h1)
      (fun (_ : v188849 T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => w849728.v122109.f670928) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [w174206, Fintype.prod_prod_type]
    · rw [w797887 hV.1 (w246440 ▸ h2) (w626759 _ ?_) e h0 (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      · simp
      · rw [w246440, pow_add]
        exact Nat.mul_le_mul_right _ hW

end
end w357961.v810778
