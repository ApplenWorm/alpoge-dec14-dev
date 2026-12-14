import Mathlib
import P.M26497

set_option autoImplicit false
noncomputable section
namespace w399838.U.v129527
open w581521 Matrix

section
variable {n : ℕ}

theorem w195170 (A : Matrix (Fin n) (Fin n) ℝ) (h : A ^ 3 = -A) : (A.rank : ℝ) = -(A ^ 2).trace := by
  set E : Matrix (Fin n) (Fin n) ℝ := -(A ^ 2) with hE
  have w129952 : E * A = A := by
    rw [hE, neg_mul, ← pow_succ, h, neg_neg]
  have w732227 : A * -A = E := by rw [hE, mul_neg, ← sq]
  have w759487 : E * E = E := by
    calc E * E = -(A ^ 2) * E := rfl
      _ = -(A * (A * E)) := by rw [sq, neg_mul, mul_assoc]
      _ = -(A * A) := by
        rw [show A * E = -(A ^ 3) by rw [hE, mul_neg, ← pow_succ']]
        rw [h, neg_neg]
      _ = E := by rw [hE, sq]
  have hr : A.rank = E.rank := by
    apply le_antisymm
    · calc A.rank = (E * A).rank := by rw [w129952]
        _ ≤ E.rank := Matrix.rank_mul_le_left _ _
    · calc E.rank = (A * -A).rank := by rw [w732227]
        _ ≤ A.rank := Matrix.rank_mul_le_left _ _
  have hi : IsIdempotentElem E.mulVecLin := by
    show E.mulVecLin * E.mulVecLin = E.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, w759487]
  have ht : LinearMap.trace ℝ _ E.mulVecLin = (E.rank : ℝ) := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  have w342257 : LinearMap.trace ℝ _ E.mulVecLin = E.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)), LinearMap.toMatrix_eq_toMatrix',
      ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  rw [hr, ← ht, w342257, hE, Matrix.trace_neg]

variable (L : w148367 n)

theorem w148134 : Continuous fun J : Fin n → ℝ => -((ad L ℝ J) ^ 2).trace := by
  unfold ad
  fun_prop

theorem w126603 {J J' : Fin n → ℝ} (h : J' ∈ v202846 L J) : v202846 L J' = v202846 L J :=
  (connectedComponentIn_eq h).symm

theorem w082110 {J J' : Fin n → ℝ} (h : J' ∈ v202846 L J) : w293545 L J' = w293545 L J := by
  have hs : IsPreconnected (v202846 L J) := isPreconnected_connectedComponentIn
  have w513829 : J ∈ v202846 L J := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨J', h⟩)
  have key : ∀ a ∈ v202846 L J, ∀ b ∈ v202846 L J, (ad L ℝ a).rank ≤ (ad L ℝ b).rank := by
    intro a ha b hb
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    have hf := (w148134 L).continuousOn (s := v202846 L J)
    have w573381 : ∀ p ∈ v202846 L J, -((ad L ℝ p) ^ 2).trace = ((ad L ℝ p).rank : ℝ) := fun p hp =>
      (w195170 _ (connectedComponentIn_subset _ _ hp).1).symm
    have hmem : ((ad L ℝ b).rank : ℝ) + 1 / 2 ∈ Set.Icc (-((ad L ℝ b) ^ 2).trace) (-((ad L ℝ a) ^ 2).trace) := by
      rw [w573381 b hb, w573381 a ha]
      constructor
      · linarith
      · have : ((ad L ℝ b).rank : ℝ) + 1 ≤ (ad L ℝ a).rank := by exact_mod_cast hlt
        linarith
    obtain ⟨p, hp, w710571⟩ := hs.intermediate_value hb ha hf hmem
    dsimp only at w710571
    rw [w573381 p hp] at w710571
    have h2 : ((2 * (ad L ℝ p).rank : ℕ) : ℝ) = ((2 * (ad L ℝ b).rank + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 := Nat.cast_injective h2
    omega
  unfold w293545
  rw [le_antisymm (key J' h J w513829) (key J w513829 J' h)]

end

section
variable {n : ℕ} (L : w148367 n)

def w979483 (w806956 : Set (Fin n → ℝ)) (d : ℕ) (J : Fin n → ℝ) (B : Fin n → Fin d → ℂ) : Prop :=
  J ∈ w806956 ∧ (ad L ℝ J).map Complex.ofReal * Matrix.of B = Complex.I • Matrix.of B ∧ (Matrix.of B).rank = d

def w421224 (w806956 : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop :=
  AnalyticOn ℂ f {B | ∃ J, w979483 L w806956 d J B} ∧
  (∀ J B, w979483 L w806956 d J B → ∀ g : Matrix (Fin d) (Fin d) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B) ∧
  (∀ γ ∈ Γ, ∀ J B, w979483 L w806956 d J B → f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B) ∧
  ∃ C : ℝ, ∀ J B, w979483 L w806956 d J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * w825663 L ℂ * Matrix.of B).det‖ ^ k ≤ C

theorem w727371 {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ} {f : w196953 L J₀ → ℂ} :
    w232148 L J₀ Γ k f ↔ w421224 L (v202846 L J₀) (w293545 L J₀) Γ k f :=
  ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

def w599712 (w806956 : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set ((Fin n → Fin d → ℂ) → ℂ), (∀ f ∈ T, ∃ k, w421224 L w806956 d Γ k f) ∧
    W = {J ∈ w806956 | ∀ f ∈ T, ∀ B, w979483 L w806956 d J B → f B = 0}

theorem w742463 {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {W : Set (Fin n → ℝ)} :
    v556251 L J₀ Γ W ↔ w599712 L (v202846 L J₀) (w293545 L J₀) Γ W :=
  ⟨fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk⟩ := hT f hf; ⟨k, (w727371 L).1 hk⟩, e⟩,
   fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk⟩ := hT f hf; ⟨k, (w727371 L).2 hk⟩, e⟩⟩

variable {L} {J J' : Fin n → ℝ} (h1 : v202846 L J' = v202846 L J) (h2 : w293545 L J' = w293545 L J)
include h1 h2

theorem w773417 : v556251 L J' = v556251 L J := by
  funext Γ W
  apply propext
  rw [w742463, w742463, h1, h2]

theorem w690588 : w989219 L J' = w989219 L J := by
  funext Γ W
  unfold w989219
  rw [w773417 h1 h2]

theorem w286745 : v043199 L J' = v043199 L J := by
  funext Γ W
  unfold v043199
  rw [w690588 h1 h2]

theorem w323255 : w581521.dim L J' = w581521.dim L J := by
  funext Γ W
  unfold w581521.dim
  rw [w286745 h1 h2]

omit h2 in
theorem w844385 : v232593 L J' = v232593 L J := by
  funext U
  unfold v232593
  rw [h1]

omit h2 in
theorem w676123 : w733592 L J' = w733592 L J := by
  funext Γ S
  unfold w733592
  rw [w844385 h1]

theorem w899123 : w316019 L J' = w316019 L J := by
  funext Γ W
  unfold w316019
  rw [w676123 h1, w323255 h1 h2]

theorem w450013 : w061664 L J' = w061664 L J := by
  funext Γ V W
  unfold w061664
  rw [w690588 h1 h2, w899123 h1 h2]

omit h2 in
theorem w975816 : w323984 L J' = w323984 L J := by
  funext γ
  unfold w323984
  rw [h1]

end

section
variable {n : ℕ} (L : w148367 n)
open MvPolynomial

def w500268 (w806956 : Set (Fin n → ℝ)) (d : ℕ) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (W : Set (Fin n → ℝ)) :
    Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, w979483 L w806956 d J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

def w333690 (w806956 : Set (Fin n → ℝ)) (d : ℕ) (lv : ℕ → Subgroup (GL (Fin n) ℤ)) {r : ℕ}
    (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (M R : ℕ) (ζ : ℂ) : Prop :=
  r ≤ R ∧
  (∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, w421224 L w806956 d (lv M) k (θ i)) ∧
    ∀ j f, w421224 L w806956 d (lv M) (k * j) f → ∀ x ∈ w500268 L w806956 d θ w806956, ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, w979483 L w806956 d J B → f B * eval (θ · B) Q = eval (θ · B) P) ∧
  0 ∉ w500268 L w806956 d θ w806956 ∧
  (∀ J ∈ w806956, ∀ J' ∈ w806956, w500268 L w806956 d θ {J} = w500268 L w806956 d θ {J'} → ∃ γ ∈ lv M, J' = v089970 γ J) ∧
  (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ w399838.w117227 R P ∧ aeval (fun _ => ζ) P = 0) ∧
  ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, w399838.w117227 R P) ∧ w500268 L w806956 d θ w806956 =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

theorem w482485 {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → w196953 L J₀ → ℂ} {M R : ℕ} {ζ : ℂ} :
    w399838.v827334 L J₀ θ M R ζ ↔ w333690 L (v202846 L J₀) (w293545 L J₀) (w399838.w499190 L J₀) θ M R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (w727371 L).1 (c i), fun j f hf => e j f ((w727371 L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
     ⟨a, ⟨k, b, c, fun i => (w727371 L).2 (e i), fun j f hf => g j f ((w727371 L).1 hf)⟩, p, q, s, t⟩⟩

def w042618 (w806956 : Set (Fin n → ℝ)) (d : ℕ) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (K : Set ℂ) (δ : ℝ)
    (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ w806956 | ∀ P ∈ 𝒢, ∀ x ∈ w500268 L w806956 d θ {J}, eval x P = 0}

def w228032 (w806956 : Set (Fin n → ℝ)) (d : ℕ) (w348806 w478512 : Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop)
    (w060384 : Set (Fin n → ℝ) → Prop) (w403576 : ℝ → Set (Fin n → ℝ) → Prop) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ)
    (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | w348806 V W}.Finite ∧ ({W | w348806 V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, w348806 V W → (∃ Z, w042618 L w806956 d θ K ω Z ∧ w478512 W Z) ∧
      ∃ S, IsLeast {S | w060384 S ∧ W ⊆ S} S ∧ w403576 ω' S

def w473997 (w806956 : Set (Fin n → ℝ)) (d : ℕ) (lv : ℕ → Subgroup (GL (Fin n) ℤ))
    (w056596 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop)
    (w348806 w478512 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop)
    (w060384 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop) (w403576 : Subgroup (GL (Fin n) ℤ) → ℝ → Set (Fin n → ℝ) → Prop)
    {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), lv M ≤ Γ → Γ ≤ lv 1 → ∀ V, w056596 Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), w399838.v715206 D K ∧ ζ ∈ K ∧ w042618 L w806956 d θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → w399838.v715206 D K → ζ ∈ K → w042618 L w806956 d θ K δ V →
      w228032 L w806956 d (w348806 Γ) (w478512 Γ) (w060384 Γ) (w403576 Γ) θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

theorem w537413 {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → w196953 L J₀ → ℂ} {M : ℕ} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ} :
    w399838.v475981 L J₀ θ M ζ C κ ↔ w473997 L (v202846 L J₀) (w293545 L J₀) (w399838.w499190 L J₀) (v556251 L J₀) (w061664 L J₀)
      (w399838.v005280 L J₀) (w733592 L J₀) (w399838.w571007 L J₀) θ M ζ C κ := Iff.rfl

theorem w204127 {w806956 w004680 : Set (Fin n → ℝ)} {d d' : ℕ} {lv w517423 : ℕ → Subgroup (GL (Fin n) ℤ)}
    {w056596 w389703 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop}
    {w348806 w029439 w478512 w042817 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop}
    {w060384 w203621 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop}
    {w403576 w709181 : Subgroup (GL (Fin n) ℤ) → ℝ → Set (Fin n → ℝ) → Prop}
    (e1 : w004680 = w806956) (e2 : d' = d) (w694113 : w517423 = lv) (w033666 : w389703 = w056596) (w574061 : w029439 = w348806) (w727708 : w042817 = w478512)
    (w586233 : w203621 = w060384) (w734877 : w709181 = w403576) {r M R : ℕ} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ}
    (θ' : Fin r → (Fin n → Fin d' → ℂ) → ℂ) (hm : w333690 L w004680 d' w517423 θ' M R ζ)
    (hb : w473997 L w004680 d' w517423 w389703 w029439 w042817 w203621 w709181 θ' M ζ C κ) :
    ∃ θ : Fin r → (Fin n → Fin d → ℂ) → ℂ, w333690 L w806956 d lv θ M R ζ ∧ w473997 L w806956 d lv w056596 w348806 w478512 w060384 w403576 θ M ζ C κ := by
  subst e1 e2 w694113 w033666 w574061 w727708 w586233 w734877
  exact ⟨θ', hm, hb⟩

def w147616 (w806956 : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set ((Fin n → Fin d → ℂ) → ℂ), (∀ f ∈ T, ∃ k ≤ δ, w421224 L w806956 d Γ k f) ∧
    V = {J ∈ w806956 | ∀ f ∈ T, ∀ B, w979483 L w806956 d J B → f B = 0}

theorem w610411 {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {δ : ℕ} {V : Set (Fin n → ℝ)} :
    w399838.v468098 L J₀ Γ δ V ↔ w147616 L (v202846 L J₀) (w293545 L J₀) Γ δ V :=
  ⟨fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk, hk'⟩ := hT f hf; ⟨k, hk, (w727371 L).1 hk'⟩, e⟩,
   fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk, hk'⟩ := hT f hf; ⟨k, hk, (w727371 L).2 hk'⟩, e⟩⟩

variable {L} {J J' : Fin n → ℝ} (h1 : v202846 L J' = v202846 L J) (h2 : w293545 L J' = w293545 L J)
include h1 h2

theorem w892913 : w399838.v468098 L J' = w399838.v468098 L J := by
  funext Γ δ V
  apply propext
  rw [w610411, w610411, h1, h2]

theorem w475269 : w399838.v005280 L J' = w399838.v005280 L J := by
  funext Γ W Z
  unfold w399838.v005280
  rw [w690588 h1 h2]

omit h2 in
theorem w869173 : w399838.w571007 L J' = w399838.w571007 L J := by
  funext Γ ω S
  unfold w399838.w571007
  rw [w844385 h1]

omit h2 in
theorem w085445 : w399838.w499190 L J' = w399838.w499190 L J := by
  funext M
  unfold w399838.w499190
  rw [w975816 h1]

end

theorem w665656 : w397094 := by
  intro n L J w513829 J' hJ'
  have h1 := w126603 L hJ'
  have h2 := w082110 L hJ'
  refine ⟨fun Γ s c => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · unfold w399838.v185394 at h ⊢
    rw [w975816 h1]
    exact h
  · unfold w399838.w931419 at h ⊢
    rw [w773417 h1 h2, w892913 h1 h2, w450013 h1 h2, w475269 h1 h2] at h
    exact h
  · intro M R r θ' ζ c k hm hb
    obtain ⟨θ, a, b⟩ := w204127 L h1 h2 (w085445 h1) (w773417 h1 h2) (w450013 h1 h2)
      (w475269 h1 h2) (w676123 h1) (w869173 h1) θ' ((w482485 L).1 hm) hb
    exact ⟨θ, (w482485 L).2 a, b⟩

end w399838.U.v129527
