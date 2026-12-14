import P.M53365

section

noncomputable section
namespace w439130.v262029.w988133.v477383
open MvPolynomial w439130.V.w618655 w439130.One

def w482214 (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, v992012 g h → aeval y h = 0 → aeval w h = 0

abbrev v115311 (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def w238639 {ι S : Type} {s s' r' : ℕ} (z : w636955 ι s s' r' S) : v115311 ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def w107888 (ι : Type) (s s' r' : ℕ) : w636955 ι s s' r' (MvPolynomial (v115311 ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def w410924 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def w988167 (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def w023100 (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def w326601 (N g W D l' : ℕ) : ℕ := 4 * (w988167 N W D l' + w023100 N g + N * N + 4)

end w439130.v262029.w988133.v477383

end

end

section

noncomputable section
namespace w439130.v262029.w988133.v477383
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.One
open w439130.V.w214750.v126221 (subst)
open Fintype (card)

def w344055 : Prop := w450958 →
    ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, w913216 e w (q f)) → v992012 g P →
      v992012 g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    w913216 (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def w805625 : Prop := w450958 →
    ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, v992012 e (num f) ∧ v992012 e (den f)) →
      (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  w482214 (2 * (g + 1) * (card Ψ * e + 1)) y w → w482214 g (Sum.elim y q) (Sum.elim w q')

def w199437 : Prop := w450958 → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K]
    (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K),
      (∀ i j, v992012 g (M i j)) →
  (∀ i, v992012 g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j,
      w913216 ((card ι + 1) * (g + card ι + 1)) w (y j)

def w613565 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
    (κ : w289150 σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : w636955 (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.v408170 (z.map f) i = f (κ.v408170 z i)) ∧ κ.v929462 (z.map f) = f (κ.v929462 z) ∧
    (∀ i, κ.v493246 (z.map f) i = Prod.map f (Prod.map f id) (κ.v493246 z i)) ∧
    κ.w464261 (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.w464261 z D W l')

def w555524 : Prop := w450958 → ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
    (s s' r r' D W l' : ℕ)
  (κ : w289150 σ s s' r), s' ≤ card σ → κ.w225876 W →
  let z := w107888 (σ ⊕ Fin r) s s' r'
  let b := w988167 (card σ + r) W D l'
  (∀ i, v992012 b (κ.v408170 z i)) ∧ v992012 b (κ.v929462 z) ∧
    (∀ i, v992012 b (κ.v493246 z i).1 ∧ v992012 b (κ.v493246 z i).2.1) ∧
    v992012 b (κ.w464261 z D W l').1 ∧ v992012 b (κ.w464261 z D W l').2.1

def w103119 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : w289150 σ s s' r | κ.w225876 W}.Finite ∧
    Set.ncard {κ : w289150 σ s s' r | κ.w225876 W} ≤ w410924 (card σ + r) s' W

end w439130.v262029.w988133.v477383

end

end

section

noncomputable section
namespace w439130.v262029.w988133.v477383
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.One w439130.V.v621234
open w439130.V.w214750.v126221 (subst)
open w439130.w966260.Core (v827334)
open Fintype (card)

def w888162 (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (w410924 N s' W + 1)

def w085921 (N g W D l' : ℕ) : ℕ :=
  100 * (w988167 N W D l' + w023100 N g + 3) * (N + 1) ^ 2 * (w023100 N g + g + 2)

def w605736 {σ : Type} {r : ℕ} (𝓛 : v963597 σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

end w439130.v262029.w988133.v477383

end

end

section

namespace w439130.v262029.w988133.v477383
open w439130.V.v817492 w439130.One

def w412083 (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def w964574 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + w888162 N s' W ≤ w412083 a g ∧ w085921 N g W D l' ≤ w412083 a g ∧
    2 * (w326601 N g W D l' + 1) * (w888162 N s' W * w085921 N g W D l' + 1) ≤ w412083 a g ∧
    w410924 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ w412083 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤
        w412083 a g ∧
    w412083 a g ≤ w522146 a g

end w439130.v262029.w988133.v477383

end

section

noncomputable section
namespace w439130.v262029.w988133.v477383
open MvPolynomial w439130.V.w618655 w439130.One
open Fintype (card)

namespace w555524

section Laws
variable {ι : Type} (hB : w450958)
include hB

theorem w586498 {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  (hB ι ι g g' P 0).1 hg h

theorem w231464 (g : ℕ) : v992012 g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1

theorem w721313 (i : ι) : v992012 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i

theorem w167743 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    v992012 g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm

theorem w002415 (g : ℕ) : v992012 g (1 : MvPolynomial ι ℤ) := by
  simpa using w167743 hB (g := g) 1 (by simpa using Nat.one_le_two_pow)

theorem w480969 {g : ℕ} {P : MvPolynomial ι ℤ} (h : v992012 g P) : v992012 g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h

theorem w996726 {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : v992012 g P) (hQ : v992012 g Q) :
    v992012 (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem w248387 {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem w266155 {g : ℕ} {P : MvPolynomial ι ℤ} (h : v992012 g P) (k : ℕ) :
    v992012 (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k

theorem w959303 {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ))
    (hM : ∀ l j, v992012 g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : v992012 (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact w586498 hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws

variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : w450958)
include hB

theorem w986408 (κ : w289150 σ s s' r) (hL : κ.w225876 W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    v992012 (W + 2) (κ.w382262 (w107888 (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, v992012 1 (Fin.append ((w107888 (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (v115311 (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact w721313 hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact w002415 hB 1
      · exact w231464 hB 1
  have he : ∀ l, v992012 W ((κ.e l : ℤ) : MvPolynomial (v115311 (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    w167743 hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [w289150.w382262]
  split_ifs
  · rw [sub_eq_add_neg]
    exact w996726 hB (w248387 hB (he _) (hcol _))
        (w480969 hB (w248387 hB (he _) (hcol _)))
  · exact w586498 hB (hcol l) (by omega)

theorem w227185 (κ : w289150 σ s s' r) (hL : κ.w225876 W) :
    (∀ i, v992012 ((s + r) * (W + 2 + (s + r))) (κ.v408170 (w107888 (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, v992012 ((s + r) * (W + 2 + (s + r)))
        (v015178 (κ.w382262 (w107888 (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => w959303 hB _ (w986408 hB κ hL) _ i,
    fun i _ => w959303 hB _ (w986408 hB κ hL) _ i.succ⟩

omit [DecidableEq σ] in
theorem w118627 (κ : w289150 σ s s' r) :
    v992012 (s' * (1 + s')) (κ.v929462 (w107888 (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (v115311 (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (w107888 (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ =>
        w721313 hB _
  rwa [Fintype.card_fin] at h

omit [DecidableEq σ] in
theorem w833840 (κ : w289150 σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    v992012 ((s' + 1) * (1 + (s' + 1))) (lead
        (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial
      (v115311 (σ ⊕ Fin r) s s' r') ℤ) ((w107888 (σ ⊕ Fin r) s s' r').A l')
        ((w107888 (σ ⊕ Fin r) s s' r').ν l' a)) (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l)
            (Fin.last _)) := by
  refine w959303 hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact w721313 hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact w721313 hB _

theorem v818318 [Fintype σ] (κ : w289150 σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r)
    (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.w225876 W) :
    let z := w107888 (σ ⊕ Fin r) s s' r'
    let b := w988167 (s + r) W D l'
    (∀ i, v992012 b (κ.v408170 z i)) ∧ v992012 b (κ.v929462 z) ∧
      (∀ i, v992012 b (κ.v493246 z i).1 ∧ v992012 b (κ.v493246 z i).2.1) ∧
      v992012 b (κ.w464261 z D W l').1 ∧ v992012 b (κ.w464261 z D W l').2.1 := by
  intro z b
  set N := s + r with w902749
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have w476445 : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have w688553 : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have w169087 : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) w169087
  obtain ⟨w755944, w159613⟩ := w227185 (r' := r') hB κ hL
  have w313712 : v992012 b (1 : MvPolynomial (v115311 (σ ⊕ Fin r) s s' r') ℤ) := w002415 hB b
  have hx : ∀ l, v992012 b (z.x l) := fun l => w586498 hB (w721313 hB _) h1
  refine ⟨fun i => w586498 hB (w755944 i) hP, w586498 hB (w118627 hB κ) hbase, fun i =>
      ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨w313712, w313712⟩
    · exact ⟨hx l, w313712⟩
    · exact ⟨w313712, hx l⟩
    · exact ⟨w231464 hB b, w313712⟩
    · refine ⟨?_, w586498 hB (w755944 _) hP⟩
      dsimp only [w289150.v493246]
      split_ifs
      · exact w586498 hB (w159613 _ _) hP
      · exact w231464 hB b
    · refine ⟨w586498 hB (w248387 hB (g := W) ?_ (w833840 hB κ a l)) w476445,
        w586498 hB (w118627 hB κ) hbase⟩
      split_ifs
      · exact w167743 hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact w002415 hB W
    · refine ⟨?_, w586498 hB (w755944 _) hP⟩
      dsimp only [w289150.v493246]
      split_ifs
      · exact w231464 hB b
      · exact w586498 hB (w159613 _ _) hP
    · exact ⟨w313712, w313712⟩
    · refine ⟨w586498 hB (w755944 _) hP,
          w586498 hB (w248387 hB (g := N) ?_ (w755944 _)) w688553⟩
      split_ifs
      · have h := w167743 hB (ι := v115311 (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact w002415 hB N
  · have w728137 := ((hB (v115311 (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => w721313 hB _).2
    rw [Finset.card_univ, hN] at w728137
    exact w586498 hB (w248387 hB (w266155 hB w728137 D)
        (w266155 hB (w755944 _) l')) w169087
  · exact w586498 hB (w266155 hB (w755944 _) l') hden

end w555524

theorem w922357 : w555524 := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact w555524.v818318 hB κ D l' (by omega) hN hL

end w439130.v262029.w988133.v477383

end

end

section

noncomputable section
namespace w439130.v262029.w988133.v477383
open MvPolynomial w439130.V.w618655 Matrix
open Fintype (card)

namespace w199437

variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem w760376 (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl

omit [Fintype ι] in
theorem w441202 {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, v992012 g (M i k)) (hb : ∀ i, v992012 g (b i)) (i k : ι) :
    v992012 g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k

theorem w975226 (hL : w450958) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (hM : ∀ i k, v992012 g (M i k)) :
    v992012 ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith

theorem v121621 (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, w573381, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact w573381 (hA v hAv)

theorem w985049 (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0)
    (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl

end w199437

open w199437 in
theorem v479796 : w199437 := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, w975226 hL _ (w441202 M b j hM hb),
      w975226 hL M hM, ?_, ?_⟩
  · rw [w760376]
    exact v121621 A hA
  · rw [w760376, w760376, Matrix.map_updateCol]
    exact w985049 A _ y hA (by rw [hmul]; ext i; exact hy i) j

end w439130.v262029.w988133.v477383

end

end
