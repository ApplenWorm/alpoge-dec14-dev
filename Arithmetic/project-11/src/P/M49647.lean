import P.M52375
import P.M16453

section

noncomputable section
namespace w403962.w820376.v477383
open w439130 MvPolynomial w439130.V w439130.V.w618655 w820376.w552837
open Fintype (card)

namespace w025383

private theorem w586498 (hB : w450958) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ}
    (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem w721313 (hB : w450958) {τ : Type} (i : τ) :
    v992012 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem w002415 (hB : w450958) {τ : Type} (g : ℕ) :
    v992012 g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem w231464 (hB : w450958) {τ : Type} (g : ℕ) :
    v992012 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem w237559 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : w636955 ι s s' r' S)
    (k : v115311 ι s s' r') : w238639 (z.map f) k = f (w238639 z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem w729905 {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : w636955 ι s s' r' S) :
    (w107888 ι s s' r').map (aeval (R := ℤ) (w238639 z)).toRingHom = z := by
  cases z
  simp [w636955.map, w107888, w238639]

private theorem w743163 (hN : w613565) {σ : Type} [Fintype σ] [DecidableEq σ]
    {s s' r r' : ℕ}
    (κ : w289150 σ s s' r) {R : Type} [CommRing R] (z : w636955 (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.v408170 z i = aeval (w238639 z) (κ.v408170 (w107888 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.v929462 z = aeval (w238639 z) (κ.v929462 (w107888 (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.v493246 z i = Prod.map (aeval (w238639 z)) (Prod.map (aeval (w238639 z)) id)
        (κ.v493246 (w107888 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.w464261 z D W l' = Prod.map (aeval (w238639 z)) (Prod.map (aeval (w238639 z)) id)
        (κ.w464261 (w107888 (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (w238639 z)).toRingHom
      (w107888 (σ ⊕ Fin r) s s' r')
  rw [w729905] at h
  exact h

open scoped Classical in
def w544781 {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : w636955 ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : v115311 ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, w238639 name k = some (nm p) then X (.inr h.choose) else 0

private theorem w711138 (hB : w450958) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : w636955 ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : v115311 ι s s' r') :
    v992012 1 (w544781 (γ := γ) name nm k) := by
  unfold w544781
  split_ifs
  exacts [w721313 hB _, w231464 hB 1]

private theorem w141848 {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ}
    (name : w636955 ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (w779131 : ∀ k φ, w238639 name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : v115311 ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (w544781 name nm k) = w238639 (name.map fun o => o.elim 0 u) k := by
  rw [w237559]
  unfold w544781
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : w238639 name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := w779131 k φ hk
      exact absurd ⟨p, hk⟩ h

variable {w812906 γ Ξ S : Type} [CommRing S]

private theorem w164211 {R : Type} [CommRing R] (θ : w812906 → MvPolynomial (γ ⊕ Ξ) ℤ)
    (y : γ ⊕ Ξ → R)
    (e : w812906 → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial w812906 ℤ) : aeval y (aeval θ P) =
        aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : w450958) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : w812906 → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, v992012 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S} (w596255 : w482214 G y w)
    {w445233 : w812906 → ℚ}
    {w784294 : w812906 → S} (hy : ∀ k, aeval y (θ k) = w445233 k) (hw : ∀ k, aeval w (θ k) = w784294 k)
    {P Q : MvPolynomial w812906 ℤ}
    (hP : v992012 b P) (hQ : v992012 b Q) (o : Option Ξ)
    (h : aeval w445233 Q * o.elim 1 (y ∘ .inr) = aeval w445233 P) :
    aeval w784294 Q * o.elim 1 (w ∘ .inr) = aeval w784294 P := by
  have hP' := (hB w812906 (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB w812906 (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : v992012 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [w002415 hB 1, w721313 hB _]
  have hE : v992012 G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q)
        (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (w586498 hB (Nat.le_succ _) hn)
    exact w586498 hB (by omega) hs
  have w000881 : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : w812906 → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) =
          aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, w164211 θ u e he, w164211 θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := w596255 _ hE (by rw [w000881 y w445233 hy, h, sub_self])
  rwa [w000881 w w784294 hw, sub_eq_zero] at h0

private theorem w133960 (hB : w450958) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : w812906 → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, v992012 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S}
    (w596255 : w482214 G y w) {w445233 : w812906 → ℚ} {w784294 : w812906 → S} (hy : ∀ k, aeval y (θ k) = w445233 k)
    (hw : ∀ k, aeval w (θ k) = w784294 k) {Φ : Type} {q : Φ → ℚ} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (w573381 : ∀ p, w (.inr p) = v (nm p)) (w517334 : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial w812906 ℤ × MvPolynomial w812906 ℤ × ℤ × ℤ) (h₁ : v992012 b Y.1) (h₂ : v992012 b Y.2.1)
    (h : v760179 q w517334 μ (Prod.map (aeval w445233) (Prod.map (aeval w445233) id) Y)) :
    v760179 v w517334 μ (Prod.map (aeval w784294) (Prod.map (aeval w784294) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval w445233 Y.1 = 0 := h
    have := transfer hB hG hθ w596255 hy hw h₁ (w231464 hB b) none
        (by rw [map_zero, zero_mul, h'])
    show aeval w784294 Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ w596255 hy hw h₁ h₂ (some p)
      (by show aeval w445233 Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval w784294 Y.2.1 * w (.inr p) = aeval w784294 Y.1 at this
    rwa [w573381, hp] at this

end w025383

open w025383 in
theorem w346697 : w025383 := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v w604799 w596255 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := w604799.w839306 f
  obtain ⟨w755944, hbase, w023342, w169087⟩ := w922357 hB σ s 𝓛.s r r' D W l' (𝒩.w667821 f) hs hl
  have hG : 2 * w988167 (card σ + r) W D l' + 2 ≤ w326601 (card σ + r) g W D l' := by
    unfold w326601
    omega
  have hθ := w711138 (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := w141848 𝒩.name nm w604799.named 𝓛.c q
  rw [w604799.names] at hy
  have hw := w141848 𝒩.name nm w604799.named c v
  obtain ⟨w632616, w969394, w958852, w560531⟩ := w743163 hN (𝒩.w667821 f) (w426520 𝒩.ε x V A ν) D W l'
  obtain ⟨w051522, w921553, w617286, w341334⟩ := w743163 hN (𝒩.w667821 f) z D W l'
  have unit : ∀ P, v992012 (w988167 (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (w238639 (w426520 𝒩.ε x V A ν)) P → IsUnit (aeval (w238639 z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ w596255 hy hw hP (w002415 hB _) (some p)
        (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (w604799.w368697 f).1
    rw [w921553]
    exact unit _ hbase p (hp.trans w969394)
  · obtain ⟨p, hp⟩ := (w604799.w368697 f).2 i
    rw [w051522]
    exact unit _ (w755944 i) p (hp.trans (w632616 i))
  · have h := (w604799.w799957 f).1
    rw [w560531] at h
    rw [w341334]
    exact w133960 hB hG hθ w596255 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (w604799.classes f).1) _ w169087.1 w169087.2 h
  · have h := (w604799.w799957 f).2 i
    rw [w958852] at h
    rw [w617286]
    exact w133960 hB hG hθ w596255 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      ((w604799.classes f).2 i) _ (w023342 i).1 (w023342 i).2 h

end w403962.w820376.v477383
