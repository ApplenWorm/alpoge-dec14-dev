module

public import P.M33991
import P.M88801
import P.M99043

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
open Flat (w844658)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section w598649
variable {A : Type} [Fintype A]

private theorem w182754 [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    w598649 T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [w127556.w001698 T (Classical.arbitrary A)] using hx

private theorem w443522 [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    w598649 (w595371 S T) A = w595371 (w598649 S A) (w598649 T A) := by
  funext z
  obtain ⟨a₀⟩ := ‹Nonempty A›
  simp only [w595371, w127556.w001698 _ a₀]
  split_ifs <;> first | rfl | (simp only [Prod.ext_iff, forall_and] at *; tauto) | simp

private theorem w601844 [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) :
    w598649 (w857491 n T) A = w857491 n (w598649 T A) := by
  funext z
  obtain ⟨a₀⟩ := ‹Nonempty A›
  simp only [w857491, w127556.w001698 _ a₀]
  split_ifs with h
  · exact prod_congr rfl fun i _ => (if_pos fun v a => congrFun (h v a) i).symm
  · push_neg at h
    obtain ⟨v, a, hva⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hva
    exact (prod_eq_zero (mem_univ i) (if_neg fun h' => hi (h' v a))).symm

end w598649

theorem w449557.w595371 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → v297605} {c c' : ℝ}
    (hS : S ≠ 0) (hT : T ≠ 0) (h : w449557 G S y c) (h' : w449557 G T y c') :
    w449557 G (w595371 S T) y (c + c') := by
  intro A _ _ _ k
  rw [w443522, G.mul _ _ _ hS hT, G.mul _ _ _ (w182754 hS) (w182754 hT)]
  linarith [h A k, h' A k]

theorem w449557.w857491 {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → v297605} {c : ℝ} (hT : T ≠ 0)
    (h : w449557 G T y c) (n : ℕ) : w449557 G (w857491 n T) y (n * c) := by
  intro A _ _ _ k
  rw [w601844, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) (Nat.cast_nonneg (α := ℝ) n)]

theorem w261772 (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    {S : Finset V} (hS : S.Nonempty) (y : V → v297605) :
    w449557 G (w472680 (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let D : Option (Sᶜ : Finset V) → Finset V := fun i => i.elim S fun v => {v.1}
  let idx : V → Option (Sᶜ : Finset V) := fun v =>
    if w573381 : v ∈ S then none else some ⟨v, mem_compl.2 w573381⟩
  have w660186 : ∀ v ∈ S, idx v = none := fun v w573381 => dif_pos w573381
  have hout : ∀ v (w573381 : v ∉ S), idx v = some ⟨v, mem_compl.2 w573381⟩ := fun v w573381 => dif_neg w573381
  have hm : ∀ v (a : A), (v, a) ∈ D (idx v) ×ˢ univ := fun v a => mem_product.2 ⟨by
    by_cases w573381 : v ∈ S
    · rwa [w660186 v w573381]
    · rw [hout v w573381]; exact mem_singleton_self _, mem_univ _⟩
  have hD : ∀ i, (D i).Nonempty := fun i => i.rec hS fun _ => singleton_nonempty _
  have hres : v949032 (w127807 fun i => w472680 (A := M) (D i ×ˢ (univ : Finset A)))
      (w598649 (w472680 (A := M) S) A) := by
    refine v949032.sub' (fun p w => w (idx p.1)) fun x => ?_
    rw [w127807, w127556.w001698 _ a₀]
    simp only [w472680]
    split_ifs with hP hQ
    · refine prod_eq_one fun i _ => if_pos ?_
      rcases i with _ | v
      · rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
        have hu' : u ∈ S := (mem_product.1 hu).1
        have hw' : w ∈ S := (mem_product.1 hw).1
        have e := (hP u a).trans ((hQ u hu' w hw').trans (hP w b).symm)
        rwa [w660186 u hu', w660186 w hw'] at e
      · rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
        obtain rfl : u = v.1 := mem_singleton.1 (mem_product.1 hu).1
        obtain rfl : w = v.1 := mem_singleton.1 (mem_product.1 hw).1
        have e := (hP v.1 a).trans (hP v.1 b).symm
        rwa [hout v.1 (mem_compl.1 v.2)] at e
    · refine prod_eq_zero (mem_univ none) (if_neg fun h => hQ fun u hu w hw => ?_)
      rw [w660186 u hu, w660186 w hw]
      exact h (u, a₀) (mem_product.2 ⟨hu, mem_univ _⟩) (w, a₀) (mem_product.2 ⟨hw, mem_univ _⟩)
    · push_neg at hP
      obtain ⟨v, a, hva⟩ := hP
      exact prod_eq_zero (mem_univ (idx v)) (if_neg fun h => hva (h _ (hm v a) _ (hm v a₀)))
  have hk : v921000.w907786 k (univ : Finset A) = w844658 k := by simp [v921000.w907786, w661398]
  have w150941 : ∀ i, G.val (w156992 (w472680 (A := M) (D i ×ˢ (univ : Finset A)))
      fun p : V × A => y p.1 + k p.2) =
        (v921000.w907786 y (D i) + w844658 k) * Real.log (Fintype.card M) :=
    fun i => by
      rw [G.w463904, v921000.w101017 G (fun p : V × A => y p.1 + k p.2)
        ((hD i).product univ_nonempty),
        v921000.w514412 y k (hD i) univ_nonempty, hk]
  have hle := G.v163401 hres fun p : V × A => y p.1 + k p.2
  rw [G.w127807 _ (fun i => w842208 _) _, Fintype.sum_option] at hle
  simp only [w150941] at hle
  simp only [D, Option.elim, v921000.w907786, coe_singleton, Set.image_singleton, w809100,
    zero_add, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hle
  rw [G.w463904, v921000.w101017 G y hS, v921000.w907786]
  linarith

theorem w449557.v973109 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → v297605} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v))
    (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : w449557 G S y c ↔ w449557 G T y c := by
  have hE : w280625 S T := ⟨w356815.v973109 e he h h0, w356815.sub' e fun z => (h z).symm⟩
  have hA : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
      w280625 (w598649 S A) (w598649 T A) := by
    intro A _ _ _
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have h' : ∀ z, w598649 S A (fun p => e p.1 (z p)) = w598649 T A z := fun z => by
      rw [w127556.w001698 _ a₀, w127556.w001698 _ a₀, h]
      exact v921000.w229764 (forall_congr' fun v => forall_congr' fun _ => (he v).eq_iff)
    have w918091 : ∀ x, w598649 S A x ≠ 0 → ∀ p, x p ∈ Set.range (e p.1) := by
      rintro x hx ⟨v, a⟩
      rw [w127556.w001698 _ a₀] at hx
      split_ifs at hx with hc
      · exact hc v a ▸ h0 _ hx v
      · exact (hx rfl).elim
    exact ⟨w356815.v973109 (fun p => e p.1) (fun p => he p.1) h' w918091,
      w356815.sub' (fun p => e p.1) fun z => (h' z).symm⟩
  exact forall_congr' fun A => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun k => by rw [G.congr hE, G.congr (hA A)]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem w462933.w645339 (h : w462933 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (w156992 T (w892039 ξ L)) ≤ (L - 1) * w539481 T (.inl true) + w539481 T (.inl false) +
      w740093 T ξ + w539481 T (.inl false) * Y ^ 2 / 4 :=
  v921000.w409918 h G hL

theorem w462933.w717044 (h : w462933 T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D)
    (hδ : 0 ≤ δ) (w152338 : w539481 T (.inl false) ≤ w539481 T (.inl true) + δ)
    (hQ : ∀ s, w539481 T (.inl s) * Y ^ 2 ≤ Q) :
    w739545 T (w892039 ξ L) (L * w539481 T (.inl true) + w740093 T ξ - D)
      (w539481 T (.inl true) - 4 * (D + δ + Q) / L) :=
  fun G hf => v921000.w675571 h G hL w152338 hQ hf hD hδ
end chain

end w357961.v174784
