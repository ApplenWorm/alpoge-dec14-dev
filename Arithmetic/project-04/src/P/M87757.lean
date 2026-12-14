module

public import P.M33991
import P.M88801

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
open Flat (w844658)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section w598649
variable {A : Type} [Fintype A]

open Classical in
private theorem w001698 (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    w598649 T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [w598649, sum_eq_single fun v => z (v, a₀)]
  · exact v921000.w229764 Prod.forall
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

private theorem w182754 [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : w598649 T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [w001698 T (Classical.arbitrary A)] using hx

private theorem w443522 [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    w598649 (w595371 S T) A = w595371 (w598649 S A) (w598649 T A) := by
  funext z
  simp only [w595371, w001698 _ (Classical.arbitrary A), ite_zero_mul_ite_zero]
  exact v921000.w229764 ⟨fun h => ⟨fun v a => congrArg Prod.fst (h v a), fun v a => congrArg Prod.snd (h v a)⟩,
    fun h v a => Prod.ext (h.1 v a) (h.2 v a)⟩

private theorem w601844 [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) : w598649 (w857491 n T) A = w857491 n (w598649 T A) := by
  funext z
  simp only [w857491, w001698 _ (Classical.arbitrary A), prod_ite_zero]
  exact v921000.w229764 ⟨fun h i _ v a => congrFun (h v a) i, fun h v a => funext fun i => h i (mem_univ i) v a⟩

end w598649

private theorem w028599 {ι : Type} [Fintype ι] {p : ι → Prop} {_ : DecidablePred p} {q : Prop}
    {_ : Decidable q} (h : (∀ i, p i) ↔ q) : (∏ i, if p i then (1 : ℚ) else 0) = if q then 1 else 0 :=
  Fintype.prod_boole.trans (v921000.w229764 h)

theorem w449557.w595371 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → v297605} {c c' : ℝ} (hS : S ≠ 0)
    (hT : T ≠ 0) (h : w449557 G S y c) (h' : w449557 G T y c') : w449557 G (w595371 S T) y (c + c') := by
  intro A _ _ _ k
  rw [w443522, G.mul _ _ _ hS hT, G.mul _ _ _ (w182754 hS) (w182754 hT)]
  linarith [h A k, h' A k]

theorem w449557.w857491 {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → v297605} {c : ℝ} (hT : T ≠ 0) (h : w449557 G T y c)
    (n : ℕ) : w449557 G (w857491 n T) y (n * c) := by
  have _ := hT
  intro A _ _ _ k
  rw [w601844, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) n.cast_nonneg]

theorem w261772 (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {S : Finset V}
    (hS : S.Nonempty) (y : V → v297605) :
    w449557 G (w472680 (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  let D : Option ↥Sᶜ → Finset V := fun i => i.elim S fun v => {v.1}
  have hD : ∀ i, (D i).Nonempty := by rintro (_ | v); exacts [hS, singleton_nonempty _]
  let idx : V → Option ↥Sᶜ := fun v => if w573381 : v ∈ S then none else some ⟨v, mem_compl.2 w573381⟩
  have hidx : ∀ i v, v ∈ D i ↔ idx v = i := by
    rintro (_ | u) v <;> by_cases w573381 : v ∈ S <;> simp [D, idx, w573381, Subtype.ext_iff]
    exact fun h => mem_compl.1 u.2 (h ▸ w573381)
  have block : ∀ i, G.val (w156992 (w472680 (A := M) (D i ×ˢ univ)) fun p : V × A => y p.1 + k p.2) =
      (v921000.w907786 y (D i) + w844658 k) * Real.log (Fintype.card M) := fun i => by
    rw [G.w463904, v921000.w101017 G (fun p : V × A => y p.1 + k p.2) ((hD i).product univ_nonempty),
      v921000.w514412 y k (hD i) univ_nonempty, w661398, ← Set.image_univ, ← coe_univ]
    rfl
  have res : v949032 (w127807 (X := fun _ _ => M) fun i => w472680 (A := M) (D i ×ˢ (univ : Finset A)))
      (w598649 (w472680 (A := M) S) A) := v949032.sub' (fun p z => z (idx p.1)) fun z => by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    simp only [w127807, w001698 _ a₀, w472680, ← ite_and]
    refine w028599 ⟨fun h => ⟨fun v a => ?_, fun u hu v w573381 => ?_⟩, fun h i p hp p' hp' => ?_⟩
    · exact h (idx v) _ (by simp [hidx]) _ (by simp [hidx])
    · rw [(hidx none u).1 hu, (hidx none v).1 w573381]
      exact h none _ (by simpa) _ (by simpa)
    · have hi := (hidx i _).1 (mem_product.1 hp).1
      have hi' := (hidx i _).1 (mem_product.1 hp').1
      have h1 := h.1 p.1 p.2
      have h2 := h.1 p'.1 p'.2
      rw [hi] at h1
      rw [hi'] at h2
      rw [h1, h2]
      rcases i with _ | u
      · simpa only [hi, hi'] using h.2 _ (mem_product.1 hp).1 _ (mem_product.1 hp').1
      · rw [mem_singleton.1 (mem_product.1 hp).1, mem_singleton.1 (mem_product.1 hp').1]
  refine le_trans (le_of_eq ?_) (G.v163401 res _)
  have w290885 : ∀ v, v921000.w907786 y {v} = 0 := fun v => by rw [v921000.w907786, coe_singleton, Set.image_singleton, w809100]
  rw [G.w127807 _ fun i => w842208 _, G.w463904, v921000.w101017 G y hS, sum_congr rfl fun i _ => block i]
  simp only [Fintype.sum_option, D, Option.elim, w290885, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

theorem w449557.v973109 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → v297605} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v)) (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : w449557 G S y c ↔ w449557 G T y c := by
  classical
  have base := G.congr ⟨w356815.v973109 e he h h0, w356815.sub' e fun z => (h z).symm⟩ y
  refine forall₄_congr fun A _ _ _ => forall_congr' fun k => ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h' : ∀ z : ∀ p : V × A, Y p.1, w598649 S A (fun p => e p.1 (z p)) = w598649 T A z := fun z => by
    simp only [w001698 _ a₀, h]
    exact v921000.w229764 (forall₂_congr fun v _ => (he v).eq_iff)
  have w918091 : ∀ z, w598649 S A z ≠ 0 → ∀ p, z p ∈ Set.range (e p.1) := fun z hz p => by
    rw [w001698 _ a₀, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    exact (hz.1 p.1 p.2).symm ▸ h0 _ hz.2 p.1
  have w717044 : w280625 (w598649 S A) (w598649 T A) := ⟨w356815.v973109 (fun p : V × A => e p.1) (fun p => he p.1) h' w918091,
    w356815.sub' (fun p : V × A => e p.1) fun z => (h' z).symm⟩
  rw [base, G.congr w717044]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem w462933.w645339 (h : w462933 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (w156992 T (w892039 ξ L)) ≤ (L - 1) * w539481 T (.inl true) + w539481 T (.inl false) + w740093 T ξ +
      w539481 T (.inl false) * Y ^ 2 / 4 := v921000.w409918 h G hL

theorem w462933.w717044 (h : w462933 T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (w152338 : w539481 T (.inl false) ≤ w539481 T (.inl true) + δ) (hQ : ∀ s, w539481 T (.inl s) * Y ^ 2 ≤ Q) :
    w739545 T (w892039 ξ L) (L * w539481 T (.inl true) + w740093 T ξ - D)
      (w539481 T (.inl true) - 4 * (D + δ + Q) / L) := fun G hf => v921000.w675571 h G hL w152338 hQ hf hD hδ
end chain

end w357961.v174784
