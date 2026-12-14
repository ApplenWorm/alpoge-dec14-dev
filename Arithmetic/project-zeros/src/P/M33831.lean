module

public import P.M22201

@[expose] public section

open Finset

namespace w357961.v294081

variable {V V' : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def v122109 (V : Type) : (V → Unit) → ℚ := fun _ => 1

omit [Fintype V] [DecidableEq V] in
theorem one_ne_zero' : v122109 V ≠ 0 :=
  fun h => by simpa [v122109] using congrFun h fun _ => ()

theorem w980073 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    {S : (∀ v, X v) → ℚ}
    (α : A → ∀ v, X v → ℚ) (h : ∀ z, S z = ∑ a, ∏ v, α a v (z v)) :
    v949032 S (w472680 (A := A) (univ : Finset V)) := by
  rw [show S = ∑ a, fun x => ∏ v, α a v (x v) from
    funext fun z => by simp [h, Finset.sum_apply]]
  exact (v949032.v078602 (T := v122109 V) fun a => v949032.v376523 (α a) one_ne_zero').trans
    (v949032.sub' (fun _ x => x.1) fun z => by simp [w595371, v122109])

theorem w151218 [Nonempty V] [Fintype V'] [DecidableEq V'] (h : V → V') :
    v949032 (push h (w472680 (A := Bool) (univ : Finset V)))
      (w472680 (A := Bool) (univ : Finset V')) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  haveI : Nonempty V' := ⟨h v₀⟩
  refine w980073 (fun b v' x => if ∀ v, h v = v' → x v = b then 1 else 0) fun z => ?_
  have key : ∀ b, (∀ v' v, h v = v' → z v' v = b) ↔ ∀ v, z (h v) v = b :=
    fun b => ⟨fun H v => H _ v rfl, fun H v' v w573381 => w573381 ▸ H v⟩
  simp only [push, w472680, Fintype.prod_boole, key, mem_univ, true_implies]
  rw [sum_eq_single (z (h v₀) v₀) (fun b _ hb => if_neg fun H => hb (H v₀).symm) (by simp)]
  exact if_congr ⟨fun H v => H v v₀, fun H u v => (H u).trans (H v).symm⟩ rfl rfl

theorem w142318 (S T : (∀ v, X v) → ℚ) {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    v949032 (fun z : ∀ v, Fin n → X v =>
            (∏ i ∈ s, S fun v => z v i) * ∏ i ∈ sᶜ, T fun v => z v i)
      (w595371 (w857491 k S) (w857491 (n - k) T)) := by
  let w410163 := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  let w382967 := (Fintype.equivFinOfCardEq ((Fintype.card_coe sᶜ).trans
    (by rw [card_compl, Fintype.card_fin, hs]))).symm
  refine v949032.sub' (fun v x => (fun j => x (w410163 j), fun j => x (w382967 j))) fun z => ?_
  simp only [w595371, w857491]
  rw [← prod_coe_sort s, ← prod_coe_sort sᶜ]
  congr 1 <;> exact (Equiv.prod_comp _ _).symm

theorem w799316 [Nonempty V] (S T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∃ W : ℕ → (∀ v, Fin n → X v) → ℚ, w857491 n (S + T) = ∑ k ∈ range (n + 1), W k ∧ ∀ k,
      v949032 (W k) (w595371 (w472680 (A := powersetCard k (univ : Finset (Fin n))) univ)
        (w595371 (w857491 k S) (w857491 (n - k) T))) := by
  refine ⟨fun k => ∑ t : powersetCard k (univ : Finset (Fin n)), fun z =>
    (∏ i ∈ t.1, S fun v => z v i) * ∏ i ∈ t.1ᶜ, T fun v => z v i, ?_, fun k =>
    v949032.v078602 fun t => w142318 S T t.1 (mem_powersetCard.1 t.2).2⟩
  funext z
  simp only [w857491, Pi.add_apply, Finset.sum_apply, prod_add, sum_powerset, card_univ,
    Fintype.card_fin, compl_eq_univ_sdiff]
  exact sum_congr rfl fun k _ => (sum_coe_sort _ _).symm

omit [Fintype V] in
theorem w470814 {A : Type} [DecidableEq A] (u v : V) (z : V → A) :
    w472680 {u, v} z = if z u = z v then 1 else 0 := by
  by_cases h : z u = z v
  · simp [w472680, h]
  · simp [w472680, h, Ne.symm h]

omit [Fintype V] in
theorem w433523 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] :
    w372561 en A =
      w127807 (X := fun e _ => A e) fun e => w472680 (A := A e) {en e false, en e true} := by
  funext z; simp only [w372561, w127807, w470814, Fintype.prod_boole]

theorem w900554 {a c : ℝ} (h : ∀ n : ℕ, n * a ≤ c) : a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_nat_gt (c / a)
  exact (h n).not_gt ((div_lt_iff₀ (not_le.1 ha)).1 hn)

end w357961.v294081
