module

public import P.M88266
public import P.M77173
public import Mathlib.Data.Fintype.Sort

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

variable {I J J' w613442 Kv w730184 : Type}

def v568754 [LinearOrder I] (f : I → ℕ) (σ : I → I) : Prop :=
  ∀ p q, p < q → f (σ p) < f (σ q) ∨ f (σ p) = f (σ q) ∧ σ p < σ q

def v639631 (σ : (I × Kv → F) → Equiv.Perm I) (x : I × Kv → F) (p : I × Kv) : F := x (σ x p.1, p.2)

def v758983 (e : J → J') (f : w730184 → Kv) (y : J × ((Bool ⊕ w613442) ⊕ Kv) → F) (p : J' × ((Bool ⊕ w613442) ⊕ w730184)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma w861169 [Nonempty J] (e : J → J') (f : w730184 → Kv) (p : J' × ((Bool ⊕ w613442) ⊕ w730184)) : w843220 (v758983 e f · p) :=
  w843220.v740925 (fun _ => .v910903 _) fun _ => .const _

lemma w142561 {e : J → J'} (he : e.Injective) (f : w730184 → Kv) (y : J × ((Bool ⊕ w613442) ⊕ Kv) → F) (j k) :
    v758983 e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ i, e i = e j := ⟨j, rfl⟩
  rw [v758983, dite_eq_left o, he o.choose_spec]

lemma w236995 {e : J → J'} (he : e.Injective) {f : w730184 → Kv} (hf : f.Surjective) (y : J × ((Bool ⊕ w613442) ⊕ Kv) → F) :
    w682678 y = w682678 (v758983 e f y) := by
  have h1 : w682678 y = w682678 fun p : J × ((Bool ⊕ w613442) ⊕ w730184) => y (p.1, p.2.map id f) := by
    simp only [w682678, hf.forall, Sum.map_inl, Sum.map_inr, id]
  rw [h1, w652516 (K := Unit) (fun _ (p : J × ((Bool ⊕ w613442) ⊕ w730184)) => y (p.1, p.2.map id f)) (v758983 e f y) fun _ => e]
  · simp
  · intro j hj
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, (w142561 he ..).symm.trans hj, rfl⟩
    · simp [v758983, o] at hj
  · intro _ i _
    simp only [w142561 he]
    exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun j _ => ⟨fun o => he o, trivial⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma w026701 [Nonempty Kv] (w983981 : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ) (w573381 : card Kv ≤ v) :
    w333211 (N * (5 * (h + τ) + 3)) (N * τ) (w105355 (n := n + 1) w983981) (w682678 (J := Fin (2 * N)) (w613442 := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, h1, h2, h3, h4⟩ := w365734 w983981 (hn.trans hN)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
    (by simp; omega)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using w573381)
  refine w333211.target ⟨_, inferInstance, L, r, ?_, w550935 h2 ?_, h3, h1, h4⟩ _ (w861169 e _)
    (w236995 e.injective (Function.invFun_surjective e'.injective))
  · simpa using Nat.mul_le_mul_right τ hn
  · exact Nat.mul_le_mul_right _ (by omega)

lemma w342600 [Nonempty I] [Nonempty Kv] (w983981 : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ) (w573381 : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, v568754 (fun p => w733006 fun b => x (p, w983981 b)) (σ x)) ∧
      w841702 (N * (5 * (h + τ) + 3)) (N * τ) (v639631 σ) (w682678 (J := Fin (2 * N)) (w613442 := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => w733006 fun b => x (o q, w983981 b)), fun x p q l => ?_, ?_⟩
  · obtain ⟨a, b⟩ := Tuple.eq_sort_iff.1 (rfl : Tuple.sort (fun q => w733006 fun b => x (o q, w983981 b)) = _)
    have l := o.symm.strictMono l
    exact (a l.le).lt_or_eq.imp id fun c => ⟨c, o.strictMono (b _ _ l c)⟩
  · refine ((w026701 w983981 (e.symm.trans_le hI) hN w573381).comp (fun (x : I × Kv ⊕ I × Kv → F) y =>
      x (cond y.1 Sum.inr Sum.inl (o y.2.1, y.2.2))) fun _ => .v910903 _).congr fun x => w279204 ?_
    rw [funext_iff, Prod.forall, o.surjective.forall]
    simp [v639631]

end
end w357961.v810778.w421218
