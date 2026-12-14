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

def v758983 (e : J → J') (f : w730184 → Kv) (y : J × ((Bool ⊕ w613442) ⊕ Kv) → F)
    (p : J' × ((Bool ⊕ w613442) ⊕ w730184)) : F :=
  if o : ∃ j, e j = p.1 then y (o.choose, p.2.map id f) else 0

lemma w142561 {e : J → J'} (he : e.Injective) (f : w730184 → Kv) (y : J × ((Bool ⊕ w613442) ⊕ Kv) → F)
    (j k) :
    v758983 e f y (e j, k) = y (j, k.map id f) := by
  have o : ∃ j', e j' = e j := ⟨j, rfl⟩
  simp only [v758983, o, dite_true, he o.choose_spec]

lemma w236995 {e : J → J'} (he : e.Injective) {f : w730184 → Kv} (hf : f.Surjective)
    (y : J × ((Bool ⊕ w613442) ⊕ Kv) → F) :
    w682678 y = w682678 (v758983 e f y) := by
  rw [w652516 (K := Unit) (fun _ p => y (p.1, p.2.map id f)) (v758983 e f y) (fun _ => e) ?_ ?_,
    Fintype.prod_unique]
  · simp only [w682678, Sum.map_inl, Sum.map_inr, id_eq, hf.forall]
  · intro j h
    by_cases o : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := o
      exact ⟨(), i, by simpa [w142561 he] using h, rfl⟩
    · simp [v758983, o] at h
  · intro _ i _
    refine ⟨fun b => w142561 he f y i _, fun k => w142561 he f y i _, fun _ _ _ => rfl,
      fun j _ => ⟨fun h => he h, by simp only [w142561 he, Sum.map_inl, id_eq]⟩⟩

variable [Fintype I] [LinearOrder I] [Fintype Kv] {h n N τ v : ℕ}

lemma w026701 [Nonempty Kv] (w983981 : Fin h → Kv) (hn : n + 1 ≤ N) (hN : N ≤ 2 ^ τ)
    (w573381 : card Kv ≤ v) :
    w333211 (N * (5 * (h + τ) + 3)) (N * τ) (w105355 (n := n + 1) w983981)
      (w682678 (J := Fin (2 * N)) (w613442 := Fin τ) (Kv := Fin v)) := by
  obtain ⟨L, r, hr, hL, sg, e⟩ := w365734 (τ := τ) w983981 (hn.trans hN)
  obtain ⟨e1⟩ :=
    Function.Embedding.nonempty_of_card_le (α := Bool × Fin (n + 1)) (β := Fin (2 * N))
      (by simp; omega)
  obtain ⟨e2⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin v) (by simpa using w573381)
  refine w333211.target (w333211.mono ⟨_, inferInstance, L, r, by simp, hL, sg, hr, e⟩
    (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ hn)) (v758983 e1 (Function.invFun e2))
    (fun _ => w843220.v740925 (fun _ => .v910903 _) fun _ => .const 0)
    (w236995 e1.injective (Function.invFun_surjective e2.injective))

lemma w342600 [Nonempty I] [Nonempty Kv] (w983981 : Fin h → Kv) (hI : card I ≤ N) (hN : N ≤ 2 ^ τ)
    (w573381 : card Kv ≤ v) :
    ∃ σ : (I × Kv → F) → Equiv.Perm I, (∀ x, v568754 (fun p => w733006 fun b => x (p, w983981 b)) (σ x)) ∧
      w841702 (N * (5 * (h + τ) + 3)) (N * τ) (v639631 σ)
        (w682678 (J := Fin (2 * N)) (w613442 := Fin τ) (Kv := Fin v)) := by
  obtain ⟨n, hn⟩ : ∃ n, card I = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let o := monoEquivOfFin I hn
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort fun q => w733006 fun b => x (o q, w983981 b)),
    fun x p q hpq => ?_, ?_⟩
  · obtain ⟨m, st⟩ :=
      Tuple.eq_sort_iff.mp (rfl : Tuple.sort (fun q => w733006 fun b => x (o q, w983981 b)) = _)
    have hab : o.symm p < o.symm q := o.symm.lt_iff_lt.mpr hpq
    simp only [Equiv.permCongr_apply]
    rcases (m hab.le).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h, o.lt_iff_lt.mpr (st _ _ hab h)⟩
  · unfold w841702
    refine ((w026701 (n := n) w983981 (by omega) hN w573381).comp
      (fun x (z : Bool × Fin (n + 1) × Kv) =>
        x (cond z.1 (.inr (o z.2.1, z.2.2)) (.inl (o z.2.1, z.2.2))))
      fun _ => .v910903 _).congr fun x => w279204 ?_
    simp [funext_iff, v639631, o.surjective.forall]

end
end w357961.v810778.w421218
