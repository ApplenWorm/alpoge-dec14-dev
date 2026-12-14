module

public import P.M61141
public import P.M17604
public import P.M78957

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable {V K : Type} [CommRing K]

def w415405 (row : Bool) (a b : Bool → V) : Fin 4 → V := ![a true, cond row b a false, b true, cond row a b false]

lemma w635065 (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (w633581 row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, w633581] <;> ring

def w412903 (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma w425823 (row sd b c : Bool) (cut int : Bool → V) :
    w412903 row cut int (w055375 (w633581 row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma w936140 [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (w412903 row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun q : (Bool → V) × (Bool → V) => w412903 row q.1 q.2) ?_ _ _ fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2 ⟨fun u => (fun t => u (w055375 (w633581 row false !t) !row),
    fun sd => u (w055375 (w633581 row sd true) row)), fun q => ?_, fun u => ?_⟩
  · ext t <;> simp [w425823]
  · ext e; cases row <;> fin_cases e <;> rfl

lemma w090426 {A B : Type} [Fintype V] [Fintype A] [Fintype B] (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q o => o.elim q.1 fun p => q.2 p.1 p.2, fun z => (z none, fun a b => z (some (a, b))),
    fun _ => rfl, fun z => by ext (_ | _) <;> rfl⟩ _ _ fun _ => rfl

lemma w110371 {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (w661643 : O → Prop)
    (h : card {o // w661643 o} = card M) : ∃ w293067 : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ w661643 o → z o = 0) → ∑ z, f z = ∑ θ : M → V, f fun o => (w293067 o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  refine ⟨fun o => if c : w661643 o then some (e ⟨o, c⟩) else none, fun f hf => ?_⟩
  refine (Fintype.sum_of_injective (fun (θ : M → V) o => (if c : w661643 o then some (e ⟨o, c⟩) else none).elim 0 θ)
    (fun θ θ' k => funext fun m => ?_) _ _ (fun z hz => ?_) fun _ => rfl).symm
  · simpa [(e.symm m).2] using congrFun k (e.symm m).1
  · by_contra w713276
    refine hz ⟨fun m => z (e.symm m).1, funext fun o => ?_⟩
    by_cases c : w661643 o
    · simp [c]
    · simp [c, hf z w713276 o c]

lemma w922142 {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') : ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases e : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c, v, hc⟩ := e
    have w259388 : ∀ c' v', c' ≠ c → Φ c' v' = 0 := fun c' v' n => by_contra fun k => n (h _ _ _ _ k hc)
    rw [Fintype.sum_eq_single c fun c' n => prod_eq_zero (mem_univ v₀) (w259388 c' v₀ n)]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c fun c' n => w259388 c' v n
  · push Not at e
    rw [prod_eq_zero (mem_univ v₀) (by simp [e]), sum_eq_zero fun c _ => prod_eq_zero (mem_univ v₀) (e c v₀)]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool} {ψ : (Fin 4 → Fin 4 → w689164 l) → w654877}

def w230929 (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → w689164 l) → w654877) : Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → w689164 l) → w654877, (∀ sd, w431144 D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (w633581 row sd p.1) p.2) θ)

lemma w230929.mono {s' : ℕ} (h : w230929 D j s row M ψ) (hs : s ≤ s') : w230929 D j s' row M ψ :=
  let ⟨B, h1, h2⟩ := h; ⟨B, fun sd => (h1 sd).mono hs, h2⟩

lemma w230929.w917848 (h : w230929 D j s row M ψ) :
    w431144 D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → w689164 l => ψ fun v t => a (v, t) := by
  obtain ⟨B, h1, h2⟩ := h
  have side := fun sd => (h1 sd).comp (κ := Fin 4 × Fin 4 ⊕ M)
    (t := fun y => Sum.elim (fun p => y (.inl (w633581 row sd p.1, p.2))) fun m => y (.inr m))
    (by rintro (p | m) <;> exact w343862.v910903 _)
  exact ((w431144.v227210 side).v078602.mono (by simp)).congr fun a => h2 _

lemma w230929.v394241 (h : w431144 D j s fun a : Fin 4 × Fin 4 → w689164 l => ψ fun v t => a (v, t)) (hM : card M = 8) :
    w230929 D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  let z : Fin 4 → Fin 4 → Bool × Fin 4 ⊕ M := fun v t =>
    w415405 row (fun b => Sum.inl (b, t)) (fun b => Sum.inr (q (b, t))) v
  refine ⟨fun sd w => cond sd (v777704 (∀ m, w (.inr m) = w (.inl (q.symm m)))) (ψ fun v t => w (z v t)), ?_, fun x => ?_⟩
  · rintro (_ | _)
    · exact (h.comp (t := fun w p => w (z p.1 p.2)) fun _ => w343862.v910903 _).mono (by omega)
    · exact (w431144.eq Sum.inr fun m => Sum.inl (q.symm m)).mono (by rw [hM]; omega)
  · simp only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr, ← funext_iff, w967944]
    congr 1; funext v t
    cases row <;> fin_cases v <;> simp [z, w415405, w633581]

abbrev w996845 := Option (Fin 4 ⊕ Bool × Fin 5)
def w165243 {W : Type} (θ : W) (x : Fin 4 → W) (u : Bool → Fin 5 → W) : w996845 → W :=
  fun o => o.elim θ (Sum.elim x fun p => u p.1 p.2)
def v940944 (B : Fin 4 → (w996845 → w689164 l) → w654877) (x : Fin 4 → Fin 4 → w689164 l) : w654877 :=
  ∑ θ, ∑ u : Fin 4 → Fin 5 → w689164 l, ∏ v, B v (w165243 θ (x v) fun c => u (w055375 v c))

def w510497 (B : Fin 4 → (w996845 → w689164 l) → w654877) (row sd : Bool) (x : Bool × Fin 4 → w689164 l)
    (z : Option (Bool × Fin 5) → w689164 l) : w654877 :=
  ∑ i : Fin 5 → w689164 l, ∏ b, B (w633581 row sd b)
    (w165243 (z none) (fun t => x (b, t)) fun c => if c = row then i else fun q => z (some (b == sd, q)))

variable {B : Fin 4 → (w996845 → w689164 l) → w654877}

omit [Val] in
lemma w704084 (row : Bool) (x : Fin 4 → Fin 4 → w689164 l) :
    v940944 B x = ∑ z, ∏ sd, w510497 B row sd (fun p => x (w633581 row sd p.1) p.2) z := by
  simp only [v940944, w936140 row, w635065 row, w425823]
  exact (w090426 _).trans (sum_congr rfl fun z _ => w763400 fun sd (i : Fin 5 → w689164 l) =>
    ∏ b, B (w633581 row sd b) (w165243 (z none) (x (w633581 row sd b)) fun c =>
      if c = row then i else fun q => z (some (b == sd, q))))

lemma w253556 (hB : ∀ v, w431144 D j s (B v)) (w293067 : Option (Bool × Fin 5) → Option M) (row sd : Bool) :
    w431144 D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → w689164 l =>
      w510497 B row sd (fun p => a (.inl p)) fun o => (w293067 o).elim 0 fun m => a (.inr m) := by
  have w780036 := fun b => (hB (w633581 row sd b)).comp (κ := (Bool × Fin 4 ⊕ M) ⊕ Fin 5)
    (t := fun y => w165243 ((w293067 none).elim 0 fun m => y (.inl (.inr m))) (fun t => y (.inl (.inl (b, t))))
      fun c => if c = row then fun q => y (.inr q)
        else fun q => (w293067 (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m))) (by
      rintro (_ | t | ⟨c, q⟩)
      · exact w343862.opt _ _
      · exact w343862.v910903 _
      · by_cases e : c = row <;> simp only [w165243, e, Option.elim_some, Sum.elim_inr, ite_true, ite_false]
        exacts [w343862.v910903 _, w343862.opt _ _])
  exact ((w431144.v227210 w780036).v078602.mono (by simp)).congr fun a => rfl

omit [Val] in
lemma w564509 {w133764 : Fin 5 → Prop} (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ w133764 q → y (some (.inr (!row, q))) = 0)
    {x z} (h : w510497 B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ w133764 q) : z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (prod_ne_zero_iff.1 hi (!t) (mem_univ _)) q hq
  simpa [w165243] using this

lemma w230929.v036057 (hB : ∀ v, w431144 D j s (B v)) (w133764 : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ w133764 q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, w133764 p.2} = card M) :
    w230929 D j (5 * 2 ^ l + 2 * s) row M (v940944 B) := by
  obtain ⟨w293067, hrd⟩ := w110371 (V := w689164 l) (K := w654877) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, w133764 p.2) (by convert hM)
  refine ⟨_, w253556 hB w293067 row, fun x => ?_⟩
  rw [w704084 row x, hrd]
  · rfl
  rintro z hz (_ | ⟨t, q⟩) ho
  · simp at ho
  · exact w564509 h0 (prod_ne_zero_iff.1 hz false (mem_univ _)) t (by simpa using ho)

end
end w357961.v810778.v900361
