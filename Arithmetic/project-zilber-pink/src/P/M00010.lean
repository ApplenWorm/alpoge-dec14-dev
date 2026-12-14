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

def w415405 (row : Bool) (a b : Bool → V) : Fin 4 → V :=
  ![a true, cond row b a false, b true, cond row a b false]

lemma w635065 (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (w633581 row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, Fintype.prod_bool, w633581] <;> ring

def w412903 (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma w425823 (row sd b c : Bool) (cut int : Bool → V) :
    w412903 row cut int (w055375 (w633581 row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma w936140 [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (w412903 row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun p : (Bool → V) × (Bool → V) => w412903 row p.1 p.2) ?_ _ _
    fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2
    ⟨fun u => (fun b => u (cond row (cond b 1 0) (cond b 3 2)),
    fun b => u (cond row (cond b 3 2) (cond b 1 0))), fun p => ?_, fun u => ?_⟩
  · cases row <;> ext b <;> cases b <;> rfl
  · funext i; fin_cases i <;> cases row <;> rfl

lemma w090426 {A B : Type} [Fintype V] [Fintype A] [Fintype B]
    (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p o => o.elim p.1 fun q => p.2 q.1 q.2,
    fun z => (z none, fun a b => z (some (a, b))), fun _ => rfl,
    fun z => funext fun o => by cases o <;> rfl⟩ _ _ fun _ => rfl

lemma w110371 {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (w661643 : O → Prop)
    (h : card {o // w661643 o} = card M) : ∃ w293067 : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ w661643 o → z o = 0) →
        ∑ z, f z = ∑ θ : M → V, f fun o => (w293067 o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  let w293067 : O → Option M := fun o => if hc : w661643 o then some (e ⟨o, hc⟩) else none
  refine ⟨w293067, fun f hf => Eq.symm (Fintype.sum_of_injective (fun θ o => (w293067 o).elim 0 θ)
    (fun θ θ' hθ => funext fun m => by simpa [w293067, (e.symm m).2] using congrFun hθ (e.symm m))
    _ f (fun z hz => ?_) fun _ => rfl)⟩
  by_contra h0
  refine hz ⟨fun m => z (e.symm m), funext fun o => ?_⟩
  by_cases hc : w661643 o
  · simp [w293067, hc]
  · simp [w293067, hc, hf z h0 o hc]

lemma w922142 {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') :
    ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  by_cases hz : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c₀, v₀, h₀⟩ := hz
    have hc (c v) (hc : c ≠ c₀) : Φ c v = 0 := by_contra fun h' => hc (h c c₀ v v₀ h' h₀)
    rw [Fintype.sum_eq_single c₀ fun c hc' => prod_eq_zero (mem_univ v₀) (hc c v₀ hc')]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c₀ fun c => hc c v
  · push_neg at hz
    simp [hz, zero_pow, Fintype.card_ne_zero]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool}
  {ψ : (Fin 4 → Fin 4 → w689164 l) → w654877}

def w230929 (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → w689164 l) → w654877) :
    Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → w689164 l) → w654877, (∀ sd, w431144 D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (w633581 row sd p.1) p.2) θ)

lemma w230929.mono {s' : ℕ} (h : w230929 D j s row M ψ) (hs : s ≤ s') : w230929 D j s' row M ψ := by
  obtain ⟨B, hB, hψ⟩ := h
  exact ⟨B, fun sd => (hB sd).mono hs, hψ⟩

lemma w230929.w917848 (h : w230929 D j s row M ψ) :
    w431144 D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → w689164 l =>
      ψ fun v t => a (v, t) := by
  obtain ⟨B, hB, hψ⟩ := h
  refine ((w431144.v078602 (B := M) (w431144.v227210 (J := Bool) fun sd => (hB sd).comp
    (t := fun y : Fin 4 × Fin 4 ⊕ M → w689164 l =>
      Sum.elim (fun p => y (.inl (w633581 row sd p.1, p.2))) fun m => y (.inr m))
    fun i => ?_)).mono (by simp)).congr fun a => hψ _
  rcases i with p | m <;> exact w343862.v910903 _

lemma w230929.v394241 (h : w431144 D j s fun a : Fin 4 × Fin 4 → w689164 l => ψ fun v t => a (v, t))
    (hM : card M = 8) :
    w230929 D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  refine ⟨fun sd y => cond sd (v777704 (∀ m, y (.inr m) = y (.inl (q.symm m))))
      (ψ (w415405 row (fun b t => y (.inl (b, t))) fun b t => y (.inr (q (b, t))))),
    fun sd => ?_, fun x => ?_⟩
  · cases sd
    · refine (h.comp (t := fun (y : Bool × Fin 4 ⊕ M → w689164 l) p =>
        w415405 row (fun b t => y (.inl (b, t))) (fun b t => y (.inr (q (b, t)))) p.1 p.2)
        fun i => ?_).mono (by omega)
      rcases i with ⟨v, t⟩
      fin_cases v <;> cases row <;> exact w343862.v910903 _
    · exact (w431144.eq _ _).mono (by simp [hM])
  · simp [v777704, ← funext_iff]
    exact congrArg ψ (by funext v; fin_cases v <;> cases row <;> rfl)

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
  simp only [v940944, w510497, Fintype.prod_sum]
  simp_rw [w936140 row, w635065 row, w425823]
  rw [w090426]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => ?_
  exact Finset.sum_congr (by congr!) fun _ _ => rfl

lemma w253556 (hB : ∀ v, w431144 D j s (B v)) (w293067 : Option (Bool × Fin 5) → Option M)
    (row sd : Bool) :
    w431144 D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → w689164 l =>
      w510497 B row sd (fun p => a (.inl p)) fun o => (w293067 o).elim 0 fun m => a (.inr m) := by
  refine ((w431144.v078602 (B := Fin 5) (w431144.v227210 (J := Bool) fun b => (hB (w633581 row sd b)).comp
    (t := fun y : (Bool × Fin 4 ⊕ M) ⊕ Fin 5 → w689164 l =>
      w165243 ((w293067 none).elim 0 fun m => y (.inl (.inr m)))
      (fun t => y (.inl (.inl (b, t)))) fun c => if c = row then fun q => y (.inr q)
        else fun q => (w293067 (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m)))
    fun i => ?_)).mono (by simp)).congr fun a => rfl
  rcases i with _ | (t | ⟨_ | _, q⟩) <;> cases row <;>
    first | exact w343862.v910903 _ | exact w343862.opt _ _

omit [Val] in
lemma w564509 {w133764 : Fin 5 → Prop}
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ w133764 q → y (some (.inr (!row, q))) = 0)
    {x z} (h : w510497 B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ w133764 q) :
    z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (fun h' => hi (prod_eq_zero (mem_univ (!t)) h')) q hq
  cases row <;> cases t <;> simpa [w165243] using this

lemma w230929.v036057 (hB : ∀ v, w431144 D j s (B v)) (w133764 : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ w133764 q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, w133764 p.2} = card M) :
    w230929 D j (5 * 2 ^ l + 2 * s) row M (v940944 B) := by
  obtain ⟨w293067, hrd⟩ := w110371 (V := w689164 l) (K := w654877) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, w133764 p.2) (by convert hM)
  refine ⟨_, fun sd => w253556 hB w293067 row sd,
    fun x => (w704084 row x).trans (hrd _ fun z hz o hc => ?_)⟩
  rcases o with _ | ⟨t, q⟩
  · simp at hc
  · have hf : w510497 B row false (fun p => x (w633581 row false p.1) p.2) z ≠ 0 := fun h' =>
      hz (by simp [Fintype.prod_bool, h'])
    exact w564509 h0 hf t (by simpa using hc)

end
end w357961.v810778.v900361
