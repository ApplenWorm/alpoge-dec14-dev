module

public import P.M00010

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

variable {D j l s : ℕ} {p : w049791}

def w611358 (e : Fin (2 ^ l) ≃ v188849 l) (a : w996845 → w689164 l) :
    Fin (2 ^ l) ⊕ w433119 4 (2 ^ l) ⊕ Bool × w433119 (4 + 1) (2 ^ l) → F :=
  Sum.elim (fun k => a none (e k))
    (Sum.elim (fun q => a (some (.inl q.1)) (e q.2)) fun q => a (some (.inr (q.1, q.2.1))) (e q.2.2))

lemma w597856 (e : Fin (2 ^ l) ≃ v188849 l) (f : (Fin (2 ^ l) → F) → w654877) :
    ∑ θ, f θ = ∑ θ : w689164 l, f fun k => θ (e k) :=
  ((e.arrowCongr (Equiv.refl F)).symm.sum_comp f).symm
lemma w100854 (e : Fin (2 ^ l) ≃ v188849 l) (f : (Fin 4 → w433119 (4 + 1) (2 ^ l) → F) → w654877) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → w689164 l, f fun v q => u v q.1 (e q.2) :=
  Fintype.sum_equiv ⟨fun u v q k => u v (q, e.symm k), fun u v q => u v q.1 (e q.2), fun _ => by simp,
    fun _ => by simp⟩ _ _ fun _ => by simp

variable [Val]

lemma w966359 (h : w483981 D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (w996845 → w689164 l) → w654877) (G : Bool → (Fin 4 → Fin 4 → w689164 l) → w654877),
      (∀ c v, w431144 D j s (A c v)) ∧ (∀ b, w431144 D j s fun a : Fin 4 × Fin 4 → w689164 l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, w279396 D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, v940944 (A c) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, n746359, w043592, cls, zero, w881442⟩ := h
  let e : Fin (2 ^ l) ≃ v188849 l := Fintype.equivOfCardEq (by simp)
  let X : (Fin 4 → Fin 4 → w689164 l) → Fin 4 × w433119 4 (2 ^ l) → F := fun x q => x q.1 q.2.1 (e q.2.2)
  refine ⟨fun c v a => A c v (w611358 e a), fun b x => G b (X x), fun c v => ⟨?_, fun a => n746359 ..⟩,
    fun b => ⟨w609473 (hG b) fun q => ((q.1, q.2.1), e q.2.2), fun a => ⟨(w881442 _).f670928 (some b), w043592 ..⟩⟩,
    fun c c' v v' y y' k k' hy => cls _ _ _ _ _ _ k k' fun i => congrFun hy _,
    fun c v y k b q hq => funext fun i => ?_, fun x => ?_⟩
  · exact (hA c v).comp (g := fun x => w611358 e fun i k => x (i, k)) (by rintro (_ | _ | _) <;> exact w843220.v910903 _)
  · simpa [w611358] using zero c v _ k b (q, e.symm i) hq
  · convert w881442 (X x) using 1
    · simp only [X, funext_iff, Prod.forall, e.surjective.forall]
    · funext st
      rcases st with _ | b
      · simp only [w376492, Option.elim_none, v940944, w597856 e, w100854 e]
        refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => sum_congr rfl fun u _ =>
          prod_congr rfl fun v _ => congrArg _ ?_
        ext (_ | _ | _) <;> rfl
      · rfl

def w133764 (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma w291349 (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, w133764 hi p.2} = card (Fin (w307730 hi (.inl hi))) := by
  unfold w133764
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [w307730]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [w307730]

lemma w247551 (h : w483981 D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (w996845 → w689164 l) → w654877) (G : Bool → (Fin 4 → Fin 4 → w689164 l) → w654877),
      (∀ hi v, w431144 D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, w431144 D j s fun a : Fin 4 × Fin 4 → w689164 l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ w133764 hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, w279396 D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (v940944 (B false) x + v940944 (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, cls, zero, w881442⟩ := w966359 h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G, ?_, hG, ?_, fun x => ?_⟩
  · rintro (_ | _) v
    · exact (hA _ v).mono (by omega)
    · exact (w431144.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · rintro (_ | _) v y k q hq <;> simp only [w133764, Bool.false_eq_true, ite_true, ite_false] at hq
    · exact zero _ v y k _ q (by simp; omega)
    · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero k
      exact zero _ v y hc _ q (by simp; omega)
  · have low : v940944 (fun v y => ∑ c : Fin 4, A c.castSucc v y) x = ∑ c : Fin 4, v940944 (A c.castSucc) x := by
      simp only [v940944]
      rw [sum_comm (s := univ (α := Fin 4))]
      refine sum_congr rfl fun θ _ => ?_
      rw [sum_comm (s := univ (α := Fin 4))]
      exact sum_congr rfl fun u _ => w922142 _ fun c c' v v' k k' =>
        Fin.castSucc_injective _ (cls _ _ _ _ _ _ k k' rfl)
    convert w881442 x using 3
    rw [Fin.sum_univ_castSucc, ← low, add_comm]
    rfl

theorem w190664 (h : w483981 D j p 4 (2 ^ l) s) :
    ∃ A : w383603 (w689164 l), w375796 D j p A ∧ ∀ row st side, w431144 D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, zero, w881442⟩ := w247551 h
  have hw : 0 < 2 ^ l := by positivity
  have good := fun hi => w230929.v036057 (hB hi) (w133764 hi) (zero hi) (w291349 hi)
  have w581994 : ∀ row st, w230929 D j (1000 * (s + 2 ^ l)) row (Fin (w307730 row st))
      (Sum.elim (fun hi => v940944 (B hi)) G st) := by
    rintro row (hi | b)
    · by_cases e : row = hi
      · subst e
        exact (good row).mono (by omega)
      · have : w307730 hi (.inl hi) * 2 ^ l ≤ 7 * 2 ^ l := Nat.mul_le_mul_right _ (by cases hi <;> decide)
        exact (w230929.v394241 (good hi).w917848 (by simp [w307730, e])).mono (by rw [Fintype.card_fin]; omega)
    · exact (w230929.v394241 (hG b) (by simp [w307730])).mono (by omega)
  choose A h1 h2 using w581994
  exact ⟨A, ⟨Sum.elim (fun hi => v940944 (B hi)) G, w881442, h2⟩, h1⟩

end
end w357961.v810778.v900361
