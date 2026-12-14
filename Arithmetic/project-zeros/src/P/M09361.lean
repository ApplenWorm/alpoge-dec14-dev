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
    ∑ θ, f θ = ∑ θ : w689164 l, f fun k => θ (e k) := by
  exact ((Equiv.arrowCongr e (Equiv.refl F)).symm.sum_comp f).symm
lemma w100854 (e : Fin (2 ^ l) ≃ v188849 l) (f : (Fin 4 → w433119 (4 + 1) (2 ^ l) → F) → w654877) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → w689164 l, f fun v q => u v q.1 (e q.2) := by
  exact (Equiv.sum_comp
    { toFun := fun u v q => u v q.1 (e q.2), invFun := fun u v a b => u v (a, e.symm b)
      left_inv := fun u => by ext; simp, right_inv := fun u => by ext; simp } f).symm

variable [Val]

lemma w966359 (h : w483981 D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (w996845 → w689164 l) → w654877) (G : Bool → (Fin 4 → Fin 4 → w689164 l) → w654877),
      (∀ c v, w431144 D j s (A c v)) ∧ (∀ b, w431144 D j s fun a : Fin 4 × Fin 4 → w689164 l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, w279396 D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, v940944 (A c) x) fun b => G b x := by
  obtain ⟨e⟩ : Nonempty (Fin (2 ^ l) ≃ v188849 l) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  obtain ⟨A, G, hA, hG, hAn, w875819, hu, hz, ht⟩ := h
  refine ⟨fun c v a => A c v (w611358 e a), fun b x => G b fun z => x z.1 z.2.1 (e z.2.2), fun c v => ⟨?_, fun a => hAn c v _⟩,
    fun b => ⟨w609473 (hG b) fun z => ((z.1, z.2.1), e z.2.2), fun a => ⟨(ht fun z => a (z.1, z.2.1) (e z.2.2)).f670928 (some b), w875819 b _⟩⟩,
    fun c c' v v' y y' h1 h2 h3 => hu c c' v v' _ _ h1 h2 fun k => congrFun h3 (e k),
    fun c v y hy b q hq => funext fun w => by simpa [w611358] using hz c v _ hy b (q, e.symm w) hq, fun x => ?_⟩
  · exact w987486 (w609473 (hA c v) (Sum.elim (fun k => (none, e k)) (Sum.elim (fun q => (some (.inl q.1), e q.2))
      fun q => (some (.inr (q.1, q.2.1)), e q.2.2)))) fun x => congrArg (A c v) (funext fun i => by rcases i with k | q | q <;> rfl)
  · convert ht (fun z => x z.1 z.2.1 (e z.2.2)) using 2
    · exact ⟨fun h j => congrFun (congrFun h _) _, fun h => funext fun t => funext fun w => by simpa using h (t, e.symm w)⟩
    · exact ⟨fun h j => congrFun (congrFun h _) _, fun h => funext fun t => funext fun w => by simpa using h (t, e.symm w)⟩
    rename_i st
    rcases st with _ | b
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [v940944, w597856 e]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [w100854 e]
      rfl
    · rfl

def w133764 (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma w291349 (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, w133764 hi p.2} = card (Fin (w307730 hi (.inl hi))) := by
  rw [Fintype.card_fin]
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [w133764, w307730]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [w133764, w307730]

lemma w247551 (h : w483981 D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (w996845 → w689164 l) → w654877) (G : Bool → (Fin 4 → Fin 4 → w689164 l) → w654877),
      (∀ hi v, w431144 D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, w431144 D j s fun a : Fin 4 × Fin 4 → w689164 l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ w133764 hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, w279396 D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (v940944 (B false) x + v940944 (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, hu, hz, ht⟩ := w966359 h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G,
    fun hi v => ?_, hG, fun hi v y hy q hq => ?_, fun x => ?_⟩
  · cases hi
    · exact (hA _ v).mono (by omega)
    · exact (w431144.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · cases hi
    · exact hz _ v y hy true q (by have := q.isLt; simp [w133764] at hq; simp; omega)
    · obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c : Fin 4, A c.castSucc v y ≠ 0 from hy)
      exact hz _ v y hc false q (by have := c.isLt; simp [w133764] at hq; simp; omega)
  · convert ht x using 2
    rename_i st
    rcases st with _ | b
    · show _ + _ = ∑ c, v940944 (A c) x
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
      calc _ = ∑ θ : w689164 l, ∑ u : Fin 4 → Fin 5 → w689164 l, ∑ c : Fin 4,
              ∏ v, A c.castSucc v (w165243 θ (x v) fun c' => u (w055375 v c')) :=
            Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun u _ =>
              w922142 (fun c v => A c.castSucc v (w165243 θ (x v) fun c' => u (w055375 v c')))
                fun c c' v v' h1 h2 => Fin.castSucc_injective _ (hu _ _ v v' (w165243 θ (x v) fun b => u (w055375 v b)) (w165243 θ (x v') fun b => u (w055375 v' b)) h1 h2 rfl)
        _ = ∑ θ : w689164 l, ∑ c : Fin 4, ∑ u : Fin 4 → Fin 5 → w689164 l,
              ∏ v, A c.castSucc v (w165243 θ (x v) fun c' => u (w055375 v c')) :=
            Finset.sum_congr rfl fun θ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    · rfl

theorem w190664 (h : w483981 D j p 4 (2 ^ l) s) :
    ∃ A : w383603 (w689164 l), w375796 D j p A ∧ ∀ row st side, w431144 D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, h0, ht⟩ := w247551 h
  have cut : ∀ hi, w230929 D j (5 * 2 ^ l + 2 * (132 + 40 * s)) hi (Fin (w307730 hi (.inl hi))) (v940944 (B hi)) :=
    fun hi => w230929.v036057 (hB hi) (w133764 hi) (h0 hi) (w291349 hi)
  let ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → w689164 l) → w654877 := fun st => st.elim (fun hi => v940944 (B hi)) G
  have hR : ∀ row st, w230929 D j (1000 * (s + 2 ^ l)) row (Fin (w307730 row st)) (ψ st) := by
    intro row st
    have hl : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    rcases st with hi | b
    · by_cases hr : row = hi
      · subst hr
        exact (cut row).mono (by omega)
      · refine (w230929.v394241 (cut hi).w917848 (by simp [w307730, hr])).mono ?_
        cases hi <;> simp [w307730] <;> omega
    · exact (w230929.v394241 (hG b) (by simp [w307730])).mono (by omega)
  unfold w230929 at hR
  choose A hA w459112 using hR
  exact ⟨A, ⟨ψ, ht, w459112⟩, hA⟩

end
end w357961.v810778.v900361
