module

public import P.M28963
public import P.M86784
public import P.M61650
public import P.M37888
public import P.M96460

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w483036
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.w541013.w338991

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w260612 (E : w541013 L) {μ : Type} [DecidableEq μ] {q : Option μ → ℕ} (S : Finset μ)
    (V : ∀ i, w131897 → w778835 E.w.D (q i)) : ∀ i, w131897 → w778835 E.w.D (q i)
  | none => V none
  | some k => if k ∈ S then E.w947723 (V (some k)) (V none) else V (some k)

theorem w434583 (E : w541013 L) {μ : Type} [Fintype μ] [DecidableEq μ] {m r e : ℕ} {s : w354910 L}
    {q : Option μ → ℕ} [∀ i, NeZero (q i)] (V : ∀ i, w131897 → w778835 E.w.D (q i)) (hc : 1 ≤ E.w229224)
    (hnone : q none = E.P ^ e) (hsome : ∀ k, q (some k) = E.P ^ e * E.Υ ^ 2)
    (hcard : 2 * (Fintype.card (Option μ) : ℝ) ≤ E.sc.T) (w604799 : ∀ i, E.w323743 m s (q i))
    (w910240 : ∀ i, E.v886155 m r (q i)) (hV : E.w295295 V) (S : Finset μ) (k : μ) (hk : k ∉ S)
    (w069565 : v780494 (fun o => E.w.w623945 1 (E.w947723 (V (some k)) (V none)) o ≠
      E.w.w623945 1 (V (some k)) o + E.w.w623945 1 (V none) o) ≤ E.sc.τ / 8) :
    dist (E.S.v040221 (E.w158919 (fun _ => s) q (w260612 E (insert k S) V)))
      (E.S.v040221 (E.w158919 (fun _ => s) q (w260612 E S V))) ≤ E.sc.e * E.sc.T ^ 2 := by
  have w513829 : ∀ T : Finset μ, E.w295295 (w260612 E T V) := by
    intro T
    have h := w063112.w523873 hV (w221997.w693369 E.w.D T q)
    have he : (fun o i => w260612 E T V i o) =
        fun o => w221997.w693369 E.w.D T q (fun i => V i o) := by
      funext o i
      cases i with
      | none => rfl
      | some j =>
        by_cases hj : j ∈ T
        · simp only [w260612, w221997.w693369, w221997.w370716, Equiv.coe_fn_mk,
            hj, ↓reduceIte]
          rfl
        · simp only [w260612, w221997.w693369, w221997.w370716, Equiv.coe_fn_mk,
            hj, ↓reduceIte]
    unfold w541013.w295295
    rw [he]
    exact h
  have w713276 : (some k : Option μ) ≠ none := Option.some_ne_none k
  have hsplit : ∀ T : Finset μ, E.w158919 (fun _ => s) q (w260612 E T V) =
      (E.ℛ.w293067 s (q (some k)) (w260612 E T V (some k)) ⊞₂ E.ℛ.w293067 s (q none) (V none)) ⊞₂
        w381257 ((Finset.univ.erase (some k)).erase none) (fun i => E.ℛ.w293067 s (q i) (w260612 E T V i)) := by
    intro T
    unfold w541013.w158919
    exact (w221997.w346714 E (fun _ => s) q (w260612 E T V) w604799 (w513829 T)).w431323
      (Finset.mem_univ _) (Finset.mem_univ _) w713276
  have w220781 : w381257 ((Finset.univ.erase (some k)).erase none)
        (fun i => E.ℛ.w293067 s (q i) (w260612 E (insert k S) V i)) =
      w381257 ((Finset.univ.erase (some k)).erase none) (fun i => E.ℛ.w293067 s (q i) (w260612 E S V i)) := by
    apply w703576.w660159
    intro i hi
    rcases i with _ | j
    · simp at hi
    · have hjk : j ≠ k := by
        rintro rfl
        simp at hi
      have h1 : w260612 E (insert k S) V (some j) = w260612 E S V (some j) := by
        by_cases hj : j ∈ S <;> simp [w260612, hj, hjk]
      rw [h1]
  have w578897 : w260612 E (insert k S) V (some k) = E.w947723 (V (some k)) (V none) := by
    simp [w260612]
  have w532320 : w260612 E S V (some k) = V (some k) := by
    simp [w260612, hk]
  rw [hsplit (insert k S), hsplit S, w220781, w578897, w532320]
  refine (w920300.w379801.w704844.w167573 E.S _ _).trans ?_
  refine (w883580.w612804 _ _ _).trans ?_
  have hXY : w369767 (v908891 (V (some k)) (V none)) :=
    w883580.Field.v690086.w993584.w657994.w155375 V hV w713276
  have hX' : w369767 (E.w947723 (V (some k)) (V none)) :=
    (hXY.w153800 (fun y j => (((y j).val : ℕ) : ZMod (q (some k))))).v206528
  have ht := w302271.w990789 E (w604799 (some k))
  exact E.ℛ.w688120 hc ht ht (fun _ _ _ => le_rfl) (w604799 (some k)).2.2.2.2 (w604799 none).2.2.2.2
    (w604799 (some k)).2.2.2.2 hXY hX' 1 (Or.inl rfl) (by simpa only [one_mul] using w069565)

end w920300.w541013.w483036

end
