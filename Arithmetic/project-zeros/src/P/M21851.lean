module
public import P.M66157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w532881
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.w541013.w362694

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w195702 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (a : ι → w354910 L) (m : ℕ) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X : ∀ z, w131897 → w778835 E.w.D (q z)) (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) (w513829 : E.w295295 X)
    (hF : ∀ z, E.w323743 m (a z) (q z)) :
    E.w158919 a q X = E.ℛ.w293067 (a x) n₁ (w919042 hx (X x)) ⊞₂ E.ℛ.w293067 (a y) n₂ (w919042 (hz y hxy.symm) (X y)) ⊞₂
      E.w158919 (fun z : w176697 x y => a z.1) (fun _ => n₂) (fun z => w919042 (hz z.1 z.2.1) (X z.1)) := by
  let U := w919042 hx (X x)
  let Y₀ := w919042 (hz y hxy.symm) (X y)
  let T₀ : w176697 x y → w131897 → w778835 E.w.D n₂ := fun z => w919042 (hz z.1 z.2.1) (X z.1)
  let a' : Option (Option (w176697 x y)) → w354910 L := fun o => match o with
    | none => a x
    | some none => a y
    | some (some z) => a z.1
  let qq := w134786.w266819 (ι := w176697 x y) n₁ n₂ n₂
  let w689064 : ∀ o, w131897 → w778835 E.w.D (qq o) := w134786.w270974 U Y₀ T₀
  have w846345 : w369767 fun ω => (U ω, Y₀ ω, fun z => T₀ z ω) := w263571 E hxy q X hx hz w513829
  have hJX : E.w295295 w689064 := w134786.w695777 _ _ _ w846345
  have w604799 : ∀ o, E.w323743 m (a' o) (qq o) := by
    intro o
    rcases o with _ | _ | z
    · show E.w323743 m (a x) n₁
      rw [← hx]
      exact hF x
    · show E.w323743 m (a y) n₂
      rw [← hz y hxy.symm]
      exact hF y
    · show E.w323743 m (a z.1) n₂
      rw [← hz z.1 z.2.1]
      exact hF z.1
  have hX' := w834876.1 hJX
  have hxo : ∀ o, w521195 (E.ℛ.w293067 (a' o) (qq o) (w689064 o)) ∧ v050344 (w689064 o) (E.ℛ.w293067 (a' o) (qq o) (w689064 o)) := by
    intro o
    have hT : w733139 E.w E.sc E.w229224 E.B m (a' o) :=
      ⟨(w604799 o).1, (w604799 o).2.1, E.g, E.w654594, E.w989337, (w604799 o).2.2.2.1⟩
    exact ⟨E.ℛ.w252960 (w689064 o) hT (w604799 o).2.2.2.2 (hX'.1 o), E.ℛ.fix (w689064 o) hT (w604799 o).2.2.2.2 (hX'.1 o)⟩
  have hD : E.w.W.IsDense := E.w.tov166225.w175832
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 hX'.2 hxo
  let e : Option (Option (w176697 x y)) ≃ ι := w406929 hxy
  have w167635 : ∀ o, E.ℛ.w293067 (a (e o)) (q (e o)) (X (e o)) = E.ℛ.w293067 (a' o) (qq o) (w689064 o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ℛ.w293067 (a x) (q x) (X x) = E.ℛ.w293067 (a x) n₁ (w919042 hx (X x))
      exact w255581 E hx (a x) _
    · show E.ℛ.w293067 (a y) (q y) (X y) = E.ℛ.w293067 (a y) n₂ Y₀
      exact w255581 E _ (a y) _
    · show E.ℛ.w293067 (a z.1) (q z.1) (X z.1) = E.ℛ.w293067 (a z.1) n₂ (T₀ z)
      exact w255581 E _ (a z.1) _
  calc E.w158919 a q X = w381257 Finset.univ (fun i => E.ℛ.w293067 (a i) (q i) (X i)) := rfl
    _ = w381257 (Finset.univ.map e.toEmbedding) (fun i => E.ℛ.w293067 (a i) (q i) (X i)) := by
      rw [Finset.map_univ_equiv]
    _ = w381257 Finset.univ (fun o => E.ℛ.w293067 (a (e o)) (q (e o)) (X (e o))) :=
      w368836.w200271 w209780 e.toEmbedding (fun o _ => by
        show E.ℛ.w293067 (a (e o)) (q (e o)) (X (e o)) ∈ 𝒦
        rw [w167635 o]
        exact hmem o)
    _ = w381257 Finset.univ (fun o => E.ℛ.w293067 (a' o) (qq o) (w689064 o)) := by
      congr 1
      funext o
      exact w167635 o
    _ = _ := w134786.w860291 w209780 _ hmem

end w920300.w541013.w532881

end
