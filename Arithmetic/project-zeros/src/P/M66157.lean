module

public import P.M91504
public import P.M86260
public import P.M44447
public import P.M94374
public import P.M62551

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w362694
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w919042 {D : Type} {n n' : ℕ} (h : n = n') (X : w131897 → w778835 D n) : w131897 → w778835 D n' :=
  fun ω => cast (congrArg (w778835 D) h) (X ω)

theorem w255581 (E : w541013 L) {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (a : w354910 L)
    (X : w131897 → w778835 E.w.D n) : E.ℛ.w293067 a n X = E.ℛ.w293067 a n' (w919042 h X) := by
  subst h
  rfl

theorem w936481 (E : w541013 L) {n n' : ℕ} (h : n = n') (X : w131897 → w778835 E.w.D n) :
    E.S.w664428 X = E.S.w664428 (w919042 h X) := by
  subst h
  rfl

theorem w590486 (E : w541013 L) {n n' k k' : ℕ} (h : n = n') (h' : k = k') (X : w131897 → w778835 E.w.D n)
    (Y : w131897 → w778835 E.w.D k) : E.w947723 (w919042 h X) (w919042 h' Y) = w919042 h (E.w947723 X Y) := by
  subst h
  subst h'
  rfl

theorem w791607 (E : w541013 L) {q q' : ℕ} (X : w131897 → w778835 E.w.D q) (Y : w131897 → w778835 E.w.D q') :
    E.w.w425505 1 X (fun o => (1 : 𝓞 L) * E.w.w623945 1 Y o) = E.w947723 X Y := by
  funext o j
  simp only [w883580.Field.v690086.w178017.w425505, w883580.Field.v690086.w178017.w623945, w541013.w947723, w251105, w909024, w883580.Field.w136914, one_mul,
    Pi.add_apply]
  congr 1
  rw [Module.Basis.repr_sum_self]
  simp

def w406929 {ι : Type} [DecidableEq ι] {x y : ι} (hxy : x ≠ y) : Option (Option (w176697 x y)) ≃ ι where
  toFun o := match o with
    | none => x
    | some none => y
    | some (some z) => z.1
  invFun i := if h : i = x then none else if h' : i = y then some none else some (some ⟨i, h, h'⟩)
  left_inv o := by
    rcases o with _ | _ | z
    · simp
    · simp [hxy.symm]
    · simp [z.2.1, z.2.2]
  right_inv i := by
    by_cases h : i = x
    · subst h
      simp
    · by_cases h' : i = y
      · subst h'
        simp [h]
      · simp [h, h']

def w050890 (D : Type) {ι : Type} [DecidableEq ι] (q : ι → ℕ) {x y : ι} (hxy : x ≠ y) {n₁ n₂ : ℕ}
    (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) :
    (∀ i, w778835 D (q i)) ≃ w778835 D n₁ × w778835 D n₂ × (w176697 x y → w778835 D n₂) where
  toFun c := (cast (congrArg (w778835 D) hx) (c x), cast (congrArg (w778835 D) (hz y hxy.symm)) (c y),
    fun z => cast (congrArg (w778835 D) (hz z.1 z.2.1)) (c z.1))
  invFun p i := if h : i = x then cast (congrArg (w778835 D) ((congrArg q h).trans hx)).symm p.1
    else if h' : i = y then cast (congrArg (w778835 D) (hz i h)).symm p.2.1
    else cast (congrArg (w778835 D) (hz i h)).symm (p.2.2 ⟨i, h, h'⟩)
  left_inv c := by
    funext i
    by_cases h : i = x
    · subst h
      simp
    · by_cases h' : i = y
      · subst h'
        simp [h]
      · simp [h, h']
  right_inv p := by
    obtain ⟨a, b, f⟩ := p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp [hxy.symm]
    · funext z
      simp [z.2.1, z.2.2]

theorem w263571 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y) (q : ι → ℕ)
    [∀ z, NeZero (q z)] {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (X : ∀ z, w131897 → w778835 E.w.D (q z)) (hx : q x = n₁)
    (hz : ∀ z, z ≠ x → q z = n₂) (w513829 : E.w295295 X) :
    w369767 fun ω => (w919042 hx (X x) ω, w919042 (hz y hxy.symm) (X y) ω,
      fun z : w176697 x y => w919042 (hz z.1 z.2.1) (X z.1) ω) :=
  w063112.w523873 w513829 (w050890 E.w.D q hxy hx hz)

theorem w767886 (E : w541013 L) {ν : Type} [Fintype ν] [DecidableEq ν] {n n' : ℕ} [NeZero n] [NeZero n']
    (X : w131897 → w778835 E.w.D n) (Y : w131897 → w778835 E.w.D n') (T : ν → w131897 → w778835 E.w.D n')
    (h : w369767 fun ω => (X ω, Y ω, fun z => T z ω)) : w369767 fun ω => (E.w947723 X Y ω, Y ω, fun z => T z ω) :=
  w063112.w523873 h
    { toFun := fun p => (fun j => p.1 j + (((p.2.1 j).val : ℕ) : ZMod n), p.2.1, p.2.2)
      invFun := fun p => (fun j => p.1 j - (((p.2.1 j).val : ℕ) : ZMod n), p.2.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

theorem w566827 (E : w541013 L) {f f' : w541013.w263970 L} (h : ∀ τ j, f τ j ≤ f' τ j) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.v500975 f τ k μ ≤ E.v500975 f' τ k μ := by
  unfold w541013.v500975
  apply Finset.sum_le_sum
  intro j _
  have := h τ j
  split_ifs <;> first | exact le_rfl | positivity | (exfalso; omega)

theorem w299198 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (a : ι → w354910 L) (m : ℕ) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X X' : ∀ z, w131897 → w778835 E.w.D (q z)) (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) (w513829 : E.w295295 X)
    (hF : ∀ z, E.w323743 m (a z) (q z)) (w546882 : X' x = E.w947723 (X x) (X y)) (w393664 : ∀ z, z ≠ x → X' z = X z) :
    E.w158919 a q X' = E.ℛ.w293067 (a x) n₁ (E.w947723 (w919042 hx (X x)) (w919042 (hz y hxy.symm) (X y))) ⊞₂
      E.ℛ.w293067 (a y) n₂ (w919042 (hz y hxy.symm) (X y)) ⊞₂
      E.w158919 (fun z : w176697 x y => a z.1) (fun _ => n₂) (fun z => w919042 (hz z.1 z.2.1) (X z.1)) := by
  let U := E.w947723 (w919042 hx (X x)) (w919042 (hz y hxy.symm) (X y))
  let Y₀ := w919042 (hz y hxy.symm) (X y)
  let T₀ : w176697 x y → w131897 → w778835 E.w.D n₂ := fun z => w919042 (hz z.1 z.2.1) (X z.1)
  let a' : Option (Option (w176697 x y)) → w354910 L := fun o => match o with
    | none => a x
    | some none => a y
    | some (some z) => a z.1
  let qq := w134786.w266819 (ι := w176697 x y) n₁ n₂ n₂
  let w689064 : ∀ o, w131897 → w778835 E.w.D (qq o) := w134786.w270974 U Y₀ T₀
  have w846345 : w369767 fun ω => (U ω, Y₀ ω, fun z => T₀ z ω) := w767886 E _ _ _ (w263571 E hxy q X hx hz w513829)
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
  have w167635 : ∀ o, E.ℛ.w293067 (a (e o)) (q (e o)) (X' (e o)) = E.ℛ.w293067 (a' o) (qq o) (w689064 o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ℛ.w293067 (a x) (q x) (X' x) = E.ℛ.w293067 (a x) n₁ (E.w947723 (w919042 hx (X x)) (w919042 (hz y hxy.symm) (X y)))
      rw [w546882, w590486]
      exact w255581 E hx (a x) _
    · show E.ℛ.w293067 (a y) (q y) (X' y) = E.ℛ.w293067 (a y) n₂ Y₀
      rw [w393664 y hxy.symm]
      exact w255581 E _ (a y) _
    · show E.ℛ.w293067 (a z.1) (q z.1) (X' z.1) = E.ℛ.w293067 (a z.1) n₂ (T₀ z)
      rw [w393664 z.1 z.2.1]
      exact w255581 E _ (a z.1) _
  calc E.w158919 a q X' = w381257 Finset.univ (fun i => E.ℛ.w293067 (a i) (q i) (X' i)) := rfl
    _ = w381257 (Finset.univ.map e.toEmbedding) (fun i => E.ℛ.w293067 (a i) (q i) (X' i)) := by
      rw [Finset.map_univ_equiv]
    _ = w381257 Finset.univ (fun o => E.ℛ.w293067 (a (e o)) (q (e o)) (X' (e o))) :=
      w368836.w200271 w209780 e.toEmbedding (fun o _ => by
        show E.ℛ.w293067 (a (e o)) (q (e o)) (X' (e o)) ∈ 𝒦
        rw [w167635 o]
        exact hmem o)
    _ = w381257 Finset.univ (fun o => E.ℛ.w293067 (a' o) (qq o) (w689064 o)) := by
      congr 1
      funext o
      exact w167635 o
    _ = _ := w134786.w860291 w209780 _ hmem

end w920300.w541013.w362694

end
