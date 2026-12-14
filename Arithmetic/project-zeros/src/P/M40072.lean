module

public import P.M14824
import P.M13762

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w114273
variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem w388997 (φ : w315049 V) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => f v (x v))
    (h2 : ∀ x, ¬(∀ v, p v (x v)) → S x = 0) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.w167355 S ws ≤ φ.w167355 T wt := by
  have h : w821299 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v) :=
    (w821299.v419109 _ _).v663963 f p h1 h2 fun x _ => sum_le_sum fun v _ => hw v (x v)
  refine φ.w182352 h0 fun n τ hp => φ.w101873 (w821299.v804236 (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.w857491 n

structure v394223 (V : Type) : Type 1 where
  U : Type
  X : Type
  [w896389 : Fintype U]
  [w433045 : Fintype X]
  c : U → ℚ
  l : U → V → X
  inj : Function.Injective l

attribute [instance] v394223.w896389 v394223.w433045

namespace v394223
variable (N : v394223 V)

def w401430 (z : V → N.X) : ℚ := open Classical in ∑ u, if z = N.l u then N.c u else 0

theorem w632123 (u : N.U) : N.w401430 (N.l u) = N.c u := by
  rw [w401430, sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp)]
  exact ite_eq_left rfl

variable {N} in
theorem w682687 {z : V → N.X} (h : N.w401430 z ≠ 0) : ∃ u, z = N.l u := by
  rw [w401430] at h
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, w652092 hu⟩

variable {N} in
theorem w989443 (h : ∃ u, N.c u ≠ 0) : N.w401430 ≠ 0 := by
  obtain ⟨u, hu⟩ := h
  exact fun h0 => hu ((N.w632123 u).symm.trans (congrFun h0 _))

def val (φ : w315049 V) (o : V) (w : N.X → ℝ) : ℝ := φ.w167355 N.w401430 fun v a => if v = o then w a else 0

variable {N} {N' : v394223 V} (φ : w315049 V) (o : V)

theorem w255996 (h0 : ∃ u, N.c u ≠ 0) {w w' : N.X → ℝ} {c : ℝ}
    (h : ∀ u, w (N.l u o) ≤ w' (N.l u o) + c) :
    N.val φ o w ≤ N.val φ o w' + c := by
  refine φ.w857242 (w989443 h0) fun x hx => ?_
  obtain ⟨u, rfl⟩ := w682687 hx
  simpa using h u

private theorem w784170 {e : N'.U → N.U}
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v) :
    Function.Injective e :=
  fun u u' h => N'.inj (funext fun v => hl u u' v (by rw [h]))

theorem v570682 (e : N'.U → N.U) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk : ∀ u, (∀ v, ∃ u', N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) ≤ w (N.l (e u) o)) :
    N'.val φ o w' ≤ N.val φ o w := by
  classical
  have he := w784170 hl
  have key : ∀ x u, (∀ v, ∃ u', N'.l u' v = x v ∧ N.l (e u') v = N.l u v) ↔
      ∃ u', e u' = u ∧ x = N'.l u' := by
    refine fun x u => ⟨fun h => ?_, fun ⟨u', hu, hx⟩ v => ⟨u', by rw [hx], by rw [hu]⟩⟩
    obtain ⟨u', rfl⟩ := hk u fun v => (h v).imp fun _ h => h.2
    refine ⟨u', rfl, funext fun v => ?_⟩
    obtain ⟨u'', h1, h2⟩ := h v
    rw [← h1]
    exact hl _ _ v h2
  refine φ.w017735 (fun v a b => if ∃ u, N'.l u v = a ∧ N.l (e u) v = b then 1 else 0)
    (fun x => ?_) (w989443 h0) fun x z hz hA => ?_
  · have hp : ∀ u, (∏ v, ((if ∃ u', N'.l u' v = x v ∧ N.l (e u') v = N.l u v then 1 else 0 : ℤ)
        : ℚ)) = if ∃ u', e u' = u ∧ x = N'.l u' then 1 else 0 := fun u => by
      push_cast
      rw [Fintype.prod_boole]
      exact w229764 (key x u)
    simp only [w488702, w401430, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true, hp]
    refine Fintype.sum_of_injective e he _ _
      (fun u hu => by rw [ite_eq_right fun ⟨u', h1, _⟩ => hu ⟨u', h1⟩, zero_mul]) fun u' => ?_
    by_cases hx : x = N'.l u' <;> simp [hx, he.eq_iff, hc]
  · obtain ⟨u, rfl⟩ := w682687 hz
    obtain ⟨u', rfl, rfl⟩ := (key x u).1 fun v => (ite_ne_right_iff.1 (hA v)).1
    simpa using hw u'

theorem v994837 (e : N'.U → N.U) (hs : Function.Surjective e) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) :
    N'.val φ o w' = N.val φ o w := by
  have he := w784170 fun u u' v => (hl u u' v).1
  have hi := Function.surjInv_eq hs
  refine le_antisymm (v570682 φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0
    fun u => (hw u).le) (v570682 φ o (Function.surjInv hs) (fun u => by rw [← hc, hi])
    (fun u u' v h => ?_) (fun u _ => ⟨e u, he (hi _)⟩) ?_ fun u => le_of_eq (by rw [hw, hi]))
  · rw [← hi u, ← hi u']
    exact (hl _ _ v).2 h
  · obtain ⟨u, hu⟩ := h0
    exact ⟨e u, by rwa [hc]⟩

theorem w295535 (e : N'.U → N.U) (hs : ∀ u ∉ Set.range e, N.c u = 0)
    (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) :
    N'.val φ o w' = N.val φ o w := by
  have he := w784170 fun u u' v => (hl u u' v).1
  let N₀ : v394223 V := { U := N'.U, X := N.X, c := N'.c, l := N.l ∘ e, inj := N.inj.comp he }
  have ht : N₀.w401430 = N.w401430 := funext fun z => by
    unfold w401430
    exact Fintype.sum_of_injective e he _ _ (fun u hu => by simp [hs u hu])
      fun u => by simp [N₀, hc]
  rw [v994837 φ o (N := N₀) (N' := N') id Function.surjective_id (fun _ => rfl) hl h0 hw]
  exact congrArg (fun T => φ.w167355 T _) ht

section cat
variable {M : Type} [Fintype M] [DecidableEq M] (N) (b : N.X → Bool) {o} {S : Finset V}
  (ho : o ∈ S) (m₀ : M)

include ho in
theorem w037591 : Function.Injective fun (p : {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀})
    (v : V) => (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀) := by
  intro p q h
  have h' := fun v => Prod.ext_iff.1 (congrFun h v)
  exact Subtype.ext (Prod.ext (N.inj (funext fun v => (h' v).1)) (by simpa [ho] using (h' o).2))

def cat : v394223 V where
  U := {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}
  X := N.X × M
  c p := N.c p.1.1
  l p v := (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀)
  inj := N.w037591 b ho m₀

variable {N b} (hb : ∀ u v, b (N.l u v) = b (N.l u o))

private theorem w613006 (p : (N.cat b ho m₀).U) :
    w921824 (fun _ => b) o S m₀ N.w401430 ((N.cat b ho m₀).l p) = N.c p.1.1 := by
  obtain ⟨⟨u, m⟩, hp⟩ := p
  dsimp only at hp
  simp only [w921824, cat, w632123]
  split_ifs with h1 h2
  · rw [w472680, ite_eq_left fun a ha c hc => by simp [ha, hc], mul_one]
  · rw [mul_one]
  · exact absurd (fun v => by simp [hp.resolve_left h1]) h2

include hb in
private theorem w133516 (x : V → N.X × M) (hx : ∀ v, v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).w401430 x = w921824 (fun _ => b) o S m₀ N.w401430 x := by
  by_cases hc : ∃ p, x = (N.cat b ho m₀).l p
  · obtain ⟨p, rfl⟩ := hc
    rw [w632123, w613006]
    rfl
  have h1 : (N.cat b ho m₀).w401430 x = 0 := by_contra fun h => hc (w682687 h)
  rw [h1, eq_comm]
  by_contra hm
  apply hc
  simp only [w921824] at hm
  obtain ⟨u, hu⟩ := w682687 (left_ne_zero_of_mul hm)
  have h2 := right_ne_zero_of_mul hm
  have hxv : ∀ v, (x v).1 = N.l u v := fun v => congrFun hu v
  split_ifs at h2 with w055743 hm0
  · refine ⟨⟨(u, (x o).2), Or.inl (by rw [← hxv]; exact w055743)⟩,
      funext fun v => Prod.ext (hxv v) ?_⟩
    unfold w472680 at h2
    by_cases w573381 : v ∈ S
    · simpa [cat, w573381] using (w652092 h2) v w573381 o ho
    · simpa [cat, w573381] using hx v w573381 (by rw [hxv v, hb u v, ← hxv o]; exact w055743)
  · exact ⟨⟨(u, m₀), Or.inr rfl⟩, funext fun v => Prod.ext (hxv v) (by simp [cat, hm0 v])⟩
  · exact absurd rfl h2

include hb in
theorem w370080 (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a + if b a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have hT := w989443 h0
  obtain ⟨u₀, w407711⟩ := h0
  have e1 : (N.cat b ho m₀).val φ o (fun a => w a.1) =
      φ.w167355 (w921824 (fun _ => b) o S m₀ N.w401430) fun v a => if v = o then w a.1 else 0 := by
    refine le_antisymm (w388997 φ (fun _ a => a) (fun v a => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => w133516 ho m₀ hb x hx) (fun x hx => by_contra fun h => hx ?_)
      (w989443 ⟨⟨(u₀, m₀), Or.inr rfl⟩, w407711⟩) fun _ _ => le_rfl)
      (φ.w471691 (fun v a => (a.1, if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
        (w630459 hT) fun _ _ => le_rfl)
    · obtain ⟨p, rfl⟩ := w682687 h
      intro v w573381 _
      simp [cat, w573381]
    rw [w133516 ho m₀ hb _ fun v w573381 hbv => by simp_all]
    simp only [w921824]
    by_cases h : N.w401430 (fun v => (x v).1) = 0
    · simp [h]
    obtain ⟨u, hu⟩ := w682687 h
    have hbx : ∀ v, b (x v).1 = b (x o).1 := fun v => by rw [congrFun hu v, congrFun hu o, hb]
    cases hbo : b (x o).1
    · simp [fun v => (hbx v).trans hbo]
    · simp (config := {contextual := true}) [hbo, w472680]
  refine e1.trans ((w210882 φ hT (b := fun _ => b) (S := S) (m₀ := m₀)
    (fun x hx v => by obtain ⟨u, rfl⟩ := w682687 hx; exact hb u v)
    fun v a => if v = o then w a else 0).trans ?_)
  exact congrArg (φ.w167355 N.w401430)
    (funext fun v => funext fun a => by by_cases w573381 : v = o <;> simp [w573381])

end cat
end v394223
end w357961.v174784.w114273
