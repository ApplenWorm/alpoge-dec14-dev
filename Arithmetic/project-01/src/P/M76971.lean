module

public import P.M92157

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w190916
open w930260
variable {a b : w930260}

theorem w563105 {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (F : Flat) (o : V) {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → v297605)
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (h : w119258 A e S T) (h0 : S ≠ 0) (hT : T ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} {c : ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v) + c) :
    (w819932 F.tov412880 y).w167355 S ws ≤ (w819932 F.tov412880 y).w167355 T wt + c := by
  have hsum (z : ∀ v, Y v) : ∑ v, (wt v (z v) + if v = o then c else 0) = ∑ v, wt v (z v) + c := by
    simp [sum_add_distrib]
  refine (w394896 F.tov412880 y A e h h0 (wt := fun v a => wt v a + if v = o then c else 0)
    fun x z hz hA => ?_).trans ((w819932 F.tov412880 y).w857242 hT fun z _ => (hsum z).le)
  rw [hsum]
  exact hw x z hz hA

section w488009
variable {K V V' : Type} {X : V → Type} {X' : V' → Type} {y : V → v297605} {y' : V' → v297605} (S : v324924 K X X' y y')

open Classical in
def v513519 [Zero K] [One K] (x₀ : ∀ v, X' v) (o : Option S.Z) (α : ∀ v, X v) (β : ∀ v, X' v) : K :=
  if ∀ v, some (S.p' v) ≠ o → β v = x₀ v then o.elim 1 fun z => S.A z α β else 0

open Classical in
def w946033 (x₀ x' : ∀ v, X' v) (o : Option S.Z) (v : V') : X' v := if some (S.p' v) = o then x' v else x₀ v

theorem w560778 (x₀ x' : ∀ v, X' v) (v : V') : w946033 S x₀ x' (some (S.p' v)) v = x' v := ite_eq_left rfl

theorem w374663 [Zero K] [One K] {x₀ : ∀ v, X' v} {ζ : Option S.Z → ∀ v, X v} {η : Option S.Z → ∀ v, X' v}
    (h : ∀ o, v513519 S x₀ o (ζ o) (η o) ≠ 0) : η = w946033 S x₀ fun v => η (some (S.p' v)) v := by
  classical
  funext o v
  unfold w946033
  split_ifs with w573381
  · rw [← w573381]
  · exact (ite_ne_right_iff.1 (h o)).1 v w573381

theorem w079204 [Zero K] [One K] (x₀ x' : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v) (o : Option S.Z) :
    v513519 S x₀ o (ζ o) (w946033 S x₀ x' o) = o.elim 1 fun z => S.A z (fun v => ζ (some (S.p v)) v) x' := by
  have h : ∀ v, some (S.p' v) ≠ o → w946033 S x₀ x' o v = x₀ v := fun v w573381 => ite_eq_right w573381
  rw [v513519, ite_eq_left h]
  rcases o with _ | z
  · rfl
  · exact S.loc z _ _ _ _ (fun v w573381 => by rw [w573381]) fun v w573381 => by rw [← w573381, w560778]

theorem w218702 [CommSemiring K] [Fintype V'] [DecidableEq V'] [DecidableEq S.Z] [∀ v, Fintype (X' v)]
    (x₀ : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v) (t : (∀ v, X' v) → K) :
    ∑ η : Option S.Z → ∀ v, X' v, (∏ o, v513519 S x₀ o (ζ o) (η o)) * t (fun v => η (some (S.p' v)) v) =
      ∑ x', (∏ z, S.A z (fun v => ζ (some (S.p v)) v) x') * t x' := by
  refine (Fintype.sum_of_injective (w946033 S x₀) (fun x₁ x₂ h => funext fun v => ?_) _ _ (fun η hη => ?_)
    fun x' => ?_).symm
  · rw [← w560778 S x₀ x₁, h, w560778]
  · obtain ⟨o, ho⟩ := not_forall.1 fun h => hη ⟨_, (w374663 S (ζ := ζ) h).symm⟩
    rw [prod_eq_zero (mem_univ o) (not_not.1 ho), zero_mul]
  · simp only [w079204, w560778, Fintype.prod_option, Option.elim, one_mul]
end w488009

theorem w943908.v915263 (h : a.w943908 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  obtain ⟨S, e, hT, -⟩ := h
  intro hb
  refine h0 (funext fun x => ?_)
  simpa [hb] using (hT x e le_rfl).symm

theorem w943908.w015842 (F : Flat) (h : a.w943908 b) (h0 : a.T ≠ 0) : a.w830936 F ≤ b.w830936 F := by
  classical
  have hb := w943908.v915263 h h0
  obtain ⟨S, e, hT, hw⟩ := h
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hb
  let y : Option S.Z → v297605 := fun o => o.elim 0 S.place
  have ha' := w059605 F.tov412880 (fun v => some (S.p v)) h0 y a.wt
  have hb' := w059605 F.tov412880 (fun v => some (S.p' v)) hb y b.wt
  rw [show (y ∘ fun v => some (S.p v)) = a.y from funext fun v => (S.hp v).symm] at ha'
  rw [show (y ∘ fun v => some (S.p' v)) = b.y from funext fun v => (S.hp' v).symm] at hb'
  have w423081 {V : Type} [Fintype V] {X : V → Type} (p : V → Option S.Z) (w : ∀ v, X v → ℝ)
      (ζ : Option S.Z → ∀ v, X v) : ∑ o, ∑ v with p v = o, w v (ζ o v) = ∑ v, w v (ζ (p v) v) := by
    rw [← sum_fiberwise univ p]
    exact sum_congr rfl fun o _ => sum_congr rfl fun v w573381 => by rw [(mem_filter.1 w573381).2]
  have key := w563105 F none y (v513519 S x₀) e
    (S := push (fun v => some (S.p v)) a.T) (T := push (fun v => some (S.p' v)) b.T)
    (fun ζ i hi => by
      have := hT (fun v => ζ (some (S.p v)) v) i hi
      rw [← w218702 S x₀ ζ fun x' => Polynomial.C (b.T x')] at this
      exact this)
    (w081962 h0 _) (w081962 hb _)
    (ws := fun o α => ∑ v with some (S.p v) = o, a.wt v (α v))
    (wt := fun o β => ∑ v with some (S.p' v) = o, b.wt v (β v)) (c := b.w579066 - a.w579066) fun ζ η hη hA => by
      have := hw (fun v => ζ (some (S.p v)) v) _ hη fun z => by
        have hz := hA (some z)
        rw [w374663 S hA, w079204] at hz
        exact hz
      rw [w423081, w423081]
      unfold v764731 at this
      linarith
  rw [ha', hb'] at key
  unfold w830936
  linarith

theorem v155653.v957260 (h : a.v155653 b) : a.w943908 b := by
  obtain ⟨S, hT, hw⟩ := h
  refine ⟨{ S with
    A := fun z x x' => Polynomial.C (S.A z x x')
    loc := fun z _ _ _ _ h h' => congrArg _ (S.loc z _ _ _ _ h h') }, 0, fun x i hi => ?_,
    fun x x' hx' hA => hw x x' hx' fun z hz => hA z (by simp [hz])⟩
  obtain rfl := Nat.le_zero.1 hi
  simp only [← map_prod, ← map_mul, ← map_sum, Polynomial.coeff_C_zero, hT x, ite_true]

theorem w671985.v915263 (h : a.w671985 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ h ih => exact w943908.v915263 (v155653.v957260 h) ih

theorem w671985.w015842 (F : Flat) (h : a.w671985 b) (h0 : a.T ≠ 0) : a.w830936 F ≤ b.w830936 F := by
  induction h with
  | refl => exact le_rfl
  | tail h₁ h ih => exact ih.trans (w943908.w015842 F (v155653.v957260 h) (w671985.v915263 h₁ h0))

theorem v155653.w015842 (F : Flat) (h : a.v155653 b) (h0 : a.T ≠ 0) : a.w830936 F ≤ b.w830936 F := w943908.w015842 F (v155653.v957260 h) h0

theorem v155653.v915263 (h : a.v155653 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := w943908.v915263 (v155653.v957260 h) h0

theorem v155653.w416153 (S : v324924 Prop a.X b.X a.y b.y)
    (hT : ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x') → a.T x = b.T x' ∧ a.v764731 x ≤ b.v764731 x')
    (huniq : ∀ x x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → (∀ z, S.A z x x₁) → (∀ z, S.A z x x₂) → x₁ = x₂)
    (hex : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x') : a.v155653 b := by
  classical
  refine ⟨{ S with
    A := fun z x x' => if S.A z x x' then 1 else 0
    loc := fun z _ _ _ _ h h' => by rw [S.loc z _ _ _ _ h h'] }, fun x => ?_,
    fun x x' hx' hA => (hT x x' hx' fun z => (ite_ne_right_iff.1 (hA z)).1).2⟩
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  by_cases h : ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x'
  · obtain ⟨x', hx', hA⟩ := h
    rw [sum_eq_single x' (fun x₂ _ w713276 => ?_) (by simp), ite_eq_left hA, (hT x x' hx' hA).1]
    by_contra h2
    obtain ⟨h3, h4⟩ := ite_ne_right_iff.1 h2
    exact w713276 (huniq x _ _ h4 hx' h3 hA)
  · rw [not_not.1 fun hx => h (hex x hx)]
    exact (sum_eq_zero fun x' _ => not_not.1 fun h2 =>
      h ⟨x', (ite_ne_right_iff.1 h2).2, (ite_ne_right_iff.1 h2).1⟩).symm

theorem v155653.w071958 (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.v764731 z ≤ b.v764731 fun v => r v (z (h v))) : a.v155653 b := by
  classical
  have hA (x : ∀ v, a.X v) (x' : ∀ v, b.X v) :
      ∏ u, (f u (x u) * if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0) =
        if x' = fun v => r v (x (h v)) then ∏ u, f u (x u) else 0 := by
    rw [prod_mul_distrib, Fintype.prod_boole, mul_ite, mul_one, mul_zero]
    exact if_congr ⟨fun H => funext fun v => H _ v rfl, fun H _ v _ => congrFun H v⟩ rfl rfl
  refine ⟨⟨a.V, a.y, id, h, fun _ => rfl, hy,
    fun u x x' => f u (x u) * if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0,
    fun u x₁ x₂ x₁' x₂' h₁ h₂ => ?_⟩, fun x => ?_, fun x x' hx' w713276 => ?_⟩
  · rw [h₁ u rfl]
    congr 1
    exact if_congr (forall₂_congr fun v w573381 => by rw [h₂ v w573381, h₁ _ w573381]) rfl rfl
  · simp only [hA, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hT x]
  · obtain ⟨rfl, h2⟩ := ite_ne_right_iff.1 (hA x x' ▸ prod_ne_zero_iff.2 fun u _ => w713276 u)
    exact hw x (hT x ▸ mul_ne_zero h2 hx')

theorem v155653.w932081 (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (p : ∀ v, a.X v → Prop)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, (∀ v, p v (z v)) → a.T z = b.T fun v => r v (z (h v)))
    (h0 : ∀ z, a.T z ≠ 0 → ∀ v, p v (z v))
    (hw : ∀ z, a.T z ≠ 0 → a.v764731 z ≤ b.v764731 fun v => r v (z (h v))) : a.v155653 b := by
  classical
  refine v155653.w071958 h hy (fun v x => if p v x then 1 else 0) r (fun z => ?_) hw
  rw [Fintype.prod_boole]
  split_ifs with hz
  · rw [one_mul, hT z hz]
  · rw [zero_mul]
    exact not_not.1 fun hx => hz (h0 z hx)

theorem w974871 (a b : w930260) (z : ∀ v, (a.mul b).X v) :
    (a.mul b).v764731 z = a.v764731 (fun v => z (.inl v)) + b.v764731 fun v => z (.inr v) := by
  have : (a.mul b).v764731 z = ∑ v : a.V ⊕ b.V, (a.mul b).wt v (z v) + (a.w579066 + b.w579066) := rfl
  rw [this, Fintype.sum_sum_type]
  simp only [v764731, mul]
  ring

end w357961.v174784.w190916
