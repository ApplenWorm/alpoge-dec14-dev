module
public import P.M90789
public import P.M66120
public import P.M43883
public import P.M47207
public import P.M81169
public import P.M41576
public import P.M09649
public import P.M68863
public import P.M49789
public import P.M08107

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w207951
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w191077

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W) {n : ℕ}


theorem w973411 {e f : w131897 → ZMod p} (he : w369767 (v908891 e f)) {κ : ZMod p} (hκ : κ ≠ 0) {β : ℝ → ℝ≥0}
    (hβ : w485894 p β) :
    D.w173384 β e ⊞₂ D.w173384 β f = D.w173384 β (fun ω => e ω + κ * f ω) ⊞₂ D.w173384 β f ∧
      D.w173384 β e ⊞₂ D.w173384 β (fun ω => e ω + κ * f ω) = D.w173384 β e ⊞₂ D.w173384 β f := by
  obtain ⟨B, -, hF⟩ := w883580.Cone.w705627.w740408 D he
  have w660186 : ∀ s : OnePoint (ZMod p), w509259 p 2 (w924615 s) := by
    intro s l hl
    rw [Finset.mem_range]
    by_contra w667311
    have h0 : (0 : ℕ) ≠ l := by omega
    have h1 : (1 : ℕ) ≠ l := by omega
    apply Finsupp.mem_support_iff.1 hl
    induction s using OnePoint.rec with
    | infty => simp [w924615, w357961.w080701.e, h1]
    | coe s => simp [w924615, w357961.w080701.e, h0, h1]
  have w745081 : ∀ s, w714229.v957874 B β s =
      D.w173384 β (fun ω => ∑ α : Fin 2, (w924615 s) α * (![e, f] : Fin 2 → w131897 → ZMod p) α ω) :=
    fun s => hF β (w924615 s) hβ (w888454 s) (w660186 s)
  have w702372 : w714229.v957874 B β ((0 : ZMod p) : OnePoint (ZMod p)) = D.w173384 β e := by
    rw [w745081]; congr 1; funext ω; simp [w924615, w357961.w080701.e, Fin.sum_univ_two]
  have w079753 : w714229.v957874 B β (κ : OnePoint (ZMod p)) = D.w173384 β (fun ω => e ω + κ * f ω) := by
    rw [w745081]; congr 1; funext ω; simp [w924615, w357961.w080701.e, Fin.sum_univ_two]
  have w412565 : w714229.v957874 B β OnePoint.infty = D.w173384 β f := by
    rw [w745081]; congr 1; funext ω; simp [w924615, w357961.w080701.e, Fin.sum_univ_two]
  have n0 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have w748021 : (κ : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have w897313 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (κ : OnePoint (ZMod p)) := by
    rw [Ne, OnePoint.coe_eq_coe]; exact fun h => hκ h.symm
  have v1 := (w714229.w893107 B hβ n0).1
  have v2 := (w714229.w893107 B hβ w748021).1
  have v3 := (w714229.w893107 B hβ w897313).1
  rw [w702372, w412565] at v1
  rw [w079753, w412565] at v2
  rw [w702372, w079753] at v3
  exact ⟨v1.symm.trans v2, v3.symm.trans v1⟩

section Sums

variable {K : Set W.M.F} {u v : ℕ → w131897 → ZMod p}

omit [W.IsDense] in
theorem v918222 (hK : w062227 K) (hm : ∀ i < n, ∀ γ, w485894 p γ → D.w173384 γ (u i) ∈ K) {β : ℕ → ℝ → ℝ≥0}
    (hβ : ∀ i, w485894 p (β i)) : (w381257 (Finset.range n) fun i => D.w173384 (β i) (u i)) ∈ K :=
  (w368836.w734597 hK).w381257 fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i)

theorem v263154 (hK : w062227 K) (hm : ∀ i < n, ∀ γ, w485894 p γ → D.w173384 γ (u i) ∈ K)
    (hu : ∀ i < n, w369767 (u i)) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, w485894 p (β i)) (hβ' : ∀ i, w485894 p (β' i)) :
    (w381257 (Finset.range n) fun i => D.w173384 (β i + β' i) (u i)) =
      (w381257 (Finset.range n) fun i => D.w173384 (β i) (u i)) ⊞₂ w381257 (Finset.range n) fun i => D.w173384 (β' i) (u i) := by
  rw [← w368836.w761187 hK (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))
    (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ' i))]
  exact w368836.w660159 fun i hi => D.add (hβ i) (hβ' i) (hu i (Finset.mem_range.1 hi))

omit [W.IsDense] in
theorem w457654 (hK : w062227 K) (hm : ∀ i < n, ∀ γ, w485894 p γ → D.w173384 γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, w485894 p γ → D.w173384 γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, w485894 p (β i))
    (hβ' : ∀ i, w485894 p (β' i)) :
    (w381257 (Finset.range n) fun i => D.w173384 (β i) (u i) ⊞₂ D.w173384 (β' i) (v i)) =
      (w381257 (Finset.range n) fun i => D.w173384 (β i) (u i)) ⊞₂ w381257 (Finset.range n) fun i => D.w173384 (β' i) (v i) :=
  w368836.w761187 hK (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))
    (fun i hi => hm' i (Finset.mem_range.1 hi) _ (hβ' i))

omit [W.IsDense] in
theorem w031633 (hK : w062227 K) (hm : ∀ i < n, ∀ γ, w485894 p γ → D.w173384 γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, w485894 p γ → D.w173384 γ (v i) ∈ K) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, w485894 p (β i))
    (hβ' : ∀ i, w485894 p (β' i)) :
    w530770 (w381257 (Finset.range n) fun i => D.w173384 (β i) (u i)) (w381257 (Finset.range n) fun j => D.w173384 (β' j) (v j)) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, w530770 (D.w173384 (β' j) (v j)) (D.w173384 (β i) (u i)) := by
  rw [w368836.w862793 hK (v918222 D hK hm hβ) (fun j hj => hm' j (Finset.mem_range.1 hj) _ (hβ' j))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [w044525, w368836.w862793 hK (hm' j (Finset.mem_range.1 hj) _ (hβ' j))
    (fun i hi => hm i (Finset.mem_range.1 hi) _ (hβ i))]

theorem w635090 (hK : w062227 K) (hm : ∀ i < n, ∀ γ, w485894 p γ → D.w173384 γ (u i) ∈ K)
    (hu : ∀ i < n, w369767 (u i)) (hind : ∀ i < n, ∀ j < n, i ≠ j → Indep (u i) (u j)) {β β' : ℕ → ℝ → ℝ≥0}
    (hβ : ∀ i, w485894 p (β i)) (hβ' : ∀ i, w485894 p (β' i)) :
    w530770 (w381257 (Finset.range n) fun i => D.w173384 (β i) (u i)) (w381257 (Finset.range n) fun j => D.w173384 (β' j) (u j)) =
      ∑ i ∈ Finset.range n, ∫ μ, (β i μ * β' i μ : ℝ) ∂D.m := by
  rw [w031633 D hK hm hm hβ hβ']
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [Finset.sum_eq_single j]
  · rw [D.w360990 (hβ' j) (hβ j) (hu j hj')]
    congr 1; funext μ; ring
  · intro i hi hij
    exact w145035 (hind j hj' i (Finset.mem_range.1 hi) (Ne.symm hij)) ((D.w228972 (hβ' j)).w252960 _ (hu j hj'))
      ((D.w228972 (hβ' j)).eqv.v062926 (hu j hj')) ((D.w228972 (hβ i)).eqv.v062926 (hu i (Finset.mem_range.1 hi)))
  · intro h; exact absurd hj h

theorem w989998 (hK : w062227 K) (hm : ∀ i < n, ∀ γ, w485894 p γ → D.w173384 γ (u i) ∈ K)
    (hm' : ∀ i < n, ∀ γ, w485894 p γ → D.w173384 γ (v i) ∈ K) (hu : ∀ i < n, w369767 (u i)) (w573381 : ∀ i < n, w369767 (v i))
    (hind : ∀ i < n, ∀ j < n, Indep (v j) (u i)) {β β' : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, w485894 p (β i))
    (hβ' : ∀ i, w485894 p (β' i)) :
    w530770 (w381257 (Finset.range n) fun i => D.w173384 (β i) (u i)) (w381257 (Finset.range n) fun j => D.w173384 (β' j) (v j)) =
      0 := by
  rw [w031633 D hK hm hm' hβ hβ']
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
  have hj' := Finset.mem_range.1 hj
  have hi' := Finset.mem_range.1 hi
  exact w145035 (hind i hi' j hj') ((D.w228972 (hβ' j)).w252960 _ (w573381 j hj')) ((D.w228972 (hβ' j)).eqv.v062926 (w573381 j hj'))
    ((D.w228972 (hβ i)).eqv.v062926 (hu i hi'))

end Sums

theorem w613085 {E₁ V : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ V)) {b k : ZMod p} (hb : b ≠ 0)
    (hk : k ≠ 0) {α γ : ℕ → ℝ → ℝ≥0} (hα : ∀ i, w485894 p (α i)) (hγ : ∀ i, w485894 p (γ i)) :
    dist (w381257 (Finset.range n) (fun i => D.w173384 (α i) (w117678 p i ∘ E₁)) ⊞₂
          w381257 (Finset.range n) fun i => D.w173384 (γ i) (w117678 p i ∘ V))
        (w381257 (Finset.range n) (fun i => D.w173384 (α i) fun ω => b * w117678 p i (E₁ ω) + k * w117678 p i (V ω)) ⊞₂
          w381257 (Finset.range n) fun i => D.w173384 (γ i) (w117678 p i ∘ V)) ^ 2 =
      ∑ i ∈ Finset.range n, 2 * ∫ μ, ((α i μ - γ i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m := by
  classical
  set κ : ZMod p := b⁻¹ * k with w958848
  have hκ : κ ≠ 0 := mul_ne_zero (inv_ne_zero hb) hk
  set Φ : Fin 2 × Fin n → w131897 → ZMod p := fun a => w117678 p a.2 ∘ ![E₁, V] a.1 with w469143
  have hΦ : w369767 fun ω a => Φ a ω := w369767.w993734 hE
  set Ψ₁ : Fin 2 × Fin n → w131897 → ZMod p := fun a ω =>
    if a.1 = 0 then w117678 p a.2 (E₁ ω) + κ * w117678 p a.2 (V ω) else w117678 p a.2 (V ω) with w138608
  set Ψ₂ : Fin 2 × Fin n → w131897 → ZMod p := fun a ω =>
    if a.1 = 0 then w117678 p a.2 (E₁ ω) else w117678 p a.2 (E₁ ω) + κ * w117678 p a.2 (V ω) with w520619
  have w543952 : ∀ ω ω', (fun a => Φ a ω) = (fun a => Φ a ω') ↔
      ∀ i : Fin n, w117678 p i (E₁ ω) = w117678 p i (E₁ ω') ∧ w117678 p i (V ω) = w117678 p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      exact ⟨by simpa [Φ] using congrFun h (0, i), by simpa [Φ] using congrFun h (1, i)⟩
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simpa [Φ] using (h i).1
      · simpa [Φ] using (h i).2
  have w949933 : ∀ ω ω', (fun a => Ψ₁ a ω) = (fun a => Ψ₁ a ω') ↔
      ∀ i : Fin n, w117678 p i (E₁ ω) = w117678 p i (E₁ ω') ∧ w117678 p i (V ω) = w117678 p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      have h0 : w117678 p i (E₁ ω) + κ * w117678 p i (V ω) = w117678 p i (E₁ ω') + κ * w117678 p i (V ω') := by
        simpa [Ψ₁] using congrFun h (0, i)
      have h1 : w117678 p i (V ω) = w117678 p i (V ω') := by simpa [Ψ₁] using congrFun h (1, i)
      refine ⟨?_, h1⟩
      rw [h1] at h0
      exact add_right_cancel h0
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simp [Ψ₁, (h i).1, (h i).2]
      · simpa [Ψ₁] using (h i).2
  have w735795 : ∀ ω ω', (fun a => Ψ₂ a ω) = (fun a => Ψ₂ a ω') ↔
      ∀ i : Fin n, w117678 p i (E₁ ω) = w117678 p i (E₁ ω') ∧ w117678 p i (V ω) = w117678 p i (V ω') := by
    intro ω ω'
    constructor
    · intro h i
      have h0 : w117678 p i (E₁ ω) = w117678 p i (E₁ ω') := by simpa [Ψ₂] using congrFun h (0, i)
      have h1 : w117678 p i (E₁ ω) + κ * w117678 p i (V ω) = w117678 p i (E₁ ω') + κ * w117678 p i (V ω') := by
        simpa [Ψ₂] using congrFun h (1, i)
      refine ⟨h0, ?_⟩
      rw [h0] at h1
      exact mul_left_cancel₀ hκ (add_left_cancel h1)
    · intro h
      funext a
      obtain ⟨c, i⟩ := a
      fin_cases c
      · simpa [Ψ₂] using (h i).1
      · simp [Ψ₂, (h i).1, (h i).2]
  have w857824 : w369767 fun ω a => Ψ₁ a ω := w369767.w461396 hΦ fun ω ω' => by rw [w543952, w949933]
  have w907248 : w369767 fun ω a => Ψ₂ a ω := w369767.w461396 hΦ fun ω ω' => by rw [w543952, w735795]
  set e : ℕ → w131897 → ZMod p := fun i => w117678 p i ∘ E₁ with hed
  set f : ℕ → w131897 → ZMod p := fun i => w117678 p i ∘ V with hfd
  set g : ℕ → w131897 → ZMod p := fun i ω => e i ω + κ * f i ω with hgd
  have w138055 : ∀ i (hi : i < n), Φ (0, ⟨i, hi⟩) = e i := fun i hi => by funext ω; simp [Φ, e]
  have w279737 : ∀ i (hi : i < n), Φ (1, ⟨i, hi⟩) = f i := fun i hi => by funext ω; simp [Φ, f]
  have w379273 : ∀ i (hi : i < n), Ψ₁ (0, ⟨i, hi⟩) = g i := fun i hi => by funext ω; simp [Ψ₁, g, e, f]
  have w112439 : ∀ i (hi : i < n), Ψ₁ (1, ⟨i, hi⟩) = f i := fun i hi => by funext ω; simp [Ψ₁, f]
  have w752834 : ∀ i (hi : i < n), Ψ₂ (0, ⟨i, hi⟩) = e i := fun i hi => by funext ω; simp [Ψ₂, e]
  have w778084 : ∀ i (hi : i < n), Ψ₂ (1, ⟨i, hi⟩) = g i := fun i hi => by funext ω; simp [Ψ₂, g, e, f]
  have w198004 : ∀ i < n, w369767 (e i) := fun i hi => by simpa [w138055 i hi] using w369767.v122109 hΦ (0, ⟨i, hi⟩)
  have w145921 : ∀ i < n, w369767 (f i) := fun i hi => by simpa [w279737 i hi] using w369767.v122109 hΦ (1, ⟨i, hi⟩)
  have w924294 : ∀ i < n, w369767 (g i) := fun i hi => by simpa [w379273 i hi] using w369767.v122109 w857824 (0, ⟨i, hi⟩)
  have w318880 : ∀ i < n, w369767 (v908891 (e i) (f i)) := fun i hi => by
    simpa [w138055 i hi, w279737 i hi] using w188164.w644385 hΦ (a := (0, ⟨i, hi⟩)) (b := (1, ⟨i, hi⟩)) (by simp)
  have w996835 : ∀ i < n, ∀ j < n, i ≠ j → Indep (e i) (e j) := fun i hi j hj hij => by
    simpa [w138055 i hi, w138055 j hj] using
      (w188164.w644385 hΦ (a := (0, ⟨i, hi⟩)) (b := (0, ⟨j, hj⟩)) (by simp [hij])).v255836
  have w684240 : ∀ i < n, ∀ j < n, i ≠ j → Indep (f i) (f j) := fun i hi j hj hij => by
    simpa [w279737 i hi, w279737 j hj] using
      (w188164.w644385 hΦ (a := (1, ⟨i, hi⟩)) (b := (1, ⟨j, hj⟩)) (by simp [hij])).v255836
  have w355584 : ∀ i < n, ∀ j < n, i ≠ j → Indep (g i) (g j) := fun i hi j hj hij => by
    simpa [w379273 i hi, w379273 j hj] using
      (w188164.w644385 w857824 (a := (0, ⟨i, hi⟩)) (b := (0, ⟨j, hj⟩)) (by simp [hij])).v255836
  have w770856 : ∀ i < n, ∀ j < n, Indep (f j) (e i) := fun i hi j hj => by
    simpa [w138055 i hi, w279737 j hj] using
      (w188164.w644385 hΦ (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).v255836
  have w735484 : ∀ i < n, ∀ j < n, Indep (e j) (f i) := fun i hi j hj => by
    simpa [w138055 j hj, w279737 i hi] using
      (w188164.w644385 hΦ (a := (0, ⟨j, hj⟩)) (b := (1, ⟨i, hi⟩)) (by simp)).v255836
  have w370978 : ∀ i < n, ∀ j < n, Indep (f j) (g i) := fun i hi j hj => by
    simpa [w379273 i hi, w112439 j hj] using
      (w188164.w644385 w857824 (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).v255836
  have w946278 : ∀ i < n, ∀ j < n, Indep (g j) (f i) := fun i hi j hj => by
    simpa [w379273 j hj, w112439 i hi] using
      (w188164.w644385 w857824 (a := (0, ⟨j, hj⟩)) (b := (1, ⟨i, hi⟩)) (by simp)).v255836
  have w775822 : ∀ i < n, ∀ j < n, Indep (g j) (e i) := fun i hi j hj => by
    simpa [w752834 i hi, w778084 j hj] using
      (w188164.w644385 w907248 (a := (1, ⟨j, hj⟩)) (b := (0, ⟨i, hi⟩)) (by simp)).v255836
  obtain ⟨K₁, hK₁, hm₁, -, -⟩ := D.flat hΦ
  obtain ⟨K₂, hK₂, hm₂, -, -⟩ := D.flat w857824
  obtain ⟨K₃, hK₃, w881370, -, -⟩ := D.flat w907248
  have w270508 : ∀ i < n, ∀ β, w485894 p β → D.w173384 β (e i) ∈ K₁ := fun i hi β hβ => by
    simpa [w138055 i hi] using hm₁ β (0, ⟨i, hi⟩) hβ
  have w820314 : ∀ i < n, ∀ β, w485894 p β → D.w173384 β (f i) ∈ K₁ := fun i hi β hβ => by
    simpa [w279737 i hi] using hm₁ β (1, ⟨i, hi⟩) hβ
  have w888520 : ∀ i < n, ∀ β, w485894 p β → D.w173384 β (g i) ∈ K₂ := fun i hi β hβ => by
    simpa [w379273 i hi] using hm₂ β (0, ⟨i, hi⟩) hβ
  have w442579 : ∀ i < n, ∀ β, w485894 p β → D.w173384 β (f i) ∈ K₂ := fun i hi β hβ => by
    simpa [w112439 i hi] using hm₂ β (1, ⟨i, hi⟩) hβ
  have w647309 : ∀ i < n, ∀ β, w485894 p β → D.w173384 β (e i) ∈ K₃ := fun i hi β hβ => by
    simpa [w752834 i hi] using w881370 β (0, ⟨i, hi⟩) hβ
  have w012458 : ∀ i < n, ∀ β, w485894 p β → D.w173384 β (g i) ∈ K₃ := fun i hi β hβ => by
    simpa [w778084 i hi] using w881370 β (1, ⟨i, hi⟩) hβ
  have hμ : ∀ i, w485894 p (α i ⊓ γ i) := fun i => (hα i).min (hγ i).1
  have hδ : ∀ i, w485894 p (α i - γ i) := fun i => (hα i).v121055 (hγ i).1
  have w472162 : ∀ i, w485894 p (γ i - α i) := fun i => (hγ i).v121055 (hα i).1
  have eα : ∀ i, α i = α i ⊓ γ i + (α i - γ i) := fun i => by
    funext μ; simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]; rw [add_comm]; exact tsub_add_min.symm
  have eγ : ∀ i, γ i = α i ⊓ γ i + (γ i - α i) := fun i => by
    funext μ; simp only [Pi.add_apply, Pi.inf_apply, Pi.sub_apply]; rw [add_comm, inf_comm]
    exact tsub_add_min.symm
  have hg' : (w381257 (Finset.range n) fun i => D.w173384 (α i) fun ω => b * w117678 p i (E₁ ω) + k * w117678 p i (V ω)) =
      w381257 (Finset.range n) fun i => D.w173384 (α i) (g i) := by
    refine w368836.w660159 fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have h : (fun ω => b * w117678 p i (E₁ ω) + k * w117678 p i (V ω)) = fun ω => b * g i ω := by
      funext ω
      show b * w117678 p i (E₁ ω) + k * w117678 p i (V ω) = b * (w117678 p i (E₁ ω) + κ * w117678 p i (V ω))
      rw [w958848, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    rw [h, D.v791575 (hα i) (w924294 i hi') hb]
  rw [hg']
  change dist ((w381257 (Finset.range n) fun i => D.w173384 (α i) (e i)) ⊞₂
      w381257 (Finset.range n) fun i => D.w173384 (γ i) (f i))
      ((w381257 (Finset.range n) fun i => D.w173384 (α i) (g i)) ⊞₂
      w381257 (Finset.range n) fun i => D.w173384 (γ i) (f i)) ^ 2 = _
  have w975141 : (w381257 (Finset.range n) fun i => D.w173384 (α i) (e i)) =
      (w381257 (Finset.range n) fun i => D.w173384 (α i ⊓ γ i) (e i)) ⊞₂
        w381257 (Finset.range n) fun i => D.w173384 (α i - γ i) (e i) := by
    rw [← v263154 D hK₁ w270508 w198004 hμ hδ]
    exact w368836.w660159 fun i _ => by rw [← eα i]
  have w782478 : (w381257 (Finset.range n) fun i => D.w173384 (γ i) (f i)) =
      (w381257 (Finset.range n) fun i => D.w173384 (α i ⊓ γ i) (f i)) ⊞₂
        w381257 (Finset.range n) fun i => D.w173384 (γ i - α i) (f i) := by
    rw [← v263154 D hK₁ w820314 w145921 hμ w472162]
    exact w368836.w660159 fun i _ => by rw [← eγ i]
  have sA' : (w381257 (Finset.range n) fun i => D.w173384 (α i) (g i)) =
      (w381257 (Finset.range n) fun i => D.w173384 (α i ⊓ γ i) (g i)) ⊞₂
        w381257 (Finset.range n) fun i => D.w173384 (α i - γ i) (g i) := by
    rw [← v263154 D hK₂ w888520 w924294 hμ hδ]
    exact w368836.w660159 fun i _ => by rw [← eα i]
  rw [w975141, w782478, sA']
  set A₁ := w381257 (Finset.range n) fun i => D.w173384 (α i ⊓ γ i) (e i) with hA₁
  set A₂ := w381257 (Finset.range n) fun i => D.w173384 (α i - γ i) (e i) with hA₂
  set B₁ := w381257 (Finset.range n) fun i => D.w173384 (α i ⊓ γ i) (f i) with hB₁
  set B₂ := w381257 (Finset.range n) fun i => D.w173384 (γ i - α i) (f i) with hB₂
  set B₃ := w381257 (Finset.range n) fun i => D.w173384 (α i - γ i) (f i) with w028606
  set C₁ := w381257 (Finset.range n) fun i => D.w173384 (α i ⊓ γ i) (g i) with hC₁
  set C₂ := w381257 (Finset.range n) fun i => D.w173384 (α i - γ i) (g i) with hC₂
  have a₁ : A₁ ∈ K₁ := v918222 D hK₁ w270508 hμ
  have a₂ : A₂ ∈ K₁ := v918222 D hK₁ w270508 hδ
  have b₁ : B₁ ∈ K₁ := v918222 D hK₁ w820314 hμ
  have b₂ : B₂ ∈ K₁ := v918222 D hK₁ w820314 w472162
  have b₃ : B₃ ∈ K₁ := v918222 D hK₁ w820314 hδ
  have c₁ : C₁ ∈ K₂ := v918222 D hK₂ w888520 hμ
  have c₂ : C₂ ∈ K₂ := v918222 D hK₂ w888520 hδ
  have b₁' : B₁ ∈ K₂ := v918222 D hK₂ w442579 hμ
  have b₂' : B₂ ∈ K₂ := v918222 D hK₂ w442579 w472162
  have hY : (A₁ ⊞₂ A₂) ⊞₂ (B₁ ⊞₂ B₂) = A₂ ⊞₂ ((A₁ ⊞₂ B₁) ⊞₂ B₂) := by
    rw [w661912 A₁ A₂, hK₁.v084743 a₂ a₁ (hK₁.box _ b₁ _ b₂), hK₁.v084743 a₁ b₁ b₂]
  have hY' : (C₁ ⊞₂ C₂) ⊞₂ (B₁ ⊞₂ B₂) = C₂ ⊞₂ ((C₁ ⊞₂ B₁) ⊞₂ B₂) := by
    rw [w661912 C₁ C₂, hK₂.v084743 c₂ c₁ (hK₂.box _ b₁' _ b₂'), hK₂.v084743 c₁ b₁' b₂']
  have hCB : C₁ ⊞₂ B₁ = A₁ ⊞₂ B₁ := by
    rw [hC₁, hB₁, hA₁, ← w457654 D hK₂ w888520 w442579 hμ hμ, ← w457654 D hK₁ w270508 w820314 hμ hμ]
    exact w368836.w660159 fun i hi =>
      ((w973411 D (w318880 i (Finset.mem_range.1 hi)) hκ (hμ i)).1).symm
  have hΘ : A₂ ⊞₂ C₂ = A₂ ⊞₂ B₃ := by
    rw [hC₂, w028606, hA₂, ← w457654 D hK₃ w647309 w012458 hδ hδ, ← w457654 D hK₁ w270508 w820314 hδ hδ]
    exact w368836.w660159 fun i hi => (w973411 D (w318880 i (Finset.mem_range.1 hi)) hκ (hδ i)).2
  set G := (A₁ ⊞₂ B₁) ⊞₂ B₂ with hG
  have g₁ : G ∈ K₁ := hK₁.box _ (hK₁.box _ a₁ _ b₁) _ b₂
  have g₂ : G ∈ K₂ := by rw [hG, ← hCB]; exact hK₂.box _ (hK₂.box _ c₁ _ b₁') _ b₂'
  have hδδ' : ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (γ i - α i) μ : ℝ) ∂D.m = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : (fun μ => ((α i - γ i) μ * (γ i - α i) μ : ℝ)) = fun _ => 0 := by
      funext μ
      simp only [Pi.sub_apply]
      rcases le_total (α i μ) (γ i μ) with h | h
      · simp [tsub_eq_zero_of_le h]
      · simp [tsub_eq_zero_of_le h]
    rw [h0, integral_zero]
  have hip : w530770 G (A₂ ⊞₂ C₂) = w530770 G A₂ + w530770 G C₂ := by
    rw [hΘ, hK₁.add _ a₂ _ b₃ _ g₁]
    congr 1
    have l₁ : w530770 G B₃ = ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (α i ⊓ γ i) μ : ℝ) ∂D.m := by
      rw [w044525, hG, hK₁.add _ (hK₁.box _ a₁ _ b₁) _ b₂ _ b₃, hK₁.add _ a₁ _ b₁ _ b₃,
        w989998 D hK₁ w820314 w270508 w145921 w198004 w735484 hδ hμ, w635090 D hK₁ w820314 w145921 w684240 hδ hμ,
        w635090 D hK₁ w820314 w145921 w684240 hδ w472162, hδδ', zero_add, add_zero]
    have l₂ : w530770 G C₂ = ∑ i ∈ Finset.range n, ∫ μ, ((α i - γ i) μ * (α i ⊓ γ i) μ : ℝ) ∂D.m := by
      rw [w044525, hG, ← hCB, hK₂.add _ (hK₂.box _ c₁ _ b₁') _ b₂' _ c₂, hK₂.add _ c₁ _ b₁' _ c₂,
        w635090 D hK₂ w888520 w924294 w355584 hδ hμ, w989998 D hK₂ w888520 w442579 w924294 w145921 w370978 hδ hμ,
        w989998 D hK₂ w888520 w442579 w924294 w145921 w370978 hδ w472162, add_zero, add_zero]
    rw [l₁, l₂]
  have hr := w609940 G A₂ C₂ hip 1
  rw [one_smul] at hr
  rw [hY, hY', hCB, ← hG, hr]
  have a₂' : A₂ ∈ K₃ := v918222 D hK₃ w647309 hδ
  have c₂' : C₂ ∈ K₃ := v918222 D hK₃ w012458 hδ
  have hd : dist A₂ C₂ ^ 2 = w225675 A₂ ^ 2 + w225675 C₂ ^ 2 - 2 * w530770 A₂ C₂ := by simp only [w530770]; ring
  rw [hd, ← w206583, ← w206583, w635090 D hK₃ w647309 w198004 w996835 hδ hδ,
    w635090 D hK₃ w012458 w924294 w355584 hδ hδ, w989998 D hK₃ w647309 w012458 w198004 w924294 w775822 hδ hδ, mul_zero, sub_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← two_mul]
  congr 2
  funext μ
  simp [Pi.sub_apply, sq]

end w883580.w207951
