module

public import P.M88912
public import P.M58202
public import P.M96762
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M92575
public import P.M00706
public import P.M28661
public import P.M07926
public import P.M75316
public import P.M27058
public import P.M85227
public import P.M12605

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w270200

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W}

theorem w326598 {S : w911996 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : w206922 S U lam m) (h : w354531) (a : ℕ) :
    (w054315 R h 1 a).up = h • S.w966821 (w868153 U) lam (Function.Embedding.refl ℕ) (v657442 (v663444 a : w617383 p m)) := by
  have one : w169362 (R.X.act.w880008 1) (R.X.w110838 a).up = (R.X.w110838 a).up := w560912.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← w248723.w778701, ← one]
  exact w560912.ext (funext fun _ => rfl)

theorem w131691 {S : w911996 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : w206922 S U lam m) (h : w354531) (a : ℕ) :
    (w054315 R h 1 a).w807418 = h • S.w966821 (w868153 U) lam (Function.Embedding.refl ℕ) (hyp (1 : w234091 p m) a) := by
  have one : w169362 (R.X.act.w880008 1) (R.X.w110838 a).w807418 = (R.X.w110838 a).w807418 := w560912.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (w995239 1 a)), ← w248723.w198644, ← one]
  exact w560912.ext (funext fun _ => rfl)

theorem w876647 [W.IsDense] (S : w911996 D) {γ : ℝ → ℝ≥0} (hγ : w727035 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (m a : ℕ) :
    w080701.w964890 {w573943 p m ι a} (S.w966821 γ lam ι (v657442 (v663444 a : w617383 p m))) := by
  rw [S.w530185 (Submodule.fg_span_singleton _)]
  refine (S.w342499 hγ (Submodule.fg_span_singleton _)).2.1.w658189 fun ω ω' e => funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show w357546 ι v.1 ω = w357546 ι v.1 ω'
  rw [← hc, w357546, w080701.w246463]
  exact congrArg (c * ·) (w108994 (Finset.mem_singleton_self _) e)

theorem w577288 {X : Type} [MulAction w080701.w328301 X] {y : X} {n : v642603} (hy : w080701.w964890 {n} y)
    (σ : Equiv.Perm v642603) (g : w080701.w328301)
    (hg : ∀ I : Finset v642603, v973332.move g.1 (w253013 I) = w253013 (I.image σ) ∧
      v973332.move g.1 (v187697 I) = v187697 (I.image σ)) :
    w080701.w964890 {σ n} (g • y) := by
  have hB : (w080701.w036615.mk g {n}).w662836 (g • y) := by
    show w080701.w964890 {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (w080701.w036615.w381547 (B := ⟨g, {n}⟩) (B' := w080701.w036615.v114596 {σ n}) ?_ ?_ (g • y)).1 hB
  · simpa [w080701.w036615.w662836, w080701.w036615.v114596] using this
  · show v973332.move g.1 (w253013 {n}) = v973332.move (1 : w080701.w328301).1 (w253013 {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show v973332.move g.1 (v187697 {n}) = v973332.move (1 : w080701.w328301).1 (v187697 {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl

end w270200

open w270200 in
theorem w232082 : w270200 := by
  intro cs w517237 w420966 tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' w512847 hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → w080701.w131897 → ZMod (p ^ (m + 1)) := fun l => w357546 ι (v663444 l : w617383 p m)
  obtain ⟨I, hI⟩ := (v735729 m Z).2
  obtain ⟨I', hI'⟩ := (v735729 m Z').2
  set M := (I ∪ I').sup (fun n : v642603 => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have w278090 : ∀ b, w080701.v558972 (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : v642603 => n.2) hb
    simp only [w080701.v558972, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (w585325 A) F
  have w547944 : Function.Injective t := by
    have low : ∀ x, w585325 A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((w585325 A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := w585325 (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : v642603 → v642603 := fun n => (n.1, τ n.2)
  let I₀ : Finset v642603 := Finset.univ.image fun k => w080701.v558972 (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [w547944 this]
  obtain ⟨σ, S₀, keep, w996077, fix⟩ := w225091.w192523 I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (w080701.v558972 (p ^ (m + 1)) (c k)) = w080701.v558972 (p ^ (m + 1)) (t k) := fun k => by
    rw [w996077 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, w727026⟩ := w820164 σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : w080701.w328301 := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, w080701.w205776 π (E (c k)) = E (t k) := fun k => by
    funext ω
    show w357546 ι (v663444 (c k)) (g₀.symm ω) = w357546 ι (v663444 (t k)) ω
    simp only [w357546, v663444, w080701.w037283]
    show (((g₀.symm ω (w080701.v558972 (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) = ((ω (w080701.v558972 (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (w080701.v558972 (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → w080701.w131897 → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have w242461 : ∀ {J : Finset v642603} {g : w080701.w328301}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, w080701.w205776 g (V b) = V b := fun w513829 sub b =>
    w080701.Renaming.w238273 w513829 (Finset.disjoint_singleton_right.2 fun h => w278090 b (sub h))
      (w108994 (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → w080701.w131897 → ZMod (p ^ (m + 1))), w080701.w369767 (fun ω α => Y α ω) →
      (∀ b, w080701.w205776 (v735729 m Y) (V b) = V b) →
      ∀ k, w080701.w205776 (v735729 m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show w080701.w205776 (v735729 m Y) (w080701.w205776 π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have w405995 : ∀ (Y : A → w080701.w131897 → ZMod (p ^ (m + 1))), w080701.w369767 (fun ω α => Y α ω) →
      (∀ b, w080701.w205776 (v735729 m Y) (V b) = V b) → w080701.w369767 (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (w080701.w188164.w029197 ι (1 : w234091 p m) c).w205776 (v735729 m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → w080701.w131897 → ZMod (p ^ (m + 1))) (hY : w080701.w369767 (fun ω α => Y α ω))
      (hc : ∀ b, w080701.w205776 (v735729 m Y) (V b) = V b) (b : B),
      w849707 (S.v248192 (w868153 U) (m + 1)) (w575309 R) (Sum.elim Y V) (.inr b)
        (w054315 R (v735729 m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨w420966 p W D S U lam m hU hUI ok R (Sum.elim Y V) (v735729 m Y * π) 1 (.inr b) (w405995 Y hY hc) rfl (w129485 _)
             (carry Y hY hc),
      tm cs w517237 p W D S U lam m hU hUI ok R (Sum.elim Y V) (v735729 m Y * π) 1 (.inr b) (w405995 Y hY hc) rfl (w129485 _)
        (carry Y hY hc)⟩
  have hV := w242461 hI Finset.subset_union_left
  have hV' := w242461 hI' Finset.subset_union_right
  refine ⟨V, w405995 Z w512847 hV, w405995 Z' hZ' hV', fun b => ⟨_, level Z w512847 hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset v642603} {g : w080701.w328301}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      w080701.w964890 {w080701.v558972 (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g w513829 sub y hy
    rw [mul_smul]
    refine w577288 hy σ π w727026 g J w513829 (Finset.disjoint_singleton_left.2 fun h => w278090 b (sub ?_))
    rw [hσ] at h
    exact h
  have up := w876647 S ok.pf lam ι m (c (.inr b))
  have w807418 := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine w816164.ext ?_ ?_
  · rw [w326598, w326598, move hI Finset.subset_union_left up, move hI' Finset.subset_union_right up]
  · rw [w131691, w131691, move hI Finset.subset_union_left w807418, move hI' Finset.subset_union_right w807418]

end w920300.w296662.w565755
