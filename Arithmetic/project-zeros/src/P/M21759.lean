module

public import P.M08298
import P.M80661
import P.M26407
import P.M62551
import P.M88747
import P.M94734
import P.M30734
import P.M50030
import P.M31879
import P.M94947
import P.M13429
import P.M94378
import P.M70893
import P.M19871

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

namespace v477383

section Split

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem w981258 (θ : ℝ≥0) (ξ : w889322 w Γ) (y : w889322 w Δ) (A : w131897 → Γ) (X : w131897 → Δ)
    (h : w369767 (v908891 A X)) :
    v036057 w.A.tow058570 θ (ξ.Y A ⊞₂ y.Y X) =
      v036057 w.A.tow058570 θ (ξ.Y A) ⊞₂ v036057 w.A.tow058570 θ (y.Y X) := by
  have hA : w369767 A := h.v206528
  have w815779 : w369767 X := h.snd
  have hb := w610286 hA h.v255836 (ξ.fix A hA) (y.fix X w815779) θ (w755866 w.A.prod (ξ.mean A hA))
    (w755866 w.A.prod (w585453 θ ξ A hA))
  have hpr : w962033 (v036057 w.A.tow058570 θ (y.Y X)) = 0 :=
    (w999140 _).1 (w755866 w.A.prod (w585453 θ y X w815779))
  rw [hpr, show w225675 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hb
  have h2 := le_antisymm hb (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem w891928 {Γ₂ Δ₂ : Type} [Fintype Γ₂] [Fintype Δ₂] (ξ : w889322 w (Γ × Γ₂)) (y : w889322 w (Δ × Δ₂))
    (A₁ : w131897 → Γ) (A₂ : w131897 → Γ₂) (X₁ : w131897 → Δ) (X₂ : w131897 → Δ₂)
    (h : w369767 (v908891 (v908891 A₁ A₂) (v908891 X₁ X₂))) :
    w831599 (v908891 A₁ X₁) (ξ.Y (v908891 A₁ A₂) ⊞₂ y.Y (v908891 X₁ X₂)) =
      w831599 A₁ (ξ.Y (v908891 A₁ A₂)) ⊞₂ w831599 X₁ (y.Y (v908891 X₁ X₂)) := by
  have hN := w755866 w.A.prod (ξ.mean _ h.v206528)
  have hN₀ := w755866 w.A.prod (v155653.w457976 A₁ (ξ.mean _ h.v206528))
  have hd := w137064 h.v255836 (Z := A₁) (Z' := X₁) (fun ω ω' e => congrArg Prod.fst e)
    (fun ω ω' e => congrArg Prod.fst e) (ξ.fix _ h.v206528) (y.fix _ h.snd) hN hN₀
  have hpr : w962033 (w831599 X₁ (y.Y (v908891 X₁ X₂))) = 0 :=
    (w999140 _).1 (w755866 w.A.prod (v155653.w457976 X₁ (y.mean _ h.snd)))
  rw [hpr, show w225675 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hd
  have h2 := le_antisymm hd (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem w080651 (y : w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) :
    v036057 w.A.tow058570 1 (y.Y X ⊞₂ w851296 w.A.tow058570 X) = y.Y X := by
  obtain ⟨B, hB⟩ := w368836.w763413 hX
  have hfy := y.fix X hX
  have w369937 : v050344 X (w851296 w.A.tow058570 X) := w866599 hX.1
  have hu : v050344 X (y.Y X ⊞₂ w851296 w.A.tow058570 X) := (w140289 X).1.box _ hfy _ w369937
  rw [w705388 hB hu 1, ← w036615.Is.top (W := w.A.tow058570) hB]
  have w825371 : B.top w.A.tow058570 ⊞₂ B.v480196 w.A.tow058570 = 0 := w036615.w224517 B
  have hp : w478944 (B.top w.A.tow058570) (B.v480196 w.A.tow058570) (y.Y X) :=
    w352282.w044284 (w352282.w576648 hB hfy)
  have h1 := (w478944.w920465 w825371 hp 0 1).2
  rw [zero_add, one_smul, one_smul, w903466.v720974, w903466.w360789] at h1
  rw [one_smul, h1]
  exact w894829.w340780 (w140289 X).1 (w140289 X).2 hfy (fun v _ => le_rfl) (w206583 _).ge

theorem w570998 {X : w131897 → Γ} {W : w131897 → Δ} (hX : Loc X) (hW : Loc W) (w300802 : Indep X W)
    {u u' p : w.A.M.F} (hu : v050344 X u) (hu' : v050344 X u') (hp : v050344 W p) (hu0 : u.v463997 = 0)
    (w752010 : u'.v463997 = 0) (hp0 : p.v463997 = 0) :
    dist (u ⊞₂ p) (u' ⊞₂ p) = dist u u' := by
  have hN := w755866 w.A.prod hu0
  have hN' := w755866 w.A.prod w752010
  have w862039 : w521195 (u ⊞₂ u') := w755866 w.A.prod (by rw [w560912.w115079, hu0, w752010, add_zero])
  obtain ⟨hd, -, -⟩ := w986775 w300802 hN hN' w862039 hu hu' hp hp
  rw [dist_self] at hd
  have h2 : dist (u ⊞₂ p) (u' ⊞₂ p) ^ 2 = dist u u' ^ 2 := by rw [hd]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2

end Split

private theorem w952849 {Θ : Type} [Fintype Θ] (θ : ℝ≥0) (X : w131897 → Θ) (hX : w369767 X) :
    v036057 w.A.tow058570 θ (0 : w.A.M.F) = 0 := by
  have hm : (v036057 w.A.tow058570 θ (0 : w.A.M.F)).v463997 = 0 := w585453 θ (w920300.v477383.v665726 : w889322 w Θ) X hX
  have hc : Loc (fun _ : w131897 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hf : v050344 (fun _ : w131897 => ()) (v036057 w.A.tow058570 θ (0 : w.A.M.F)) :=
    w250583 hc ((w140289 _).1.zero) θ
  have h1 : w831599 (fun _ : w131897 => ()) (v036057 w.A.tow058570 θ (0 : w.A.M.F)) = v036057 w.A.tow058570 θ 0 :=
    w894829.w340780 (w140289 _).1 (w140289 _).2 hf (fun v _ => le_rfl) (w206583 _).ge
  rw [w487753] at h1
  rw [← h1]
  exact (w999140 _).1 (w755866 w.A.prod hm)

private theorem w907959 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {X : w131897 → ∀ α, Γ α} (hX : w369767 X) {b : σ} {s : Finset σ} (hb : b ∉ s) :
    Indep (fun ω => X ω b) (fun ω (β : s) => X ω β) := by
  obtain ⟨g, I, hd, w578199⟩ := w380137.w731748 ((w834876 (E := fun α ω => X ω α)).1 hX).2
  have h1 : DependsOn (w205776 g (fun ω => X ω b)) (I b : Set v642603) := w578199 b
  have h2 : DependsOn (w205776 g (fun ω (β : s) => X ω β)) ((s.biUnion I : Finset v642603) : Set v642603) := by
    intro ω ω' h
    funext β
    exact w578199 β fun n hn => h n (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨β, β.2, hn⟩)
  have hdisj : Disjoint (I b) (s.biUnion I) := by
    rw [Finset.disjoint_biUnion_right]
    intro β hβ
    exact hd fun e => hb (e ▸ hβ)
  have hi := (w188743 h1 h2 hdisj).w205776 g⁻¹
  rwa [← w063112.w514767, ← w063112.w514767, inv_mul_cancel] at hi

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Φ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Φ α)]

theorem w438825 (θ : ℝ≥0) (F : ∀ α, w889322 w (Γ α)) (X : w131897 → ∀ α, Γ α) (hX : w369767 X) :
    (w145985 θ (w889322.v361912 F)).Y X = (w889322.v361912 fun α => w145985 θ (F α)).Y X := by
  classical
  show v036057 w.A.tow058570 θ (w889322.w467756 F X) = w889322.w467756 (fun α => w145985 θ (F α)) X
  unfold w889322.w467756
  set E : ∀ α, w131897 → Γ α := fun α o => X o α with hE
  have w673609 := (w834876 (E := E)).1 hX
  set x : σ → w.A.M.F := fun α => (F α).Y (E α) with hx
  set x' : σ → w.A.M.F := fun α => v036057 w.A.tow058570 θ (x α) with hx'
  show v036057 w.A.tow058570 θ (w381257 Finset.univ x) = w381257 Finset.univ x'
  have hN : ∀ α, w521195 (x α) ∧ v050344 (E α) (x α) := fun α =>
    ⟨w755866 w.A.prod ((F α).mean _ (w673609.1 α)), (F α).fix _ (w673609.1 α)⟩
  have hN' : ∀ α, w521195 (x' α) ∧ v050344 (E α) (x' α) := fun α =>
    ⟨w755866 w.A.prod (w585453 θ (F α) _ (w673609.1 α)), w991260 θ (F α) _ (w673609.1 α)⟩
  obtain ⟨K, hK, w691230, -⟩ := w525773 w673609.2 hN
  obtain ⟨K', hK', w933559, w441762⟩ := w525773 w673609.2 hN'
  have key : ∀ s : Finset σ, v036057 w.A.tow058570 θ (w381257 s x) = w381257 s x' := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [w381257] using w952849 θ X hX
    | @insert b s hb ih =>
      rw [w665105 hK hb (fun i _ => w691230 i), w665105 hK' hb (fun i _ => w933559 i)]
      have hind : Indep (fun ω => X ω b) (fun ω (β : s) => X ω β) := w907959 hX hb
      have hfix : v050344 (fun ω (β : s) => X ω β) (w381257 s x) := by
        intro g hg
        rw [w093033]
        exact w352282.w660159 fun β hβ =>
          ((hN β).2.mono (fun ω ω' e => congrFun e ⟨β, hβ⟩)) g hg
      have hb' := w610286 (w673609.1 b) hind (hN b).2 hfix θ (hN b).1 (hN' b).1
      have hpr : w962033 (v036057 w.A.tow058570 θ (w381257 s x)) = 0 := by
        rw [ih]
        exact (w999140 _).1 (w441762 _ ((w115140.w862102 hK').w381257 fun i _ => w933559 i))
      rw [hpr, show w225675 (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hb'
      have h2 := le_antisymm hb' (sq_nonneg _)
      rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2), ih]
  exact key Finset.univ

def w750526 : (∀ α, Γ α) × (∀ α, Φ α) ≃ ∀ α, Γ α × Φ α := (Equiv.arrowProdEquivProdArrow _ _ _).symm

theorem w373455 [∀ α, Nonempty (Φ α)] (F : ∀ α, w889322 w (Γ α × Φ α)) (X : w131897 → ∀ α, Γ α) (hX : w369767 X) :
    (push (v663963 w750526 (w546029 w750526) (w889322.v361912 F))).Y X = (w889322.v361912 fun α => push (F α)).Y X := by
  classical
  obtain ⟨U, hU, hUX⟩ := w264918 (∀ α, Φ α) hX.1
  have w651203 : w369767 (v908891 X U) := w250976.2 ⟨hX, hU, hUX.symm⟩
  have hV : w369767 fun ω α => (X ω α, U ω α) := w723595 (w546029 w750526) (v908891 X U) w651203
  have w841965 := (w834876 (E := fun α ω => (X ω α, U ω α))).1 hV
  rw [w870069 _ X U w651203]
  have hR : (w889322.v361912 fun α => push (F α)).Y X =
      w381257 Finset.univ fun α => w831599 (fun o => X o α) ((F α).Y fun o => (X o α, U o α)) := by
    show w381257 _ _ = _
    exact w352282.w660159 fun α _ => w870069 (F α) _ _ (w841965.1 α)
  rw [hR]
  exact w419774.w675183 _ X U hV fun α => ⟨(F α).mean _ (w841965.1 α), (F α).fix _ (w841965.1 α)⟩

end Pi

end v477383

end w920300
