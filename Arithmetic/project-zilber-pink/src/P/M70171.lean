module
public import P.M91282
public import P.M21077
public import P.M90820

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field
open w357961 w080701

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem w022114 {Γ Δ Θ : Type} [Fintype Γ] {X : w131897 → Γ} (hX : w369767 X) {Z : w131897 → Δ} (w512847 : Loc Z)
    (hXZ : Indep X Z) {E : w131897 → Θ} (hE : Loc E) :
    ∃ g : w328301, w205776 g Z = Z ∧ Indep X (v908891 Z (w205776 g E)) := by
  classical
  obtain ⟨I, w750698, hXI⟩ := w063112.w334028 w512847 hX.1
  have hci : w917932 Z E Z := by
    refine ⟨w512847, hE, w512847, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : v780494 (fun ω => Z ω = c ∧ E ω = z ∧ Z ω = c) = v780494 (fun ω => E ω = z ∧ Z ω = c) :=
        w063112.w262259 fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : v780494 (fun ω => Z ω = c ∧ Z ω = c) = v780494 (fun ω => Z ω = c) :=
        w063112.w262259 fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : v780494 (fun ω => Z ω = c ∧ E ω = z ∧ Z ω = e) = 0 :=
        w063112.w030168 fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : v780494 (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        w063112.w030168 fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, w455624, w090448⟩ := hci.w855205 (fun _ _ h => h) w750698
  have hT : Indep (w886509 I₁) (v908891 X Z) :=
    w188743 (w063112.w866709 I₁)
      (by simpa using w063112.w020749 hXI w750698) hd.symm
  have w029736 : Indep X (v908891 (w886509 I₁) Z) := (Indep.v084743 hT hXZ).2
  refine ⟨g, w455624, w029736.mono (w063112.w656511 X) fun ω ω' h => ?_⟩
  simp only [v908891, Prod.mk.injEq] at h ⊢
  exact ⟨h.2, w090448 ω ω' (by simp only [v908891, Prod.mk.injEq]; exact ⟨h.2, h.1⟩)⟩

theorem w452541 {σ Γ T : Type} [Fintype σ] [DecidableEq σ] [Fintype T] [DecidableEq T] {Z : w131897 → Γ}
    (w512847 : Loc Z) {N m : ℕ} [NeZero N] [NeZero m] (hm : m ≤ N) (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (w908846 : Function.Bijective (w099053 b ρ)) {X : w131897 → w778835 D N} (hX : w369767 X)
    (hXZ : Indep X Z) {t : σ → w131897 → ZMod m} (ht : ∀ β, w704569 (t β) Z) {E : σ → w131897 → ZMod m}
    (hE : w369767 (fun ω β => E β ω)) :
    ∃ E' : σ ⊕ T → w131897 → ZMod m, w369767 (fun ω α => E' α ω) ∧
      (∀ β, v780494 (fun ω => E' (Sum.inl β) ω ≠ t β ω) ≤ v780494 (fun ω => E β ω ≠ t β ω)) ∧
      v780494 (fun ω => ∃ τ, E' (Sum.inr τ) ω ≠ ρ τ (w136914 b (X ω))) ≤ Fintype.card D * (m : ℝ) / N := by
  classical
  set w862183 : w131897 → (σ → ZMod m) := fun ω β => E β ω with w553300
  obtain ⟨g, w455624, w393345⟩ := w022114 hX w512847 hXZ hE.1
  set E₁ : w131897 → (σ → ZMod m) := w205776 g w862183 with w371426
  have w493624 : w369767 E₁ := hE.w205776 g
  have w641926 : Loc (v908891 Z E₁) := Loc.v908891 w512847 w493624.1
  have w651203 : w369767 fun o (_ : Unit) => X o := by
    exact w063112.w523873 hX
      { toFun := fun x (_ : Unit) => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
  have w549637 : Indep (fun o (_ : Unit) => X o) (v908891 Z E₁) :=
    w393345.mono (fun ω ω' h => by simp only [h]) (w063112.w656511 _)
  obtain ⟨F, Q, w133356, hind, w032394⟩ :=
    w689256 (σ := Unit) (q := fun _ => N) (fun _ => b) w651203 w641926 w549637 (fun _ => hm)
  have w539925 : w369767 (v908891 (F ()) (Q ())) := by
    exact w063112.w523873 w133356
      { toFun := fun f => f (), invFun := fun x (_ : Unit) => x, left_inv := fun f => funext fun u => by cases u; rfl,
        right_inv := fun _ => rfl }
  have w594631 : w369767 (F ()) := w063112.w812984 w539925
  have w416570 : w369767 fun ω => w099053 b ρ (F () ω) :=
    w063112.w523873 w594631 (Equiv.ofBijective _ w908846)
  have w747771 : Indep (fun ω => w099053 b ρ (F () ω)) E₁ :=
    hind.mono (fun ω ω' h => by
      have h' : F () ω = F () ω' := congrFun (congrArg (fun p => p.2.1) h) ()
      simp only [h']) fun ω ω' h => by
        simp only [v908891, Prod.mk.injEq] at h
        exact h.2
  have w286148 : w369767 (v908891 E₁ fun ω => w099053 b ρ (F () ω)) := w250976.2 ⟨w493624, w416570, w747771.symm⟩
  have hgt : ∀ β, w205776 g (t β) = t β := fun β => funext fun ω => ht β _ _ (congrFun w455624 ω)
  refine ⟨fun α ω => Sum.elim (fun β => E₁ ω β) (fun τ => w099053 b ρ (F () ω) τ) α, ?_, fun β => ?_, ?_⟩
  · have h := w063112.w523873 w286148 (Equiv.sumArrowEquivProdArrow σ T (ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  · have hloc : Loc (fun ω => E β ω ≠ t β ω) :=
      (Loc.v908891 (hE.1.comp fun s => s β) (w512847.w966344 (ht β))).comp fun p : ZMod m × ZMod m => p.1 ≠ p.2
    have : (fun ω => (Sum.elim (fun β => E₁ ω β) (fun τ => w099053 b ρ (F () ω) τ) (Sum.inl β)) ≠ t β ω) =
        w205776 g (fun ω => E β ω ≠ t β ω) := by
      funext ω
      simp only [Sum.elim_inl, w371426, w205776, Function.comp_apply, w553300]
      rw [show t β (g.1.symm ω) = t β ω from congrFun (hgt β) ω]
    rw [this, w428642 g hloc]
  · refine le_trans (MeasureTheory.measureReal_mono fun ω
      (hω : ∃ τ, w099053 b ρ (F () ω) τ ≠ ρ τ (w136914 b (X ω))) => ?_) (w032394 ())
    show w136914 b (X ω) ≠ w136914 b (F () ω) + (m : ℤ) • ∑ j, ((Q () ω j : ℕ) : ℤ) • b j
    intro h
    obtain ⟨τ, hτ⟩ := hω
    apply hτ
    rw [h, map_add, map_zsmul, zsmul_eq_mul, w108667]
    simp [w099053, ZMod.natCast_zmod_val]

end w883580.Field
