module
public import P.M10520
public import P.M48550
public import P.M13641
public import P.M26091
public import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560

variable {w : w883580.w178017} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem w784502 {Θ Λ : Type} {Y : w131897 → Θ} {Z : w131897 → Λ} (h : w704569 Y Z) {u : w.A.M.F}
    (hu : v050344 Y u) : v050344 Z u := by
  intro r hr
  apply hu r
  funext ω
  exact h _ _ (congrFun hr ω)

theorem w781607 (act : Γ → Δ → Γ) (ξ : w889322 w Γ) (y : w889322 w Δ) {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ}
    (h : Le (fun (a : Fin κ → Γ) (d : Fin κ → Δ) k => act (a k) (d k)) (w889322.v361912 fun _ : Fin κ => ξ)
      (w889322.v361912 fun _ : Fin κ => y) δ) :
    Le act ξ y (δ / √κ) := by
  classical
  have w450000 : Fin κ := ⟨0, hκ⟩
  have hb : ∀ d, Function.Bijective fun a => act a d := by
    intro d₀
    have w055743 := h.1 (fun _ => d₀)
    constructor
    · intro a b hab
      have e : (fun _ : Fin κ => a) = fun _ => b :=
        w055743.1 (funext fun _ => hab)
      exact congrFun e w450000
    · intro c
      obtain ⟨a, ha⟩ := w055743.2 (fun _ => c)
      exact ⟨a w450000, congrFun ha w450000⟩
  refine ⟨hb, fun A X w611673 => ?_⟩
  set act' : Γ × Δ → Γ × Δ := fun p => (act p.1 p.2, p.2) with w640850
  have hb' : Function.Bijective act' := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ e
      simp only [w640850, Prod.mk.injEq] at e
      obtain ⟨e1, rfl⟩ := e
      exact Prod.ext ((hb d).1 e1) rfl
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp [w640850, ha]⟩
  have w766263 : v527728 act' := w546029 (Equiv.ofBijective act' hb')
  obtain ⟨w737203⟩ : Nonempty w131897 := inferInstance
  have : Nonempty (Γ × Δ) := ⟨(A w737203, X w737203)⟩
  obtain ⟨w056248, -, w845739⟩ := w883580.Cone.w400208.w794205 w611673
  have hU : w369767 fun ω (k : Fin κ) => w056248 k ω := w845739 (Fin κ) Fin.valEmbedding
  obtain ⟨w399732, w418712⟩ := (w834876 (E := fun k : Fin κ => w056248 k)).1 hU
  set f₁ : (w131897 → Γ × Δ) → w.A.M.F := fun E => (w889322.box ξ y).Y E
  set f₂ : (w131897 → Γ × Δ) → w.A.M.F := fun E => (w889322.box ξ y).Y (act' ∘ E)
  have w595377 : Eqv f₁ := (w889322.box ξ y).eqv
  have w475483 : Eqv f₂ := Eqv.comp (w889322.box ξ y).eqv w766263
  have hconst : ∀ E : w131897 → Γ × Δ, w369767 E →
      dist (f₁ E) (f₂ E) ^ 2 = dist (f₁ fun o => (A o, X o)) (f₂ fun o => (A o, X o)) ^ 2 := by
    intro E hE
    rw [v758105, v758105, ← w206583, ← w206583, ← w206583, ← w206583,
      Eqv.w360990 w595377 w595377 w611673 hE, Eqv.w360990 w475483 w475483 w611673 hE, Eqv.w360990 w595377 w475483 w611673 hE]
  have hfst : ∀ k : Fin κ, v050344 (w056248 k) (ξ.Y fun o => (w056248 k o).1) := fun k =>
    w784502 (fun ω ω' e => by rw [e]) (ξ.fix _ (w369767.v206528 (w399732 k)))
  have hsnd : ∀ k : Fin κ, v050344 (w056248 k) (y.Y fun o => (w056248 k o).2) := fun k =>
    w784502 (fun ω ω' e => by rw [e]) (y.fix _ (w369767.snd (w399732 k)))
  have hact : ∀ k : Fin κ, v050344 (w056248 k) (ξ.Y fun o => act (w056248 k o).1 (w056248 k o).2) := by
    intro k
    have hu : w369767 (act' ∘ w056248 k) := (w399732 k).comp w766263
    refine w784502 (Y := fun o => act (w056248 k o).1 (w056248 k o).2) (fun ω ω' e => by dsimp only; rw [e]) ?_
    exact ξ.fix _ (w369767.v206528 hu)
  have hx : ∀ k : Fin κ, (ξ.Y fun o => (w056248 k o).1) ∈ w816920 w.A (w056248 k) := fun k =>
    ⟨hfst k, ξ.mean _ (w369767.v206528 (w399732 k))⟩
  have hx' : ∀ k : Fin κ, (y.Y fun o => (w056248 k o).2) ∈ w816920 w.A (w056248 k) := fun k =>
    ⟨hsnd k, y.mean _ (w369767.snd (w399732 k))⟩
  have hx'' : ∀ k : Fin κ, (ξ.Y fun o => act (w056248 k o).1 (w056248 k o).2) ∈ w816920 w.A (w056248 k) := fun k =>
    ⟨hact k, ξ.mean _ (w369767.v206528 ((w399732 k).comp w766263))⟩
  have hu : ∀ k : Fin κ, f₁ (w056248 k) ∈ w816920 w.A (w056248 k) := fun k =>
    ⟨(w889322.box ξ y).fix _ (w399732 k), (w889322.box ξ y).mean _ (w399732 k)⟩
  have w573381 : ∀ k : Fin κ, f₂ (w056248 k) ∈ w816920 w.A (w056248 k) := fun k =>
    ⟨w784502 (Y := act' ∘ w056248 k) (fun ω ω' e => by simp only [Function.comp, e])
      ((w889322.box ξ y).fix _ ((w399732 k).comp w766263)), (w889322.box ξ y).mean _ ((w399732 k).comp w766263)⟩
  obtain ⟨-, hr1⟩ := w883580.w734171 w.A w418712 hx hx'
  obtain ⟨-, w367731⟩ := w883580.w734171 w.A w418712 hx'' hx'
  obtain ⟨hd, -⟩ := w883580.w734171 w.A w418712 hu w573381
  have w623420 : w369767 fun o => ((fun k : Fin κ => (w056248 k o).1), (fun k : Fin κ => (w056248 k o).2)) :=
    hU.comp (w546029 (Equiv.arrowProdEquivProdArrow _ _ _))
  have hP := h.2 _ _ w623420
  have hP' : dist (w381257 Finset.univ fun k : Fin κ => f₁ (w056248 k))
      (w381257 Finset.univ fun k : Fin κ => f₂ (w056248 k)) ≤ δ := by
    have e1 : w381257 Finset.univ (fun k : Fin κ => f₁ (w056248 k)) =
        w381257 Finset.univ (fun k : Fin κ => ξ.Y fun o => (w056248 k o).1) ⊞₂
          w381257 Finset.univ (fun k : Fin κ => y.Y fun o => (w056248 k o).2) := hr1.symm
    have e2 : w381257 Finset.univ (fun k : Fin κ => f₂ (w056248 k)) =
        w381257 Finset.univ (fun k : Fin κ => ξ.Y fun o => act (w056248 k o).1 (w056248 k o).2) ⊞₂
          w381257 Finset.univ (fun k : Fin κ => y.Y fun o => (w056248 k o).2) := w367731.symm
    rw [e1, e2]
    exact hP
  set D := dist (f₁ fun o => (A o, X o)) (f₂ fun o => (A o, X o))
  have hsum : dist (w381257 Finset.univ fun k : Fin κ => f₁ (w056248 k))
      (w381257 Finset.univ fun k : Fin κ => f₂ (w056248 k)) ^ 2 = κ * D ^ 2 := by
    rw [hd, Finset.sum_congr rfl fun (k : Fin κ) _ => hconst (w056248 k) (w399732 k), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w522544 : 0 ≤ δ := dist_nonneg.trans hP'
  have hsq : (κ : ℝ) * D ^ 2 ≤ δ ^ 2 := by
    rw [← hsum]
    exact pow_le_pow_left₀ dist_nonneg hP' 2
  have w336326 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hs0 : 0 < √(κ : ℝ) := Real.sqrt_pos.2 w336326
  have hD0 : 0 ≤ D := dist_nonneg
  have w137697 : D * √(κ : ℝ) ≤ δ := by
    refine (pow_le_pow_iff_left₀ (by positivity) w522544 two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt w336326.le, mul_comm]
    exact hsq
  show D ≤ δ / √(κ : ℝ)
  rw [le_div_iff₀ hs0]
  exact w137697

end w920300.v359527
