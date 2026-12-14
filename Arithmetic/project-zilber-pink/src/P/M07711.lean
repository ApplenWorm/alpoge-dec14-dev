module
public import P.M91243

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w767748
open w357961 w357961.w080701 w903466 w883580 w883580.Field

theorem w411140 {ν : Type} {G : ν → Type} {X : ∀ γ, w131897 → G γ} (hX : Loc fun o γ => X γ o)
    {Γ : Type} {Z : w131897 → Γ} (S : Finset ν) (w512847 : w704569 Z (fun o (γ : S) => X γ o)) : Loc Z := by
  obtain ⟨J, w513829⟩ := hX
  exact ⟨J, fun ω ω' h => w512847 ω ω' (funext fun γ => congrFun (w513829 h) γ.1)⟩

theorem w350076 [DecidableEq v642603] {ν : Type} {G : ν → Type} {X : ∀ γ, w131897 → G γ} (g : w328301)
    (I : ν → Finset v642603) (hI : ∀ γ, DependsOn (w205776 g (X γ)) (I γ : Set v642603)) {Γ : Type} {Z : w131897 → Γ}
    (S : Finset ν) (w512847 : w704569 Z (fun o (γ : S) => X γ o)) :
    DependsOn (w205776 g Z) ((S.biUnion I : Finset v642603) : Set v642603) := by
  intro ω ω' h
  apply w512847
  funext γ
  apply hI γ.1
  intro n hn
  exact h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨γ.1, γ.2, hn⟩))

theorem w161493 [DecidableEq v642603] {ν : Type} {I : ν → Finset v642603}
    (hIp : Pairwise fun a b => Disjoint (I a) (I b)) {S S' : Finset ν} (hS : Disjoint S S') :
    Disjoint (S.biUnion I) (S'.biUnion I) := by
  rw [Finset.disjoint_biUnion_left]
  intro γ hγ
  rw [Finset.disjoint_biUnion_right]
  intro δ hδ
  exact hIp fun e => Finset.disjoint_left.mp hS hγ (e ▸ hδ)

theorem w764265 {ν : Type} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, w131897 → G γ} (hX : w369767 fun o γ => X γ o) {κ : Type} [Fintype κ] {Γ : κ → Type}
    (Z : ∀ α, w131897 → Γ α) (S : κ → Finset ν) (hS : Pairwise fun α β => Disjoint (S α) (S β))
    (w512847 : ∀ α, w704569 (Z α) (fun o (γ : S α) => X γ o)) : w380137 Z := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (w834876.mp hX).2.w731748
  have hloc : ∀ α, Loc (Z α) := fun α => w411140 hX.1 (S α) (w512847 α)
  have hg : w380137 fun α => w205776 g (Z α) :=
    w063112.w902886 (I := fun α => (S α).biUnion I)
      (fun α => w350076 g I hI (S α) (w512847 α))
      (fun a b hab => w161493 hIp (hS hab))
  have ht : Loc (fun o α => Z α o) := by
    obtain ⟨J, w513829⟩ := hX.1
    exact ⟨J, fun ω ω' h => funext fun α => w512847 α _ _ (funext fun γ => congrFun (w513829 h) γ.1)⟩
  refine ⟨hloc, fun c => ?_⟩
  have e1 := w063112.w846984 ht g c
  have h1 : (fun ω => ∀ α, Z α ω = c α) = fun ω => (fun o α => Z α o) ω = c :=
    funext fun ω => propext ⟨fun h => funext h, fun h α => congrFun h α⟩
  have h2 : (fun ω => ∀ α, w205776 g (Z α) ω = c α) = fun ω => w205776 g (fun o α => Z α o) ω = c :=
    funext fun ω => propext ⟨fun h => funext h, fun h α => congrFun h α⟩
  rw [h1, ← e1, ← h2, hg.2 c]
  exact Finset.prod_congr rfl fun α _ => w063112.w846984 (hloc α) g (c α)

theorem w549661 {ν : Type} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, w131897 → G γ} (hX : w369767 fun o γ => X γ o) {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ}
    {S S' : Finset ν} (hS : Disjoint S S') (w512847 : w704569 Z (fun o (γ : S) => X γ o))
    (hZ' : w704569 Z' (fun o (γ : S') => X γ o)) : Indep Z Z' := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (w834876.mp hX).2.w731748
  have h := (w188743 (w350076 g I hI S w512847) (w350076 g I hI S' hZ')
    (w161493 hIp hS)).w205776 g⁻¹
  have hinv : ∀ {T : Type} (Y : w131897 → T), w205776 g⁻¹ (w205776 g Y) = Y := fun Y => by
    funext ω
    show Y (g.1.symm ((g⁻¹).1.symm ω)) = Y ω
    congr 1
    simp [Equiv.Perm.inv_def]
  rwa [hinv, hinv] at h

end w883580.Field.v690086.w993584.w767748
