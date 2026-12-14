module
public import P.M99419
public import P.M30376

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma w597370 {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → w654877) :
    ∑ b, v777704 (b = s (r b)) * f (r b) = ∑ y, f y := by
  symm
  refine Fintype.sum_of_injective s (fun a b e => by simpa [h] using congrArg r e) _ _ (fun b hb => ?_) (fun y => ?_)
  · rw [w689352 (fun e => hb ⟨_, e.symm⟩), zero_mul]
  · rw [h, w147641 rfl, one_mul]

namespace w308973
variable {𝓛 : w412838} {p : w308973 𝓛} {w : v188849 𝓛.T × (𝓛.w376745 ⊕ Fin 𝓛.w342685) → w689164 (𝓛.l + 1)}

lemma w606241 (s : F) (γ : 𝓛.w141995) (sg : 𝓛.w421579) :
    p.w615379 s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = v777704 (sg = p.v600458 w s) *
      v777704 (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.w900430 w (Fin.cons s j) (g, .inr r)) := by
  rw [w123454]; apply w279204
  simp only [funext_iff, v600458, w900430, Prod.forall]
  exact ⟨fun h => ⟨fun g a b j => (h g j).1 a b, fun g j r => (h g j).2 r⟩,
    fun h g j => ⟨fun a b => h.1 g a b j, fun r => h.2 g j r⟩⟩

def tags (β : v188849 𝓛.T → 𝓛.w836223 × v188849 (𝓛.l + 1) → F) (t : v188849 𝓛.T × Fin 𝓛.w816339) : w689164 (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma w678355 (κ : v188849 𝓛.T → Fin 𝓛.k₀ → F) (β : v188849 𝓛.T → 𝓛.w836223 × v188849 (𝓛.l + 1) → F) :
    p.w887237 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (v777704 (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.w900430 w (Fin.cons 0 j) (g, .inr r)) *
        v777704 (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.w900430 w (Fin.cons 1 j) (g, .inr r))) =
    v777704 (β = p.w427330 w (tags β)) * v777704 (∀ t, p.w049990 (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  simp only [w887237, w123454]
  apply w279204
  constructor
  · rintro ⟨hb, h0, h1⟩
    refine ⟨funext fun g => funext fun ⟨k, j⟩ => ?_, fun t ht => funext fun j => (hb t.1 j).1 t.2 ht⟩
    rcases k with r | r | a
    · show β g (.inl r, j) = p.w900430 w j (g, .inr r)
      rw [← Fin.cons_self_tail j]
      rcases @w506225 Val.v509967 (j 0) with h | h <;> rw [h]
      exacts [h0 _ _ _, h1 _ _ _]
    · rfl
    · exact (hb g j).2 a
  · rintro ⟨hβ, ht⟩
    refine ⟨fun g j => ⟨fun r hr => congrFun (ht (g, r) hr) j, fun a => ?_⟩, fun g j r => ?_, fun g j r => ?_⟩ <;>
      exact (congrFun (congrFun hβ g) _).trans rfl

lemma w142215 (hp : p.v364617) (hψ : p.w048932) (E : (𝓛.w102026 → F) → w654877) {y : v188849 𝓛.T × Fin 𝓛.w816339 → w689164 (𝓛.l + 1)}
    {γ : 𝓛.w141995} (hγ : ∀ g k, γ g (.inr k) = p.w427330 w y g k) :
    ∏ c, 𝓛.v382616 (w174206 E) (p.w321856 c (γ, (𝓛.w919249 c (p.v600458 w 0)).1, (𝓛.w919249 c (p.v600458 w 1)).1)) =
      ∏ j, E (p.w247121 w y j) := by
  simp only [w689948 hp hψ hγ, w174206]
  rw [Fintype.prod_prod_type]; simp only [Fintype.prod_prod_type]
  exact Finset.prod_comm

lemma w713389 (hp : p.v364617) (hψ : p.w048932) (E : (𝓛.w102026 → F) → w654877) (κ : v188849 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : v188849 𝓛.T → 𝓛.w836223 × v188849 (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.w421579,
      p.w887237 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.w615379 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.w615379 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.v382616 (w174206 E) (p.w321856 c (fun g => Sum.elim (κ g) (β g),
            (𝓛.w919249 c (sg c.castSucc)).1, (𝓛.w919249 c (sg c.succ)).1)) *
          v777704 ((𝓛.w919249 c (sg c.castSucc)).2 = (𝓛.w919249 c (sg c.succ)).2) = p.val E w := by
  change _ = ∑ y, v777704 (∀ t, p.w049990 (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.w247121 w y j)
  rw [← w597370 (p.w427330 w) tags (fun y => rfl)
    (fun y => v777704 (∀ t, p.w049990 (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.w247121 w y j))]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← mul_assoc, ← w678355 κ β]
  trans ∑ sg : Fin (𝓛.H + 2) → 𝓛.w421579, (p.w887237 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (v777704 (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.w900430 w (Fin.cons 0 j) (g, .inr r)) *
        v777704 (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.w900430 w (Fin.cons 1 j) (g, .inr r)))) *
      (v777704 (sg 0 = p.v600458 w 0) * v777704 (sg (.last _) = p.v600458 w 1) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.v382616 (w174206 E) (p.w321856 c (fun g => Sum.elim (κ g) (β g),
            (𝓛.w919249 c (sg c.castSucc)).1, (𝓛.w919249 c (sg c.succ)).1)) *
          v777704 ((𝓛.w919249 c (sg c.castSucc)).2 = (𝓛.w919249 c (sg c.succ)).2))
  · refine Finset.sum_congr rfl fun sg _ => ?_
    rw [w606241, w606241]; simp only [Sum.elim_inr]; ring
  rw [← Finset.mul_sum, 𝓛.w304020 (p.v600458 w 0) (p.v600458 w 1)
    (fun c o o' => 𝓛.v382616 (w174206 E) (p.w321856 c (fun g => Sum.elim (κ g) (β g), o, o'))), w678355 κ β]
  by_cases h : β = p.w427330 w (tags β)
  · rw [w142215 hp hψ E (fun g k => congrFun (congrFun h g) k)]
  · rw [w689352 h]; ring
end w308973

end
end w357961.v810778
