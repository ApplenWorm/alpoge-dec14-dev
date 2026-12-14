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
  refine (Fintype.sum_of_injective s (Function.LeftInverse.injective h) _ _ (fun b hb => ?_) fun y => ?_).symm
  · rw [w689352 fun e => hb ⟨r b, e.symm⟩, zero_mul]
  · rw [h, w147641 rfl, one_mul]

namespace w308973
variable {𝓛 : w412838} {p : w308973 𝓛} {w : v188849 𝓛.T × (𝓛.w376745 ⊕ Fin 𝓛.w342685) → w689164 (𝓛.l + 1)}

lemma w606241 (s : F) (γ : 𝓛.w141995) (sg : 𝓛.w421579) :
    p.w615379 s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = v777704 (sg = p.v600458 w s) *
      v777704 (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.w900430 w (Fin.cons s j) (g, .inr r)) := by
  rw [w615379, w123454]
  refine w279204 ⟨fun h => ⟨?_, fun g j => (h g j).2⟩, fun h g j => ⟨fun q => ?_, h.2 g j⟩⟩
  · funext g k; exact (h g k.2).1 k.1
  · rw [h.1]; rfl

def tags (β : v188849 𝓛.T → 𝓛.w836223 × v188849 (𝓛.l + 1) → F) (t : v188849 𝓛.T × Fin 𝓛.w816339) : w689164 (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma w678355 (κ : v188849 𝓛.T → Fin 𝓛.k₀ → F) (β : v188849 𝓛.T → 𝓛.w836223 × v188849 (𝓛.l + 1) → F) :
    p.w887237 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (v777704 (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.w900430 w (Fin.cons 0 j) (g, .inr r)) *
        v777704 (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.w900430 w (Fin.cons 1 j) (g, .inr r))) =
    v777704 (β = p.w427330 w (tags β)) * v777704 (∀ t, p.w049990 (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  rw [w887237, w123454, w123454, w123454]
  refine w279204 ⟨fun ⟨h, h0, h1⟩ => ⟨?_, fun t ht => funext fun j => (h t.1 j).1 t.2 ht⟩, fun ⟨h, hz⟩ => ?_⟩
  · funext g ⟨k, j⟩
    obtain r | r | a := k
    · rw [← Fin.cons_self_tail j]
      rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) (j 0) with e | e <;> rw [e]
      exacts [h0 g _ r, h1 g _ r]
    · rfl
    · exact (h g j).2 a
  · exact ⟨fun g j => ⟨fun r hr => congrFun (hz (g, r) hr) j, fun a => congrFun (congrFun h g) (.inr (.inr a), j)⟩,
      fun g j r => congrFun (congrFun h g) (.inl r, _), fun g j r => congrFun (congrFun h g) (.inl r, _)⟩

lemma w142215 (hp : p.v364617) (hψ : p.w048932) (E : (𝓛.w102026 → F) → w654877) {y : v188849 𝓛.T × Fin 𝓛.w816339 → w689164 (𝓛.l + 1)}
    {γ : 𝓛.w141995} (hγ : ∀ g k, γ g (.inr k) = p.w427330 w y g k) :
    ∏ c, 𝓛.v382616 (w174206 E) (p.w321856 c (γ, (𝓛.w919249 c (p.v600458 w 0)).1, (𝓛.w919249 c (p.v600458 w 1)).1)) =
      ∏ j, E (p.w247121 w y j) := by
  simp only [w689948 hp hψ hγ, w174206, Fintype.prod_prod_type]
  exact prod_comm

lemma w713389 (hp : p.v364617) (hψ : p.w048932) (E : (𝓛.w102026 → F) → w654877) (κ : v188849 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : v188849 𝓛.T → 𝓛.w836223 × v188849 (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.w421579,
      p.w887237 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.w615379 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.w615379 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.v382616 (w174206 E) (p.w321856 c (fun g => Sum.elim (κ g) (β g),
            (𝓛.w919249 c (sg c.castSucc)).1, (𝓛.w919249 c (sg c.succ)).1)) *
          v777704 ((𝓛.w919249 c (sg c.castSucc)).2 = (𝓛.w919249 c (sg c.succ)).2) = p.val E w := by
  refine (sum_congr rfl fun β _ => ?_).trans (w597370 (p.w427330 w) tags (fun _ => rfl) fun y =>
    v777704 (∀ t, p.w049990 (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.w247121 w y j))
  have w706694 := 𝓛.w304020 (p.v600458 w 0) (p.v600458 w 1) fun c a b =>
    𝓛.v382616 (w174206 E) (p.w321856 c (fun g => Sum.elim (κ g) (β g), a, b))
  have w521530 : v777704 (β = p.w427330 w (tags β)) * ∏ j, E (p.w247121 w (tags β) j) = v777704 (β = p.w427330 w (tags β)) *
      ∏ c, 𝓛.v382616 (w174206 E) (p.w321856 c (fun g => Sum.elim (κ g) (β g),
        (𝓛.w919249 c (p.v600458 w 0)).1, (𝓛.w919249 c (p.v600458 w 1)).1)) := by
    by_cases h : β = p.w427330 w (tags β)
    · rw [w142215 hp hψ E fun g k => congrFun (congrFun h g) k]
    · rw [w689352 h, zero_mul, zero_mul]
  rw [mul_left_comm, w521530, ← mul_assoc, mul_comm (v777704 _) (v777704 _), ← w678355 κ β, ← w706694, mul_sum]
  refine sum_congr rfl fun sg _ => ?_
  simp only [w606241, Sum.elim_inr]
  ring
end w308973

end
end w357961.v810778
