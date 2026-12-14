module
public import P.M36468
public import P.M88508
public import P.M84920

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

lemma w379299.elim [Val] {ι κ I : Type} {T s α : ℕ} [Fintype κ] {Φ : I → (v188849 T → ι ⊕ κ → F) → w654877}
    {Ψ : I → (v188849 T → ι → F) → w654877} (h : w379299 s α Φ) (G : I → (v188849 T → ι → F) → v188849 T → κ → F)
    (e : ∀ i x b, Φ i (fun g => Sum.elim (x g) (b g)) = v777704 (b = G i x) * Ψ i x) : w379299 (card κ + s) α Ψ :=
  h.v078602.mono le_rfl le_rfl fun i x => by simp only [e]; exact w967944 (G i x) fun _ => Ψ i x

namespace w249114
variable (𝓛 : w412838)

abbrev w486039 := (𝓛.w376745 ⊕ Fin 𝓛.w342685) × v188849 (𝓛.l + 1)
abbrev w452882 := Fin 𝓛.k₀ ⊕ 𝓛.w836223 × v188849 (𝓛.l + 1)
abbrev w809819 := Fin (𝓛.H + 1 + 1) × 𝓛.w376745 × v188849 𝓛.l
abbrev w076845 := Fin (𝓛.H + 1) × 𝓛.w189078 ⊕ 𝓛.w376745 × Fin 𝓛.b ⊕ Fin 𝓛.w816339
abbrev w772616 := (w486039 𝓛 ⊕ w452882 𝓛 ⊕ w809819 𝓛) ⊕ w076845 𝓛

variable {𝓛}

def v923614 (p : w308973 𝓛) (g : v188849 𝓛.T) : w076845 𝓛 → F :=
  Sum.elim (fun k => p.w556193 k.1 g k.2) (Sum.elim (fun k => p.v233583 (g, k.1) k.2)
    fun r => v777704 (p.w049990 (g, .inr (.inl (r, false))) ≠ none))
def w918597 (s : F) (w : v188849 𝓛.T → w486039 𝓛 → F) : 𝓛.w421579 := fun g k => w g (.inl k.1, Fin.cons s k.2)
def w148901 (w : v188849 𝓛.T → w486039 𝓛 → F) (a : v188849 𝓛.T × Fin 𝓛.w342685) : w689164 (𝓛.l + 1) := fun j => w a.1 (.inr a.2, j)
def w228768 (u : v188849 𝓛.T → w809819 𝓛 → F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.w421579 := fun g k => u g (e, k)
def w006535 (p : w308973 𝓛) (w : v188849 𝓛.T → w486039 𝓛 → F) (γ : 𝓛.w141995) (u : v188849 𝓛.T → w809819 𝓛 → F) (g : v188849 𝓛.T) : w772616 𝓛 → F :=
  Sum.elim (Sum.elim (w g) (Sum.elim (γ g) (u g))) (v923614 p g)

def w212009 (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.w376745 × Fin 𝓛.b ⊕ (𝓛.w376745 ⊕ 𝓛.w376745 ⊕ Fin 𝓛.w392597) × v188849 𝓛.l → w772616 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma w866789 [V : Val] {c : ℕ} (hn : 𝓛.w508093 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (v188849 𝓛.T → w772616 𝓛 → F) → w654877, w851932 (c * card 𝓛.w376745 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : w308973 𝓛, p.v364617 → ∀ w γ u, Θ (w006535 p w γ u) = p.w615379 s γ (w918597 s w) (w228768 u e) := by
  obtain ⟨Θ, hΘ, w573381⟩ := hn (v188849 𝓛.l)
  refine ⟨fun x => Θ fun g k => x g (w212009 s e k), w322627 (w851932.lift (by let _ : Val := Val.v509967; exact w673907 hΘ fun k => w843220.v910903 (w212009 s e k)))
    (by simp) fun x => rfl, fun p ok w γ u => ?_⟩
  have hk : (fun (o : v188849 𝓛.T × 𝓛.w376745) t => w006535 p w γ u o.1 (w212009 s e (.inl (o.2, t)))) = p.v233583 := rfl
  have hk' (o : v188849 𝓛.T × 𝓛.w376745) : (fun t => w006535 p w γ u o.1 (w212009 s e (.inl (o.2, t)))) = p.v233583 o := rfl
  show Θ (fun g k => w006535 p w γ u g (w212009 s e k)) = _
  rw [w573381 _ (fun c' => by simp only [hk']; exact w308973.w977340 hb ok c') (fun o => by rw [hk']; exact w308973.w424572 hb ok o)]
  rw [hk]
  refine w279204 (forall_congr' fun g => ?_)
  simp only [Sum.forall, forall_and]
  exact and_congr forall_comm forall_comm

lemma w070754 [V : Val] : ∃ Θ : (v188849 𝓛.T → w772616 𝓛 → F) → w654877, w851932 (2 ^ (𝓛.l + 1) * (𝓛.w816339 + 𝓛.w342685)) Θ ∧
    ∀ (p : w308973 𝓛) w γ u, Θ (w006535 p w γ u) = p.w887237 γ (w148901 w) := by
  let P : v188849 (𝓛.l + 1) × (Fin 𝓛.w816339 ⊕ Fin 𝓛.w342685) → (w772616 𝓛 → F) → Prop := fun j y => j.2.elim
    (fun r => y (.inr (.inr (.inr r))) ≠ 1 → y (.inl (.inr (.inl (.inr (.inr (.inl r), j.1))))) = 0)
    fun a => y (.inl (.inr (.inl (.inr (.inr (.inr a), j.1))))) = y (.inl (.inl (.inr a, j.1)))
  have hP : w516496 (2 ^ (𝓛.l + 1) * (𝓛.w816339 + 𝓛.w342685)) fun y => v777704 (∀ j, P j y) := by
    refine w550935 (w624417 (s := 1) fun j => ?_) (by simp)
    rcases j with ⟨j, r | a⟩
    · exact w722664 (w843220.v910903 _) (w843220.v910903 _) (w843220.v910903 (Sum.inr (Sum.inr (Sum.inr r)))) fun a b _ => a ≠ 1 → b = 0
    · exact w722664 (w843220.v910903 _) (w843220.v910903 _) (w843220.v910903 (Sum.inl (Sum.inl (Sum.inr a, j)))) fun a b _ => a = b
  refine ⟨fun x => ∏ g, v777704 (∀ j, P j (x g)),
    w322627 (w599661 (w609473 hP fun i => ((0 : v188849 𝓛.T), i))) le_rfl fun x => by simp only [add_zero], ?_⟩
  intro p w γ u
  have h1 (q : Prop) : (v777704 q : F) ≠ 1 ↔ ¬ q := by by_cases hq : q <;> simp [w147641, w689352, hq]
  dsimp only
  rw [w781523]
  refine w279204 (forall_congr' fun g => ?_)
  simp only [Prod.forall, Sum.forall, P, w006535, v923614, w148901, Sum.elim_inl, Sum.elim_inr, h1, ne_eq, not_not, forall_and]

def w974793 (c : Fin (𝓛.H + 1)) : 𝓛.w775528 ⊕ Bool × 𝓛.w609625 → w772616 𝓛 :=
  Sum.elim (Sum.elim (fun k => .inr (.inl (c, k))) (Sum.elim (fun k => .inl (.inr (.inl (.inr k))))
      fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c, k.2.1), k.2.2)))))
    fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c.succAbove k.2.1, k.2.2.1), k.2.2.2)))

lemma w815681 (p : w308973 𝓛) (w γ u) (c : Fin (𝓛.H + 1)) : (fun g i => w006535 p w γ u g (w974793 c i)) =
    v769418 (p.w321856 c (γ, (𝓛.w919249 c (w228768 u c.castSucc)).1, (𝓛.w919249 c (w228768 u c.succ)).1))
      (𝓛.w919249 c (w228768 u c.castSucc)).2 (𝓛.w919249 c (w228768 u c.succ)).2 := by
  funext g i
  rcases i with (k | k | ⟨_ | _, k⟩) | ⟨_ | _, k⟩ <;> rfl

end w249114

end
end w357961.v810778
