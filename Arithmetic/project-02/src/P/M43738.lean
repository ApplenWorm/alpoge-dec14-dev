module

public import P.M36468
public import P.M88508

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
  h.v078602.mono le_rfl le_rfl fun i x => by
    simp only [e]
    exact w967944 (G i x) fun _ => Ψ i x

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

lemma w550579 (p : w308973 𝓛) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : v188849 𝓛.T × 𝓛.w376745) :
    w733006 (p.v233583 o) = (p.w049990 (o.1, .inl o.2)).elim 0 Fin.val ∧ w733006 (p.v233583 o) < 𝓛.H + 1 := by
  have h : (p.w049990 (o.1, .inl o.2)).elim 0 Fin.val < 𝓛.H + 1 := by
    cases p.w049990 (o.1, .inl o.2) with
    | none => exact Nat.succ_pos _
    | some c => exact c.2
  have e : w733006 (p.v233583 o) = _ := w042790 (h.trans_le hb)
  exact ⟨e, e ▸ h⟩

lemma w977340 {p : w308973 𝓛} (hp : p.v364617) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (c : Fin (𝓛.H + 1)) :
    #{o : v188849 𝓛.T × 𝓛.w376745 | w733006 (p.v233583 o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  refine le_trans (card_le_card fun o ho => ?_) (hp.2.2.2.2 c)
  rw [mem_filter, (w550579 p hb o).1] at ho
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [hd] at ho
  exact mem_filter.2 ⟨mem_univ _, hd.trans (congrArg some (Fin.ext ho.2))⟩

def w212009 (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.w376745 × Fin 𝓛.b ⊕ (𝓛.w376745 ⊕ 𝓛.w376745 ⊕ Fin 𝓛.w392597) × v188849 𝓛.l → w772616 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma w866789 [V : Val] {c : ℕ} (hn : 𝓛.w508093 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (v188849 𝓛.T → w772616 𝓛 → F) → w654877, w851932 (c * card 𝓛.w376745 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : w308973 𝓛, p.v364617 → ∀ w γ u, Θ (w006535 p w γ u) = p.w615379 s γ (w918597 s w) (w228768 u e) := by
  obtain ⟨Θ, h1, h2⟩ := hn (v188849 𝓛.l)
  refine ⟨fun x => Θ fun g i => x g (w212009 s e i), ?_, fun p hp w γ u => ?_⟩
  · refine v708981.mono (v708981.comp (f := fun x i => x (w212009 s e i)) (w851932.lift h1) fun _ => .v910903 _) (le_of_eq ?_)
    simp
  · have hk : ∀ o : v188849 𝓛.T × 𝓛.w376745,
        (fun t => w006535 p w γ u o.1 (w212009 s e (.inl (o.2, t)))) = p.v233583 o := fun _ => rfl
    refine (h2 (fun g i => w006535 p w γ u g (w212009 s e i)) (by simpa only [hk] using w977340 hp hb)
      fun o => by simpa only [hk] using (w550579 p hb o).2).trans (w279204 ?_)
    exact ⟨fun h g j => ⟨fun q => h g (.inl q) j, fun r => h g (.inr r) j⟩, fun h g q j => by
      cases q with
      | inl q => exact (h g j).1 q
      | inr r => exact (h g j).2 r⟩

lemma w070754 [V : Val] : ∃ Θ : (v188849 𝓛.T → w772616 𝓛 → F) → w654877, w851932 (2 ^ (𝓛.l + 1) * (𝓛.w816339 + 𝓛.w342685)) Θ ∧
    ∀ (p : w308973 𝓛) w γ u, Θ (w006535 p w γ u) = p.w887237 γ (w148901 w) := by
  have w427330 : ∀ k : 𝓛.w836223 × v188849 (𝓛.l + 1), w843220 fun x : w772616 𝓛 → F => x (.inl (.inr (.inl (.inr k)))) :=
    fun _ => .v910903 _
  have h := w624417 fun j : v188849 (𝓛.l + 1) => w782360
    (w624417 fun r : Fin 𝓛.w816339 => w722664 (w843220.v910903 (.inr (.inr (.inr r)))) (w427330 (.inr (.inl r), j))
      (w427330 (.inr (.inl r), j)) fun a b _ => a ≠ 1 → b = 0)
    (w624417 fun a : Fin 𝓛.w342685 => w722664 (w427330 (.inr (.inr a), j)) (w843220.v910903 (.inl (.inl (.inr a, j))))
      (w427330 (.inr (.inr a), j)) fun a b _ => a = b)
  refine ⟨_, v708981.mono (v708981.loc h) (by simp), fun p w γ u => ?_⟩
  rw [w781523]
  refine w279204 (forall₂_congr fun g j => and_congr_left' (forall_congr' fun r => imp_congr_left ?_))
  simp [w006535, v923614, w831236]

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
