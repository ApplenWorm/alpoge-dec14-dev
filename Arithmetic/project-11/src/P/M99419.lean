module

public import P.M16704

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

def w412838.v333374 (𝓛 : w412838) (w : v188849 𝓛.T × (𝓛.w376745 ⊕ Fin 𝓛.w342685) → w689164 (𝓛.l + 1))
    (y : v188849 𝓛.T × Fin 𝓛.w816339 → w689164 (𝓛.l + 1)) (n : 𝓛.w536022) : w689164 (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

lemma w988619 (s : F) {α : Type} (f : F → α) : cond (decide (s = 1)) (f 1) (f 0) = f s := by
  rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) s with rfl | rfl <;> simp

namespace w308973
variable {𝓛 : w412838} (p : w308973 𝓛) (w : v188849 𝓛.T × (𝓛.w376745 ⊕ Fin 𝓛.w342685) → w689164 (𝓛.l + 1))
  (y : v188849 𝓛.T × Fin 𝓛.w816339 → w689164 (𝓛.l + 1))

def w900430 (j : v188849 (𝓛.l + 1)) : v188849 𝓛.T × (𝓛.w376745 ⊕ Fin 𝓛.w392597) → F :=
  w043798 (fun _ => 1) (𝓛.ψ p.v233583) fun o => w (o.1, .inl o.2) j
def v600458 (s : F) : 𝓛.w421579 := fun g k => p.w900430 w (Fin.cons s k.2) (g, .inl k.1)
def w427330 (g : v188849 𝓛.T) (k : 𝓛.w836223 × v188849 (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.w900430 w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def w247121 (j : 𝓛.w236689) : 𝓛.w102026 → F := Sum.elim (p.w222901 j) fun s => (p.src j s.1).elim 0 (𝓛.v333374 w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.w141995}

lemma w944938 (hψ : p.w048932) (j : v188849 (𝓛.l + 1)) (o : v188849 𝓛.T × 𝓛.w376745) :
    p.w900430 w j (𝓛.ψ p.v233583 o) = w (o.1, .inl o.2) j := w351784 hψ.inj _ o

lemma w099413 (hψ : p.w048932) (hγ : ∀ g k, γ g (.inr k) = p.w427330 w y g k)
    (sl : (𝓛.w464435 × 𝓛.w812906) × v188849 (𝓛.l + 1) → F) {g : v188849 𝓛.T} {i : 𝓛.w779882} {n : 𝓛.w536022}
    (hi : p.v672741 c g i = some n) (li : ¬ i.isLeft) :
    𝓛.w312279 (p.w321856 c (γ, (𝓛.w919249 c (p.v600458 w 0)).1, (𝓛.w919249 c (p.v600458 w 1)).1) g) sl i = 𝓛.v333374 w y n := by
  funext j
  obtain s | q | r | u := i
  · simp at li
  · obtain ⟨o, ho, rfl⟩ := (w858636 hψ).1 hi
    have h := w988619 (j 0) fun s => p.w900430 w (Fin.cons s (Fin.tail j)) (g, .inl (c, q))
    rw [Fin.cons_self_tail] at h
    refine Eq.trans ?_ (h.trans (ho ▸ w944938 hψ j o))
    simp only [w412838.w312279, w321856, Sum.elim_inr, Sum.elim_inl]
    cases decide (j 0 = 1) <;> rfl
  · obtain ⟨o, ho, -, rfl⟩ := (w084184 hψ).1 hi
    refine (hγ g (.inl r, j)).trans ?_
    simp only [w427330, Sum.elim_inl, ← ho]
    exact w944938 hψ j o
  · obtain ⟨-, rfl⟩ := w503143.1 hi
    obtain r | a := u
    · exact hγ g (.inr (.inl r.1), j)
    · exact hγ g (.inr (.inr a), j)

lemma w212134 (hp : p.v364617) (hψ : p.w048932) (hγ : ∀ g k, γ g (.inr k) = p.w427330 w y g k)
    (sl : v188849 𝓛.T → (𝓛.w464435 × 𝓛.w812906) × v188849 (𝓛.l + 1) → F) {x : v188849 𝓛.T → 𝓛.w775528 → F}
    (hx : x = p.w321856 c (γ, (𝓛.w919249 c (p.v600458 w 0)).1, (𝓛.w919249 c (p.v600458 w 1)).1)) :
    w362597 (fun g (k : 𝓛.w779882 × ((Bool ⊕ 𝓛.w613442) ⊕ v188849 (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.w312279 (x g) (sl g) k.1)) =
    v777704 (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.v333374 w y n) := by
  subst hx
  rw [w362597, @w005883 Val.v509967]
  refine w279204 ((w550971 (fun i : v188849 𝓛.T × 𝓛.w779882 => p.v672741 c i.1 i.2) (fun i => i.2.isLeft) 𝓛.v775217
    𝓛.w594954 (𝓛.v333374 w y) (fun i => ?_) (fun i n hi => ?_) (fun i n hi => ?_)
    (fun i k n => w916104 hp hψ i k) (fun i n => w465088 hp hψ i)
    fun i n hi li => w099413 hψ hγ (sl i.1) hi li).trans ⟨fun h g s n hs => h (g, .inl s) n hs rfl, ?_⟩)
  · by_cases h : p.v672741 c i.1 i.2 = none <;> simp [w321856, w556193, h]
  · simp [w321856, w556193, hi]
  · funext k; simp [w321856, w556193, hi]
  · rintro h ⟨g, s | u⟩ n hi li
    · exact h g s n hi
    · simp at li

lemma w689948 (hp : p.v364617) (hψ : p.w048932) (hγ : ∀ g k, γ g (.inr k) = p.w427330 w y g k)
    (Φ : (v188849 𝓛.T → 𝓛.w464435 × 𝓛.w102026 → F) → w654877) :
    𝓛.v382616 Φ (p.w321856 c (γ, (𝓛.w919249 c (p.v600458 w 0)).1, (𝓛.w919249 c (p.v600458 w 1)).1)) =
      Φ fun g k => p.w247121 w y (g, c, k.1) k.2 := by
  let w268280 : v188849 𝓛.T → (𝓛.w464435 × 𝓛.w812906) × v188849 (𝓛.l + 1) → F :=
    fun g k => (p.src (g, c, k.1.1) k.1.2).elim 0 (𝓛.v333374 w y) k.2
  have w721173 : ∀ sl : v188849 𝓛.T → (𝓛.w464435 × 𝓛.w812906) × v188849 (𝓛.l + 1) → F,
      ((∀ g s j, p.w556193 c g (.inr (.inl s, .inl true)) = 0 → sl g (s, j) = 0) ∧
        ∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.v333374 w y n) ↔ sl = w268280 := fun sl => by
    constructor
    · rintro ⟨h0, h1⟩
      funext g ⟨s, j⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n <;> simp only [w268280, hs]
      · exact h0 g s j (by simp [w556193, w230439, hs])
      · exact congrFun (h1 g s n hs) j
    · rintro rfl
      refine ⟨fun g s j h => ?_, fun g s n hs => by simp only [w268280, hs]; rfl⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n
      · simp only [w268280, hs]; rfl
      · simp [w556193, w230439, hs] at h
  unfold w412838.v382616
  refine (sum_congr rfl fun sl _ => ?_).trans (w967944 w268280 fun sl => Φ fun g k =>
    k.2.elim (p.w222901 (g, c, k.1)) fun s => sl g ((k.1, s.1), s.2))
  rw [w212134 hp hψ hγ sl rfl, ← mul_assoc, w123454, ← w279204 (w721173 sl)]
  rfl
end w308973

end
end w357961.v810778
