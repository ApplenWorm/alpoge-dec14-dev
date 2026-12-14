module
public import P.M69870
public import P.M01645
public import P.M09271

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)

theorem w591728 {m : ℕ} (E : σ → w131897 → ZMod m) {i j i' j' : σ} (hi'i : i' ≠ i) (w574242 : i' ≠ j)
    (w200045 : j' ≠ i) (s χ : ZMod m) :
    w026286 (w026286 E i' j' χ) i j s = w026286 (w026286 E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [w026286, Function.update_of_ne hi'i.symm, Function.update_of_ne w574242.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [w026286, Function.update_of_ne hi'i, Function.update_of_ne w200045]
    · simp [w026286, Function.update_of_ne hα, Function.update_of_ne hα']

theorem w296797 (hb : ∀ α, w849085 n (b α)) {i' j' : σ} (hi'j' : i' ≠ j') (w917417 : b i' = b j')
    (χ : ZMod (p ^ n)) (E : σ → w131897 → ZMod (p ^ n)) (hE : w369767 fun ω α => E α ω) :
    Cone.v896483 S n b (fun ω α => w026286 E i' j' χ α ω) = Cone.v896483 S n b (fun ω α => E α ω) := by
  have key := Cone.w682671 S hb hi'j' 0 (fun m μ _ => by simp [w917417]) 1 χ hE
  convert key using 2
  funext ω α
  by_cases hα : α = i'
  · subst hα; simp [w026286]
  · simp [w026286, Function.update_of_ne hα]

theorem w113014 (hb : ∀ α, w849085 n (b α)) {i j i' j' : σ} (hij : i ≠ j) (hi'i : i' ≠ i) (w574242 : i' ≠ j) (w200045 : j' ≠ i)
    (w223493 : j' ≠ j) (hi'j' : i' ≠ j') (w917417 : b i' = b j') (χ : ZMod (p ^ n)) (E : σ → w131897 → ZMod (p ^ n))
    (hE : w369767 fun ω α => E α ω) :
    (w369767 fun ω α => w026286 E i' j' χ α ω) ∧
      Cone.v896483 S n b (fun ω α => w026286 E i' j' χ α ω) = Cone.v896483 S n b (fun ω α => E α ω) ∧
      ∀ s : ℤ, w839212 S n b (w026286 E i' j' χ) i j s = w839212 S n b E i j s := by
  refine ⟨w259887 hi'j' hE χ, w296797 S b hb hi'j' w917417 χ E hE, fun s => ?_⟩
  unfold w839212
  rw [w591728 E hi'i w574242 w200045]
  exact w296797 S b hb hi'j' w917417 χ _ (w259887 hij hE _)

theorem w966332 (hb : ∀ α, w849085 n (b α)) {i j : σ} (hij : i ≠ j) (qs : List (σ × σ × ZMod (p ^ n)))
    (hoff : ∀ q ∈ qs, q.1 ≠ i ∧ q.1 ≠ j ∧ q.2.1 ≠ i ∧ q.2.1 ≠ j) (w917417 : ∀ q ∈ qs, b q.1 = b q.2.1)
    (hdisj : (qs.flatMap fun q => [q.1, q.2.1]).Nodup) (E : σ → w131897 → ZMod (p ^ n))
    (hE : w369767 fun ω α => E α ω) :
    let E' := qs.foldr (fun q F => w026286 F q.1 q.2.1 q.2.2) E
    (w369767 fun ω α => E' α ω) ∧ Cone.v896483 S n b (fun ω α => E' α ω) = Cone.v896483 S n b (fun ω α => E α ω) ∧
      ∀ s : ℤ, w839212 S n b E' i j s = w839212 S n b E i j s := by
  dsimp only
  induction qs with
  | nil => exact ⟨hE, rfl, fun _ => rfl⟩
  | cons q qs ih =>
    rw [List.flatMap_cons] at hdisj
    have hq : q.1 ≠ q.2.1 := by
      have h1 := (List.nodup_append.1 hdisj).1
      simpa using h1
    obtain ⟨hU, hM, hL⟩ := ih (fun r hr => hoff r (List.mem_cons_of_mem q hr))
      (fun r hr => w917417 r (List.mem_cons_of_mem q hr)) (List.nodup_append.1 hdisj).2.1
    obtain ⟨h1, h2, h3, h4⟩ := hoff q (List.mem_cons_self ..)
    obtain ⟨hU', hM', hL'⟩ := w113014 S b hb hij h1 h2 h3 h4 hq (w917417 q (List.mem_cons_self ..)) q.2.2 _ hU
    simp only [List.foldr_cons]
    exact ⟨hU', hM'.trans hM, fun s => (hL' s).trans (hL s)⟩

end w883580.Field
