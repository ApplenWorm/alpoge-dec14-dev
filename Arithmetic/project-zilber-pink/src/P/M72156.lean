import P.M25418
import P.M63421

set_option autoImplicit false
noncomputable section
namespace w399838.w682172
open w581521 w581521.w260135 w581521.w260135.W Matrix w581521.L w399838.K
open w581521.Lie (w059037)

section
variable {s : Sc} {i j n : ℕ} {α ι : Type} [v405338 ℂ α] [Fintype ι] [w219439 s n 0] {x : α → w295602 n ℂ}
theorem w375250 {S S' : w884241.W → α → Prop} (h : w673381 w884241 s S i) (h' : w673381 w884241 s S' i) : w673381 w884241 s (fun w a => S w a ∧ S' w a) i :=
  (w673381.v873474 (h := h) (h' := h')).up
variable [h : v921748 ℂ s x i]
instance w597092 {r : α → Fin n → Matrix ι ι ℂ} [v921748 ℂ s r j] : v921748 ℂ s (fun a => Fintype.linearCombination ℂ (r a) (x a)) (max i j + 2) :=
  have : w219439 s (v811181 ℂ α) i := ⟨h.c⟩
  (inferInstance : v921748 ℂ s (fun a => ∑ k, x a k • r a k) _).up
instance w495767 {L : w148367 n} [c : w779472 ℂ s (fun k => (L.c k).map (Int.cast : ℤ → ℂ)) 1] : v921748 ℂ s (fun a => ad L ℂ (x a)) (i + 3) :=
  have : w219439 s (v811181 ℂ α) i := ⟨h.c⟩
  have := v921748.const (α := α) (h := c)
  (w597092 (r := fun _ k => (L.c k).map (Int.cast : ℤ → ℂ))).up
instance w532288 {A : α → w427199 n ℂ} [v921748 ℂ s A j] : w673381 w884241 s (fun _ a => x a ∈ w595371 (A a)) (max i j + 4) :=
  have : w219439 s (v811181 ℂ α) i := ⟨h.c⟩
  (inferInstance : w673381 w884241 s (fun _ a => A a *ᵥ x a = 0) _).up
end

set_option synthInstance.maxSize 99999 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 4000000 in
theorem w911113 (s : Sc) [w439279 w884241 s] {n c₀ : ℕ} {L : w148367 n} {ι : Type} [Fintype ι] [DecidableEq ι] (h1 : n ≤ s.R)
    (h2 : ∀ i j k, |L.c i j k| ≤ s.R) (h3 : Fintype.card ι ≤ s.R) (h4 : c₀ ≤ s.R) : w497769 (s.v836415 99) (w760293 c₀ L ι) := by
  have : w219439 s n 0 := ⟨h1⟩
  have : w219439 s (Fintype.card ι) 0 := ⟨h3⟩
  have z : ∀ m : ℤ, |m| ≤ s.R → w219439 s m.natAbs 0 := fun m h => ⟨Int.ofNat_le.1 ((Int.natCast_natAbs m).trans_le h)⟩
  have : w779472 ℂ s (fun k => (L.c k).map (Int.cast : ℤ → ℂ)) 1 :=
    ⟨fun y => (w779472.int (K := ℂ) (E := ℂ) (h := z _ (h2 y.1 y.2.1 y.2.2.1))).al y.2.2.2⟩
  have := fun m : Finset.Icc (-c₀ : ℤ) c₀ => z m.1 ((abs_le.2 (Finset.mem_Icc.1 m.2)).trans (Int.ofNat_le.2 h4))
  clear z
  suffices w673381 w884241 s (fun O a => w760293 c₀ L ι O.1 a) 99 from this.h
  simp only [w760293]
  iterate 8 refine w673381.ex (h := ?_)
  simp only [w056596, w922546, Lie.Sub, w059037, w697109, w055914, w231743, w853093, w669806, w536022, w997872, w046264, Submodule.mem_sup, w891079]
  repeat' refine w375250 ?_ ?_
  all_goals exact w673381.up inferInstance (by decide)

theorem w309973 (w296653 : w570464) {F : ℕ → ℕ} (g : w265480 F) : w775187 (w733626 F) := fun _ _ _ _ _ _ _ b => have := w296653.w601798 g b; w911113 (w601798 g b)
theorem w535881 (w296653 : w570464) : w775187 (A 99) := fun _ _ _ _ _ _ _ b => have := w296653.w975141 b; w911113 (w975141 b)
theorem w155326 (w093127 : w006804) (v2 : w486047) (w296653 : w570464) : w001338 (A 100) :=
  (w160363 w093127 v2 (w053395 99) (w535881 w296653)).mono fun R => (Function.iterate_add_apply _ 1 99 R).ge
theorem w922042 (w093127 : w006804) (v2 : w486047) (w296653 : w570464) {F : ℕ → ℕ} (g : w265480 F) : w001338 (w733626 (w733626 F)) :=
  w973498 w093127 v2 ⟨g.mono.iterate 99, fun R => (g.le R).trans (Function.id_le_iterate_of_id_le (fun x =>
    (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) 9 x).trans (g.le x)) 98 _)⟩ (w309973 w296653 g)

end w399838.w682172
