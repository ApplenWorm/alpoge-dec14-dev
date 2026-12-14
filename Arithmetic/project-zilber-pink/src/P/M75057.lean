import P.M17472
import P.M63434
import P.M25418
import P.M02019

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w882135
open w581521 Matrix w399838.w060607
open w399838.K (w601798 w219439 w779472 w946645 o097893)
open w581521.LT.M (v208099 w842049 w356247 w256488 w208015)
variable {F G : Sc} {R n r : ℕ} {L : w148367 n} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w644784 (g : w265480 F) {β : Type} [v405338 ℂ β] {S : Unit × β → Prop} (b : w524132 R) (c : v811181 ℂ β ≤ R ∧ w671894 R S) {x} (hx : S ((), x)) :
    ∃ y, S ((), y) ∧ w436018 ℂ (F R) y :=
  have z : ∀ R, v811181 ℂ Unit ≤ R := fun _ => Fintype.card_empty.trans_le (Nat.zero_le _)
  let ⟨y, p, q⟩ := (K.v783589.w180934 Unit β R b (z _) c.1 _ c.2 () () x hx).1
  ⟨y, p, fun j => w758391 (K.v783589.w761550.1 Unit β _ (w693945.w641148 b) (z _) (w693945.v381367 c.1) () y (fun j => j.elim) q j) (w693945.w400815.le.trans (w476376 (F := F) g R))⟩
section
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 400000
theorem w466454 (g : w265480 F) (s : w812906 R L) (c : Fintype.card ι ≤ R) {e f : Fin r → w295602 n ℂ} {X Y : Fin r → Matrix ι ι ℂ}
    (h : ∀ i, w734571 R (e i) ∧ w734571 R (f i)) (h' : ∀ i, w943200 R (X i) ∧ w943200 R (Y i)) :
    v811181 ℂ (Fin n → Matrix ι ι ℂ) ≤ F^[30] R ∧ w671894 (F^[30] R) fun p : Unit × (Fin n → Matrix ι ι ℂ) =>
      (∀ i, ∑ k, e i k • p.2 k = X i ∧ ∑ k, f i k • p.2 k = Y i) ∧ (∀ x y : w295602 n ℂ, ∑ k, (ad L ℂ x *ᵥ y) k • p.2 k =
        (∑ k, x k • p.2 k) * (∑ k, y k • p.2 k) - (∑ k, y k • p.2 k) * ∑ k, x k • p.2 k) ∧
      ∀ x : w295602 n ℂ, (∀ i, ad L ℂ x *ᵥ e i = 0 ∧ ad L ℂ x *ᵥ f i = 0) → ∑ k, x k • p.2 k = 0 := by
  have b := s.1
  have := K.v783589.w303121.w601798 g b
  have : w219439 (w601798 g b) n 0 := ⟨s.2.1⟩
  have : w219439 (w601798 g b) (Fintype.card ι) 0 := ⟨c⟩
  have : ∀ k, w779472 ℂ (w601798 g b) ((L.c k).map (Int.cast : ℤ → ℂ)) 0 := fun k => ⟨fun y => w511838 (s.2.2 k y.1 y.2.1) (w583709 b)⟩
  have : ∀ i, w779472 ℂ (w601798 g b) (e i) 0 := fun i => ⟨fun y => (h i).1 y.1⟩
  have : ∀ i, w779472 ℂ (w601798 g b) (f i) 0 := fun i => ⟨fun y => (h i).2 y.1⟩
  have : ∀ i, w779472 ℂ (w601798 g b) (X i) 0 := fun i => ⟨fun y => (h' i).1 y.1 y.2.1⟩
  have : ∀ i, w779472 ℂ (w601798 g b) (Y i) 0 := fun i => ⟨fun y => (h' i).2 y.1 y.2.1⟩
  unfold ad
  exact ⟨o097893 (w601798 g b) _ 30, w946645 (w601798 g b) 30⟩
omit [DecidableEq ι] in
theorem w894971 (g : w265480 F) (b : w524132 R) (c : Fintype.card ι ≤ R) {a : Fin r → ℂ} (h : w734571 R a) (o : ι) (T : ι → ι → Fin r → Prop) :
    v811181 ℂ (ι → ℂ) ≤ F^[30] R ∧ w671894 (F^[30] R) fun p : Unit × (ι → ℂ) => p.2 o = 1 ∧ ∀ m m' i, T m m' i → p.2 m' * a i = p.2 m := by
  have := K.v783589.w303121.w601798 g b
  have : w219439 (w601798 g b) (Fintype.card ι) 0 := ⟨c⟩
  have : ∀ i, w779472 ℂ (w601798 g b) (a i) 0 := fun i => ⟨fun _ => h i⟩
  exact ⟨o097893 (w601798 g b) _ 30, w946645 (w601798 g b) 30⟩
end
theorem w460362 (h : w961495 F G) (pj : w785210 F) : w916794 G := fun D E r A P R s cm sp w085426 => by
  have g := h.1
  have sl := (w428210.1 s).1
  obtain ⟨r1, c1, -⟩ := pj D R _ E r A ⊤ P sl (mem_connectedComponentIn D.mem) cm sp
  obtain ⟨t, o, w130284, Q, val, z, hh⟩ := w356247 P D.mem cm w085426
  have c : Fintype.card t ≤ F R := (Fintype.card_coe t).trans_le (w130284.trans ((w693945.w857491 (j := 0) s.1 (w583709 s.1) (r1.trans sl.2.1)).trans (w476376 (F := F) g R)))
  have em : ∀ i, w943200 (F R) (w842049 t i) := fun i p q => by
    rw [w842049, of_apply]; split_ifs; exacts [w428646 (w774495 (F := F) g s.1), w031921 (w583709 (w774495 (F := F) g s.1))]
  obtain ⟨X, ⟨x1, w838305, w862646⟩, w023185⟩ := w644784 g (w244288 g s.1 31) (w466454 g (sl.mono (w389279 (F := F) g R)) c (Y := fun i => (w842049 t i)ᵀ) (sp.mono (w389279 (F := F) g R)).2
    fun i => ⟨em i, fun p q => em i q p⟩) (x := fun k => Q.ρ (Pi.single k 1)) (by
      simp only [← w208015 Q.ρ]; exact ⟨val, Q.lie, z⟩)
  obtain ⟨y, w223984, y2⟩ := w644784 g (w244288 g s.1 32) (w894971 g (w244288 g s.1 2) (c.trans (w389279 (F := F) g _)) (a := fun i => -P.c i)
    (fun i => w060798 (F := F) g (w774495 (F := F) g s.1) (c1 i)) ⟨0, o⟩ fun m m' i => m'.1 = m.1 + Pi.single i 1) ((hh _).2 rfl)
  have u : ∀ k, F (F^[k] R) = F^[k + 1] R := fun k => (Function.iterate_succ_apply' F k R).symm
  refine ⟨t, ⟨0, o⟩, Q, c.trans (h.v858917 R 1), fun m => (hh y).1 w223984 ▸ w758391 (y2 (m, ())) ((u 32).trans_le (h.v858917 R 33)), fun k p q => ?_⟩
  rw [← w256488 P D.mem cm (ρ := Fintype.linearCombination ℂ X) w838305 Q.lie (fun i => ⟨(x1 i).1.trans (val i).1.symm,
    (x1 i).2.trans (val i).2.symm⟩) (fun x a => (w862646 x a).trans (z x a).symm), Fintype.linearCombination_apply_single, one_smul]
  exact w758391 (w023185 (k, p, q, ())) ((u 31).trans_le (h.v858917 R 32))

end w399838.w424436.w882135
