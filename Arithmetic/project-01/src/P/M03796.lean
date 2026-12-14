import P.M40018
import P.M90557
import P.M16656
set_option autoImplicit false

namespace w341306.w618655.w828684
open w419881.w688233 w419881.w351627
variable (K : w032377) {Γ : w632472} {p : Γ.α → ℕ}
include K
theorem v308409 {F : Γ.α → ℂ} (h : w193074 Γ F) : w193074 Γ fun a => (F a)⁻¹ := by
  have f : w193074 (Γ.w427383 fun _ => Unit) fun z => F z.1 := w485854 K (w454046 K Γ fun _ => Unit) h
  have s : w193074 (Γ.w427383 fun _ => Unit) fun z => z.2 () := (w156992 K (v098781 K Γ fun _ => Unit) (w685942 _ ()) :)
  exact v694194 (w179868 K (eq K (v665522 K f s) (v379739 K _)) (w464246 K (eq K f (v356603 K _)) (eq K s (v356603 K _)))) fun z => w136914 (z.2 ()) (F z.1)
theorem v964276 {F G : Γ.α → ℂ} (h : w193074 Γ F) (h' : w193074 Γ G) : w193074 Γ fun a => F a / G a := w789581 (v665522 K h (v308409 K h')) fun a => div_eq_mul_inv (F a) (G a)
theorem v508012 {n : Γ.α → ℕ} (h : w417231 Γ n) : w193074 Γ fun a => ((n a : ℤ) : ℂ) := K.w780666.2.1 Γ (fun a => (n a : ℤ)) (K.num.1 Γ n n h h).2.2.1
theorem w684590 (hp : w417231 Γ p) {u : ∀ a, Fin (p a) → ℂ} (h : w295602 Γ u) : w193074 Γ fun a => (Matrix.vandermonde (u a)).det := by
  have w := v653153 K Γ fun a => Fin (p a) × Fin (p a)
  obtain ⟨d1, d2⟩ := ((K.w698839 (Γ.w899098 fun a => Fin (p a) × Fin (p a)) (fun z => Fin (p z.1)) (fun z => Fin (p z.1)) fun _ => 0).2.2.2.2.1 fun z => z.2).1
    (v933449 K Γ fun a => Fin (p a) × Fin (p a))
  have a1 : w193074 (Γ.w899098 fun a => Fin (p a) × Fin (p a)) fun z => u z.1 z.2.2 - u z.1 z.2.1 := (w592866 K (w191004 K w h d2) (w191004 K w h d1) :)
  have a2 : w418122 (Γ.w899098 fun a => Fin (p a) × Fin (p a)) fun z => (z.2.1 : ℕ) + 1 ≤ z.2.2 := (w968726 K (w317951 K (w506766 K d1) (w685942 _ 1)) (w506766 K d2) :)
  have a3 : w193074 (Γ.w899098 fun a => Fin (p a) × Fin (p a)) fun z => if (z.2.1 : ℕ) + 1 ≤ z.2.2 then u z.1 z.2.2 - u z.1 z.2.1 else 1 :=
    (K.w780666.1 _ _ _ a1 (v379739 K _)).2.2.2.2.2 (fun z => (z.2.1 : ℕ) + 1 ≤ z.2.2) a2
  exact w789581 (v780494 K (w917920 K (w616670 K hp) (w616670 K hp)) a3) fun a => w985925 (u a)
theorem det (hp : w417231 Γ p) {M : ∀ a, Fin (p a) × Fin (p a) → ℂ} (h : w295602 Γ M) : w193074 Γ fun a => (Matrix.of fun i j => M a (i, j)).det := by
  have w := v653153 K Γ fun a => Fin (p a) → Fin (p a)
  have w' := v653153 K (Γ.w899098 fun a => Fin (p a) → Fin (p a)) fun s => Fin (p s.1)
  have i := v933449 K (Γ.w899098 fun a => Fin (p a) → Fin (p a)) fun s => Fin (p s.1)
  have d : w063846 ((Γ.w899098 fun a => Fin (p a) → Fin (p a)).w899098 fun s => Fin (p s.1)) (ι := fun r => Fin (p r.1.1)) fun r => r.1.2 r.2 :=
    (K.w698839 ((Γ.w899098 fun a => Fin (p a) → Fin (p a)).w899098 fun s => Fin (p s.1)) (fun r => Fin (p r.1.1)) (fun r => Fin (p r.1.1)) fun r => p r.1.1).2.2.2.2.2.1
      (fun r => r.1.2) (fun r => r.2) (w184345 K w' (v933449 K Γ fun a => Fin (p a) → Fin (p a)) :) i
  have d' : w063846 ((Γ.w899098 fun a => Fin (p a) → Fin (p a)).w899098 fun s => Fin (p s.1)) (ι := fun r => Fin (p r.1.1) × Fin (p r.1.1)) fun r => (r.2, r.1.2 r.2) := w237790 K i d
  have m : v838904 Γ ((Γ.w899098 fun a => Fin (p a) → Fin (p a)).w899098 fun s => Fin (p s.1)) fun r => r.1.1 := w871141 K w w'
  have hp' : w417231 (Γ.w899098 fun a => Fin (p a) → Fin (p a)) fun s => p s.1 := (w184345 K w hp :)
  have p0 := w191004 K m h (v := fun r => (r.2, r.1.2 r.2)) d'
  have a1 : w193074 (Γ.w899098 fun a => Fin (p a) → Fin (p a)) fun s => ∏ j, M s.1 (j, s.2 j) := (v780494 K (w616670 K hp') p0 :)
  have a2 : w193074 (Γ.w899098 fun a => Fin (p a) → Fin (p a)) fun s => (Matrix.vandermonde fun j => (((s.2 j : ℕ) : ℤ) : ℂ)).det :=
    w684590 K (Γ := Γ.w899098 fun a => Fin (p a) → Fin (p a)) (p := fun s => p s.1) hp' (u := fun s j => (((s.2 j : ℕ) : ℤ) : ℂ)) (v508012 K (w506766 K d) :)
  have a3 : w193074 Γ fun a => (Matrix.vandermonde fun j : Fin (p a) => (((j : ℕ) : ℤ) : ℂ)).det :=
    w684590 K hp (u := fun a j => (((j : ℕ) : ℤ) : ℂ)) (v508012 K (w506766 K (v933449 K Γ fun a => Fin (p a))) :)
  have t : w568236 Γ fun a => Fin (p a) → Fin (p a) := ((K.w698839 Γ (fun a => Fin (p a)) (fun a => Fin (p a)) p).2.2.1 (w616670 K hp)).2.1 hp
  exact w789581 (v964276 K (w942729 K t (v665522 K a1 a2)) a3) fun a => v409239 (M a)
end w341306.w618655.w828684

open w419881.w688233 w419881.w351627 in
theorem w341306.w618655.w857470 : w032377 → w341306.w618655.w803312 := fun K =>
  ⟨fun _ _ _ h h' => ⟨w179868 K h h', v825352 K h h'⟩, fun _ _ _ h h' => ⟨w828684.v308409 K h, w828684.v964276 K h h'⟩,
    fun _ _ _ _ t => ⟨fun _ h => (w758238 K t h :), fun _ h => (w604243 K t h :)⟩, fun _ _ _ hp h => w828684.det K hp h⟩
