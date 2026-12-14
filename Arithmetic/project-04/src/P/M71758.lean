import P.M86467
import P.M74950
import P.M98665
import P.M15044
import P.M29224
import P.M11575
import P.M37790
import P.M09790
import P.M74373
import P.M62411
import P.M72097

namespace w439130.v518328

open V.w618655 w705092 w705092.w374723

theorem w850483 {G₀ G : ℕ → ℕ} (h₀ : w767388 G) (w797214 : ∀ b, G₀ b ≤ G b) (v : w534333.w622430 G₀) :
    w855058 (w126701^[11] G) fun H => w040174 H ∧ w237607 H := by
  have t := w818269 (h₀.w812168 3) fun _ h => w673938 _ _ ⟨h₀, h⟩
  have le := fun b => ((w797214 b).trans (h₀.w375972 0 3 b)).trans ((h₀.w812168 3).w464388 b)
  have w310868 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[11] G = f (f (f (f (f (f (f (f (f^[3] G)))))))) := fun _ => rfl
  rw [w310868]
  generalize w126701 (w126701^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.w126701.w126701.w126701.w126701
  have up := fun b => (((h₄.w464388 b).trans (h₄.w126701.w464388 b)).trans (h₄.w126701.w126701.w464388 b)).trans
    (h₄.w126701.w126701.w126701.w464388 b)
  have small := Cone.w034197 t w374723.w652370 Cone.w652370
  have w727006 := (((t.w727006.next h₄).next h₄.w126701).next h₄.w126701.w126701).next h₄.w126701.w126701.w126701
  generalize w126701 (w126701 (w126701 (w126701 H))) = K at h₈ up small w727006
  have w233073 := h₈.w858901 0 fun _ h => w516400 G₀ _ _ (fun b => (le b).trans (up b)) h (w727006.at h₈ 0) v
  have w942729 := h₈.w858901 1 fun _ h => w256781 _ _ h (w727006.at h₈ 1) (small.at h₈ 1)
  have w574703 := (h₈.w858901 2 fun _ h => w961487 _ _ h (w233073.at h₈ 2) (w942729.at h₈ 2)).next h₈
  have h₉ := h₈.w126701
  have w870656 := (w727006.next h₈).at h₉ 0
  have tr := h₉.w126701.w858901 0 fun _ h => w755020 _ _ _ h₉ h w870656
    (w315120 _ _ (w533254 t.lift t.etale t.dual t.ext _ h₉ w870656)) (w574703.at h₉ 0)
  exact fun H' h => ⟨((w574703.next h₉).next h₉.w126701) H' h, (tr.next h₉.w126701) H' h⟩

theorem v940478 : w451509 := by
  have eq : const = w126701^[11] w534333.w704379 := by
    rw [const, w534333.w704379, V.w214750.w888625, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (w126701^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact w109543 _ ih
  have h := w850483 (G := w534333.w704379) (v262029.w374723.w410618.w394067.1.w812168 3) (fun _ => le_rfl)
    w534333.v940478.2.2.1
  rw [w451509, eq]
  exact ⟨all _ w534333.v940478.2.1 11, h _ fun _ => le_rfl⟩

end w439130.v518328
