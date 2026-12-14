import P.M12374
import P.M12325

namespace w439130.V.w214750
open w439130.E w439130.V.w618655

def w704379 : ℕ → ℕ := w126701^[9] fun b => ack (4 * b + 21) (b + 5)

theorem w330367 (h : w011933) : Computable w704379 := by
  have h₀ : Computable fun b => ack (4 * b + 21) (b + 5) := computable₂_ack.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 21)).to_comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp
  have all : ∀ i, Computable (w126701^[i] fun b => ack (4 * b + 21) (b + 5)) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact all 9

theorem w282072 (b : ℕ) : w842031 (w126701^[4] (w126701^[4] (w347205 w858269 w949398))) b ≤ ack (4 * b + 21) (b + 5) := by
  rw [w842031, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  refine ((w069405 w113907 _ b).trans (w120644 _ 5 b)).trans (ack_le_ack ?_ ?_) <;> omega

theorem w103863 (k : w997902) (s : w170867) (t : w198663) (base : w563477) (w505422 : w549571)
    (w166170 : w109773 w858269) (pass : w872128 w949398) : w236774 w704379 := by
  obtain ⟨h₀, hc⟩ := base w858269 w949398 w166170 pass
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  have hA := w282072
  have mono : Monotone fun b => ack (4 * b + 21) (b + 5) := fun _ _ h => ack_le_ack (by omega) (by omega)
  rw [w704379, nine]
  generalize w347205 w858269 w949398 = G at h₀ hc hA
  have w413949 : w855058 (w126701^[4] G) w771794 := fun _ h => w505422 _ _ ⟨h₀, h⟩ hc
  have loc := w894560 k s (h₀.w812168 4) (w059877 w413949)
  have h₈ := (h₀.w812168 4).w812168 4
  obtain ⟨hC, hle, -⟩ := t.w842031 s.mono _ h₈
  have good : w767388 fun b => ack (4 * b + 21) (b + 5) := ⟨mono, fun b => (hC.2 b).trans (hA b)⟩
  have free := w308749 k s t h₈ loc _ hA
  replace loc : w855058 (fun b => ack (4 * b + 21) (b + 5)) v349236 :=
    fun _ h => loc _ fun b => ((hle b).trans (hA b)).trans (h b)
  exact w846923 k t ((good.w812168 _).w812168 _) (w577203 (good.w812168 _) (w577203 good loc _) _)
    (w827446 k s t (good.w812168 _) (w577203 good loc _) (w510671 k s t good loc free))

end w439130.V.w214750
