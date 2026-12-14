import P.M09621
import P.M63538
set_option autoImplicit false

namespace w419881.w056769

theorem w375114 (P : ℕ → E → Prop) (b : ℕ → ℕ) (h : w767388 id P) (hb : Primrec b) : w767388 id fun (k : ℕ) t => ∀ n < b k, P (k.pair n) t := by
  obtain ⟨φ, h⟩ := h
  refine ⟨.w876644 _ _ (v780494 hb) Primrec₂.right (.all φ), fun k t => ?_⟩
  simp only [w387038.v795985, Nat.unpair_pair, h, id]

theorem w389995 : w419881.w688233.w322740 := fun s => ⟨{
  G := w767388 id
  add := ⟨.w876644 _ _ .id w645499 .add, fun _ _ => eq_comm⟩
  mul := ⟨.w876644 _ _ .id w645499 .mul, fun _ _ => eq_comm⟩
  nat := fun p h => (w375114 (fun _ _ => False) _ ⟨.and .one (.not .one), fun _ _ => (and_not_self_iff _).symm⟩ (v157470 h).1).imp fun _ o k t => ((v157470 h).2 k).trans (o k t)
  not := fun _ ⟨φ, h⟩ => ⟨.not φ, fun k t => not_congr (h k t)⟩
  and := fun _ _ ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨.and φ ψ, fun k t => and_congr (h k t) (h' k t)⟩
  w876644 := fun _ g v ⟨φ, h⟩ hg w573381 => ⟨.w876644 g v hg w573381 φ, fun k t => h (g k) (t ∘ v k)⟩
  w375114 := w375114
  all := fun P b ⟨φ, h⟩ hb => ⟨.not (.ex (.and (.w876644 _ _ .id (Primrec₂.const 1) .add) (.not (.w876644 _ _ .id (w791532 hb) φ)))), fun k t =>
    (w386380 (m := w688233.w392675) (fun _ _ _ => rfl) b k (P k) t).trans (not_congr (exists_congr fun _ => and_congr Iff.rfl (not_congr (h k _))))⟩
  search := fun P ⟨φ, h⟩ => s (fun a => P (Nat.pair a.1 a.2)) ⟨φ, fun _ e => h _ e⟩ }⟩

end w419881.w056769
