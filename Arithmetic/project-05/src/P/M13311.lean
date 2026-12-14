module
public import P.M93280

@[expose] public section

namespace w439130.w409989.w451509

namespace w224257

theorem w329036 (a b : ℕ) : Computable fun j : ℕ => a * j + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

theorem w721221 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun j => f j * g j :=
  Primrec.nat_mul.to_comp.comp hf hg

end w224257

open w224257 in
theorem w957329 : w224257 := by
  intro K hK
  have hk : Computable fun j : ℕ => K (5 * j + 4) := hK.comp (w329036 5 4)
  have w053627 : Computable fun j : ℕ => K (5 * j + 4) * K (5 * j + 4) := w721221 hk hk
  have w963490 := w721221 w053627 w053627
  have h := w721221 (w721221 (Computable.const 16) w963490) (w329036 10 11)
  refine h.of_eq fun j => ?_
  simp only [w875030]
  ring

end w439130.w409989.w451509
