module
public import P.M26089

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

private theorem w354371 (m m' : w574215 g → ℤ) :
    w474517 (m + m') = w474517 m + w474517 m' := by
  simp [w474517, Finset.sum_add_distrib]

private theorem w744768 (M d d' : ℕ) (m m' : w574215 g → ℤ) (x : w594081 g → ℂ) :
    w410844 M (d + d') (m + m') x = w410844 M d m x * w410844 M d' m' x := by
  simp only [w410844, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem w395818.mul {L : Subfield ℂ} {M : ℕ} {F G : w034115 g} (hF : w395818 L M F)
    (hG : w395818 L M G) : w395818 L M (F * G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hF⟩ := hF
  obtain ⟨J, d', m', b, hb, hm', w539228, hG⟩ := hG
  refine ⟨I × J, fun p => d p.1 + d' p.2, fun p => m p.1 + m' p.2, fun p => a p.1 * b p.2,
    fun p => L.mul_mem (ha p.1) (hb p.2), fun p => (hm p.1).add (hm' p.2), fun D B => ?_, fun x => ?_⟩
  · refine ((hfin D B).prod (w539228 D B)).subset ?_
    rintro ⟨i, j⟩ ⟨hd, ht⟩
    dsimp only at hd ht
    rw [w354371] at ht
    have h1 := w177965 (hm i)
    have h2 := w177965 (hm' j)
    simp only [Set.mem_prod, Set.mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · obtain ⟨w203289, w392273⟩ := hF x
    obtain ⟨w417284, w688451⟩ := hG x
    have key : ∀ p : I × J, a p.1 * b p.2 * w410844 M (d p.1 + d' p.2) (m p.1 + m' p.2) x.1 =
        a p.1 * w410844 M (d p.1) (m p.1) x.1 * (b p.2 * w410844 M (d' p.2) (m' p.2) x.1) := by
      intro p
      rw [w744768]
      ring
    simp only [key]
    refine ⟨?_, w392273.mul_norm w688451⟩
    have w573381 : (F * G).1 x = F.1 x * G.1 x := rfl
    rw [w573381, ← w203289.tsum_eq, ← w417284.tsum_eq, tsum_mul_tsum_of_summable_norm w392273 w688451]
    exact (summable_mul_of_summable_norm w392273 w688451).hasSum

end w439130.w611278
