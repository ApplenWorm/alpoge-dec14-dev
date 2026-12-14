import P.M22394

noncomputable section

namespace w439130.w824234

open MvPolynomial V.w052580 w906534

theorem w175587 : w906534 := by
  intro hC hE
  exact {
    comp := fun {_ _ _ _ _ f} ⟨c, hc, w573381⟩ hf => ⟨fun a => c (f a), hc.comp hf, fun a => w573381 (f a)⟩
    var := fun {_ _ f} hf => ⟨fun a => [(false, [f a])], by fun_prop, fun a => by simp [v107705.val]⟩
    int := fun {_ _ f} hf => ⟨fun a => List.replicate (f a).toNat (false, []) ++ List.replicate (-f a).toNat (true, []),
      by fun_prop, fun a => by
        rw [w887634]
        obtain ⟨n, h | h⟩ := Int.eq_nat_or_neg (f a) <;> simp [v107705.val, List.sum_replicate, h]⟩
    add := fun ⟨c, hc, w144612⟩ ⟨d, hd, w672845⟩ => ⟨fun a => c a ++ d a, by fun_prop, fun a => by
      rw [w215723 hC, w144612, w672845]⟩
    sub := fun ⟨c, hc, w144612⟩ ⟨d, hd, w672845⟩ => ⟨fun a => v107705.v121055 (c a) (d a), by fun_prop, fun a => by
      rw [w606434 hC, w144612, w672845]⟩
    mul := fun ⟨c, hc, w144612⟩ ⟨d, hd, w672845⟩ => ⟨fun a => v107705.mul (c a) (d a), by fun_prop, fun a => by
      rw [w254328 hC, w144612, w672845]⟩
    ite := fun {_ _ _ _ b _} hb ⟨c, hc, w144612⟩ ⟨d, hd, w672845⟩ => ⟨fun a => if b a then c a else d a,
      w823596.w686899.v947633 hb hc hd, fun a => by dsimp only; split_ifs <;> simp [w144612, w672845]⟩
    sum := fun {_ _ n _} hn ⟨c, hc, w144612⟩ => ⟨fun a => (List.range (n a)).flatMap fun i => c (a, i), by fun_prop,
      fun a => by rw [w584438, w183978]; simp only [w144612]⟩
    prod := fun {_ _ n _} hn ⟨c, hc, w144612⟩ => ⟨fun a => w566154 (List.range (n a)) fun i => c (a, i), by fun_prop,
      fun a => by rw [w267589 hC, w316434]; simp only [w144612]⟩
    subst := fun ⟨c, hc, w144612⟩ ⟨d, hd, w672845⟩ => ⟨fun a => w392222 (c a) fun i => d (a, i), by fun_prop,
      fun a => by rw [w813402 hC]; simp only [w672845]; rw [w748205 hC, w144612]; rfl⟩
    det := fun {_ _ n _} hn ⟨c, hc, w144612⟩ => ⟨fun a => w392222 (w645077 (n a))
      (fun k => c (a, (Nat.unpair k).1, (Nat.unpair k).2)), by fun_prop, fun a => by
        rw [w813402 hC]
        simp only [w144612]
        rw [w748205 hC, w605613 hC, w630204, AlgHom.map_det]
        congr 1
        ext i j
        simp [Nat.unpair_pair]⟩
    isZero := fun ⟨c, hc, w144612⟩ => ComputablePred.computable_iff.2 ⟨fun a => v107705.v450230 (c a),
      w980051.comp hc, funext fun a => propext (by rw [w975827 hC, w144612])⟩
    deriv := w769044
    size := by
      show Computable fun c : v107705 => (c.map fun m => m.2.length + 1).sum
      fun_prop
    bounded := fun c v w573381 => w702040 c v w573381
    enumerate := v433469 hC hE }

end w439130.w824234
