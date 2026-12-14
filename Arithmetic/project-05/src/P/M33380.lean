import P.M83964
import P.M19983

namespace w439130.D

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem w042137 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem w801120 : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem w286963 (hf : Computable f) : Computable fun a => (f a).factorial :=
  w801120.to_comp.comp hf
end

private theorem v679732 : Computable fun q : ℕ × ℕ × ℕ => q.1 := Computable.fst
private theorem v769625 : Computable fun q : ℕ × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
private theorem v505063 : Computable fun q : ℕ × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd

private theorem w811237 : Computable fun q : ℕ × ℕ × ℕ => v989661 q.1 q.2.1 := by
  unfold v989661 w355979
  exact w947723 (w040872 (w040872 (w040872 (w004186 8) v679732) (v100079 v769625 (w004186 2))) (w947723 (w040872 v679732 v769625) (w004186 2)))
    (w040872 (w040872 (w004186 2) v679732) (w042137 v769625 (w004186 1)))

private theorem w442312 : Computable fun q : ℕ × ℕ × ℕ => w579948 q.1 q.2.1 q.2.2 := by
  unfold w579948
  exact w947723 (w040872 (w286963 v769625) (v100079 (w040872 (w040872 (w947723 v769625 (w004186 1)) (w947723 v769625 (w004186 2)))
    (v100079 (w947723 (w040872 v679732 v769625) (w004186 1)) (w004186 2))) (w040872 v769625 (w947723 v769625 (w004186 1))))) (w040872 v769625 (w947723 v769625 (w004186 1)))

private theorem w235744 : Computable fun q : ℕ × ℕ × ℕ => w943011 q.1 q.2.1 q.2.2 := by
  unfold w943011
  exact w947723 v505063 (w040872 v769625 (w040872 v679732 (w042137 v769625 (w004186 1))))

private theorem w002447 : Computable fun q : ℕ × ℕ × ℕ => w639024 q.1 q.2.1 q.2.2 := by
  unfold w639024
  exact w040872 (w947723 (w040872 v679732 v769625) (w004186 2)) (w947723 (w947723 w235744 v505063) (w004186 2))

private theorem w515412 : Computable fun q : ℕ × ℕ × ℕ => w722248 q.1 q.2.1 := by
  unfold w722248
  exact w947723 (w040872 v769625 (w042137 (w040872 v679732 v769625) (w004186 1))) (w040872 v769625 (w040872 v679732 (w042137 v769625 (w004186 1))))

private theorem w736859 : Computable fun q : ℕ × ℕ × ℕ => w392837 q.1 q.2.1 := by
  unfold w392837
  exact w040872 (w040872 (w004186 64) (v100079 (w947723 v769625 (w004186 1)) (w004186 6))) (v100079 (w947723 (w040872 v679732 v769625) (w004186 1)) (w004186 4))

private theorem w990472 : Computable fun q : ℕ × ℕ × ℕ => w561450 q.1 q.2.1 := by
  unfold w561450
  exact w947723 (w040872 (w947723 (w042137 v769625 (w004186 1)) (w004186 1)) (w947723 (w040872 v679732 v769625) (w004186 1)))
    (w040872 (w947723 (w040872 (w004186 2) v769625) (w004186 1)) (w947723 (w040872 (w040872 (w004186 2) v679732) v769625) (w004186 1)))

private theorem w637478 : Computable fun q : ℕ × ℕ × ℕ => w843190 q.1 q.2.1 := by
  unfold w843190
  exact w947723 (w040872 (w947723 (w042137 v769625 (w004186 1)) (w004186 1)) (w947723 (w040872 v679732 v769625) (w004186 1)))
    (w040872 (w947723 (w042137 v769625 (w004186 1)) (w004186 1)) (w947723 (w040872 v679732 v769625) (w004186 1)))

private theorem w622154 : Computable fun q : ℕ × ℕ × ℕ => w450743 q.1 q.2.1 q.2.2 := by
  unfold w450743
  have h3 : Computable fun q : ℕ × ℕ × ℕ => (3 * q.2.1 + 1) * (3 * q.1 * q.2.1 + 1) :=
    w040872 (w947723 (w040872 (w004186 3) v769625) (w004186 1)) (w947723 (w040872 (w040872 (w004186 3) v679732) v769625) (w004186 1))
  have h2 : Computable fun q : ℕ × ℕ × ℕ => (2 * q.2.1 + 1) * (2 * q.1 * q.2.1 + 1) :=
    w040872 (w947723 (w040872 (w004186 2) v769625) (w004186 1)) (w947723 (w040872 (w040872 (w004186 2) v679732) v769625) (w004186 1))
  exact w947723 (w040872 (w040872 v505063 (w947723 h3 w990472)) (w947723 (w947723 (w947723 w736859 h3) w990472) (w004186 3)))
    (w040872 (w040872 v505063 (w947723 h2 w637478)) (w947723 (w947723 (w947723 w736859 h2) w637478) (w004186 3)))

theorem w756413 : w432278 := by
  intro w729349 w173639
  have hr := w442312
  have hm : Computable fun q : ℕ × ℕ × ℕ => w998672 w579948 q.1 q.2.1 q.2.2 := by
    unfold w998672
    exact w947723 (w947723 (w947723 (w040872 hr (w947723 (w947723 (w004186 1) v769625) w002447)) (w004186 1)) w235744) w002447
  have h1 : Computable fun q : ℕ × ℕ × ℕ =>
      w528330 (w998672 w579948) w729349 q.1 q.2.1 q.2.2 := by
    unfold w528330
    exact w947723 hm (w040872 w173639 (w947723 hm (w004186 1)))
  have hg : Computable fun q : ℕ × ℕ × ℕ => w713290 w579948 q.1 q.2.1 q.2.2 := by
    unfold w713290
    exact w040872 (w040872 v505063 (w947723 (w040872 (w004186 2) w515412) (w004186 2)))
      (w947723 (w947723 (w040872 hr (w947723 (w947723 (w947723 (w040872 v679732 v769625) v769625) v679732) (w004186 6))) (w040872 (w004186 2) w515412)) (w004186 3))
  have h3 : Computable fun q : ℕ × ℕ × ℕ => w639034 (w713290 w579948) w450743 q.1 q.2.1 q.2.2 := by
    unfold w639034
    exact w947723 hg w622154
  have h5 : Computable fun q : ℕ × ℕ × ℕ => w712640 w579948 q.1 q.2.1 q.2.2 := by
    unfold w712640
    exact w040872 v505063 (w947723 (w947723 (w004186 1) (w040872 (w004186 4) (w040872 v769625 (w040872 v679732 (w042137 v769625 (w004186 1))))))
      (w040872 (w004186 2) (w040872 hr (w947723 v769625 (w004186 1)))))
  unfold w961348 w316249
  exact w040872 (w040872 (w947723 h1 (w004186 1)) (w947723 (w947723 h3 h5) (w004186 1))) (w947723 (w040872 (w004186 4) w811237) (w004186 4))

end w439130.D
