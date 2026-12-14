import P.M63155

namespace w439130.w906888
open NumberField Polynomial w357961 w439130.D v896959

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem w947723 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem w042137 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem w040872 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem v100079 (hf : Computable f) (c : ℕ) : Computable fun a => f a ^ c :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf (Computable.const c)

private theorem w004186 (c : ℕ) : Computable fun _ : α => c := Computable.const c
end

private theorem w801120 : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.factorial_succ, ← ih]

private theorem v679732 : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
private theorem v769625 : Computable fun p : ℕ × ℕ => p.2 := Computable.snd

private theorem w306052 {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun p => f p ^ g p :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem w546449 : Computable fun p : ℕ × ℕ => p.1 + p.2 + 2 :=
  w947723 (w947723 v679732 v769625) (w004186 2)

private theorem w611790 : Computable fun p : ℕ × ℕ => w117922 p.1 p.2 := by
  unfold w117922 v989661 w439130.D.w355979
  exact w947723 (w947723 (w947723 (w040872 (w040872 (w040872 (w004186 8) v679732) (v100079 v769625 2)) (w947723 (w040872 v679732 v769625) (w004186 2)))
    (w040872 (w040872 (w004186 2) v679732) (w042137 v769625 (w004186 1)))) (w040872 (w040872 (w004186 100) (v100079 v679732 2)) (v100079 v769625 4))) (w004186 5)

private theorem w417665 :
    Computable fun p : ℕ × ℕ => w579948 p.1 p.2 0 := by
  have hN1 : Computable fun p : ℕ × ℕ => p.2 * (p.2 + 1) := w040872 v769625 (w947723 v769625 (w004186 1))
  have hbase : Computable fun p : ℕ × ℕ => (p.2 + 1) * (p.2 + 2) * (p.1 * p.2 + 1) ^ 2 :=
    w040872 (w040872 (w947723 v769625 (w004186 1)) (w947723 v769625 (w004186 2))) (v100079 (w947723 (w040872 v679732 v769625) (w004186 1)) 2)
  unfold w579948
  exact w947723 (w040872 (w801120.to_comp.comp v769625) (w306052 hbase hN1)) hN1

private theorem w470088 : Computable fun p : ℕ × ℕ => w998672 p.1 p.2 := by
  unfold w998672
  exact w040872 (w947723 w417665 (w004186 1)) (w040872 (w004186 64) (v100079 w546449 8))

private theorem w852019 : Computable fun p : ℕ × ℕ => w712640 p.1 p.2 := by
  unfold w712640
  exact w040872 (w004186 64) (v100079 w546449 8)

private theorem w332537 : Computable fun p : ℕ × ℕ => w916409 p.1 p.2 := by
  unfold w916409
  exact v100079 w546449 24

private theorem w936498 : Computable fun p : ℕ × ℕ => w124985 p.1 p.2 := by
  unfold w124985
  exact v100079 w546449 24

private theorem w604246 : Computable fun p : ℕ × ℕ => w639034 p.1 p.2 := by
  unfold w639034
  exact w947723 w332537 w936498

private theorem w926386 : Computable fun p : ℕ × ℕ => w826041 p.1 p.2 := by
  unfold w826041
  exact v100079 w546449 16

private theorem w532359 {cm w729349 cd cp : ℕ → ℕ → ℕ} {B : ℕ → ℕ}
    (hm : Computable fun p : ℕ × ℕ => cm p.1 p.2) (hq : Computable fun p : ℕ × ℕ => w729349 p.1 p.2)
    (hd : Computable fun p : ℕ × ℕ => cd p.1 p.2) (hp : Computable fun p : ℕ × ℕ => cp p.1 p.2)
    (hB : Computable B) : Computable fun p : ℕ × ℕ => w305037 cm w729349 cd cp B p.1 p.2 := by
  have hk := w611790
  unfold w305037
  exact w040872 (w040872 (w040872 (w040872 (w040872 (w004186 8) hk) (w947723 hm (w004186 1))) (w947723 hq (w004186 1)))
    (w947723 (w947723 hd hp) (w004186 1))) (w947723 (hB.comp hk) (w004186 1))

theorem w398155 {B : ℕ → ℕ} (hB : Computable B) :
    Computable fun p : ℕ × ℕ => w768112 B p.1 p.2 := by
  unfold w768112
  exact w532359 w470088 w852019 w604246
    w926386 hB

theorem w946947 {B : ℕ → ℕ} (hB : Computable B) :
    Computable fun p : ℕ × ℕ => 9 * w768112 B p.1 p.2 * (w768112 B p.1 p.2).factorial := by
  have hc := w398155 hB
  exact w040872 (w040872 (w004186 9) hc) (w801120.to_comp.comp hc)

private theorem w988441 {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    Computable fun δ : ℕ => ∑ N ∈ Finset.range (δ + 1), g δ N := by
  have h : Computable fun δ : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + g δ y) (δ + 1) :=
    Computable.nat_rec (w947723 Computable.id (w004186 1)) (w004186 0)
      (w947723 (Computable.snd.comp Computable.snd) (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine h.of_eq fun δ => ?_
  induction δ + 1 with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]

theorem w366074 {B : ℕ → ℕ} (hB : Computable B) :
    Computable (w975576 (w768112 B)) := by
  have hc := w398155 hB
  have hg : Computable₂ fun δ N : ℕ => w768112 B (28 * δ ^ 9) N :=
    (hc.comp (Computable.pair (w040872 (w004186 28) (v100079 Computable.fst 9)) Computable.snd)).to₂
  unfold w975576
  exact w040872 (w040872 (w004186 4) (v100079 (w947723 Computable.id (w004186 2)) 216)) (w947723 (w988441 hg) (w004186 1))

end w439130.w906888
