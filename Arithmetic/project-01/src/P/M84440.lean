module
public import P.M22359

@[expose] public section

namespace w387988

private theorem w664831 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem w721908 {K : ℕ → ℕ} (hK : Computable K) {a : ℕ → ℕ}
    (ha : Primrec a) (e : ℕ) : Computable fun m => max (K (a m)) 1 ^ e := by
  have hmax : Primrec fun n : ℕ => max n 1 :=
    Primrec.nat_max.comp Primrec.id (Primrec.const 1)
  have w462571 : Primrec fun n : ℕ => max n 1 ^ e :=
    w664831.comp hmax (Primrec.const e)
  exact w462571.to_comp.comp (hK.comp ha.to_comp)

private theorem w150920 : Primrec w865801 := by
  show Primrec fun m => 36 * m + 40
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
    (Primrec.const 40)

private theorem w189473 : Primrec w108976 := by
  show Primrec fun m => 3 * m + 7
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.const 7)

private theorem w452222 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (w746527 K) := by
  show Computable fun m => 6 ^ 12 * 36 ^ 7 * max (K (w865801 m)) 1 ^ 7
  exact (Primrec.nat_mul.comp (Primrec.const (6 ^ 12 * 36 ^ 7)) Primrec.id).to_comp.comp
    (w721908 hK w150920 7)

theorem w760187 : w770824 := by
  intro K hK
  refine ⟨?_, ?_, w452222 hK, ?_, ?_, ?_, ?_⟩
  · exact w721908 hK w150920 3
  · exact w721908 hK w150920 7
  · show Computable fun X => w746527 K 0 * X ^ 7
    exact (Primrec.nat_mul.comp (Primrec.const (w746527 K 0))
      (w664831.comp Primrec.id (Primrec.const 7))).to_comp
  · show Computable fun m => 2 * max (K (w108976 m)) 1 + 8
    have h := w721908 hK w189473 1
    simp only [pow_one] at h
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 8)).to_comp.comp h
  · show Computable fun m => 3888 * max (K (w108976 m)) 1 ^ 2
    exact (Primrec.nat_mul.comp (Primrec.const 3888) Primrec.id).to_comp.comp
      (w721908 hK w189473 2)
  · show Computable fun m => (14 * m + 14) ^ 2 ^ (7 * m + 7) * w746527 K 0
    have hbase : Primrec fun m : ℕ => 14 * m + 14 :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 14) Primrec.id)
        (Primrec.const 14)
    have w354342 : Primrec fun m : ℕ => 2 ^ (7 * m + 7) :=
      w664831.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7) Primrec.id)
          (Primrec.const 7))
    exact (Primrec.nat_mul.comp (w664831.comp hbase w354342)
      (Primrec.const (w746527 K 0))).to_comp

end w387988
