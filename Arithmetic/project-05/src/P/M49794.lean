module
public import P.M82168

@[expose] public section

namespace w387988.w902596

private theorem w043436 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem w401341 (n : ℕ) :
    Nat.findGreatest (fun k => 2 ^ k ≤ n) n = Nat.log 2 n := by
  rw [Nat.findGreatest_eq_iff]
  refine ⟨Nat.log_le_self 2 n, fun h => Nat.pow_log_le_self 2 ?_, fun k hk _ w999132 => ?_⟩
  · rintro rfl
    simp at h
  · exact hk.not_ge (Nat.le_log_of_pow_le one_lt_two w999132)

theorem w553206 : Primrec (Nat.log 2) :=
  (Primrec.nat_findGreatest (p := fun n k => 2 ^ k ≤ n) Primrec.id
    (Primrec.nat_le.comp (w043436.comp (Primrec.const 2) Primrec.snd) Primrec.fst)).of_eq
    w401341

theorem w267775 : Primrec₂ w379068 :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (w043436.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
      (Primrec.succ.comp Primrec.fst))

theorem w289104 :
    Primrec fun t : ℕ × ℕ × ℕ => w334092 t.1 t.2.1 t.2.2 := by
  have hd : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hL : Primrec fun t : ℕ × ℕ × ℕ => w379068 t.2.1 t.2.2 :=
    w267775.comp hd (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp hL
      (Primrec.nat_mul.comp (Primrec.const 3) (w043436.comp (Primrec.const 256) hd)))
    (w553206.comp (w043436.comp (Primrec.nat_mul.comp
      (w043436.comp Primrec.fst (Primrec.const 2)) (w043436.comp hL (Primrec.const 9))) hd))

theorem w529706 : Primrec₂ w198190 := by
  have hk : Primrec fun t : ℕ × ℕ => 6 * (t.2 + 1) :=
    Primrec.nat_mul.comp (Primrec.const 6) (Primrec.succ.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 13)
      (Primrec.nat_mul.comp (Primrec.const 6) (w553206.comp Primrec.fst)))
    (w043436.comp (Primrec.nat_mul.comp (Primrec.const 8)
      (w043436.comp hk (Primrec.succ.comp (w043436.comp (Primrec.const 2) hk)))) hk)

theorem w873142 {K : ℕ → ℕ} (hK : Computable K) :
    Computable₂ fun e M : ℕ => w334092 (K (2 * e + 3)) (e + 2) M := by
  have he : Primrec fun t : ℕ × ℕ => 2 * t.1 + 3 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 3)
  have hd : Primrec fun t : ℕ × ℕ => t.1 + 2 :=
    Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  have ht : Computable fun t : ℕ × ℕ => (K (2 * t.1 + 3), t.1 + 2, t.2) :=
    (hK.comp he.to_comp).pair (hd.to_comp.pair Computable.snd)
  exact (w289104.to_comp.comp ht).of_eq fun _ => rfl

theorem w586470 (K : ℕ) : Computable (w198190 K) :=
  (w529706.comp (Primrec.const K) Primrec.id).to_comp

end w387988.w902596
