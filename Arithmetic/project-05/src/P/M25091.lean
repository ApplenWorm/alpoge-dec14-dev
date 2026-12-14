module

public import P.M97127
public import P.M52225
import P.M10397
import P.M42771

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open v287062
structure w342987 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] :
    Type 1 where
  S : w456370 K (w921064 p)
  X : v287062 S.src.a
  X' : v287062 S.tgt.a
  w133764 : S.d.w891620 X X'
  B : w882689 X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.w619630 {S T : w456370 K (w921064 p)} (E : Ext S T) {X : v287062 S.src.a} {X' : v287062 S.tgt.a}
    (h : S.d.w891620 X X') : T.d.w891620 (X.w386463 E.i) (X'.w386463 E.i') :=
  ⟨by rw [f, f, w980612, w980612, E.comm]; exact congrArg _ h.1,
   by rw [v287062.h, v287062.h, w779975, w779975, E.comm]; exact congrArg _ h.2⟩
namespace w342987
variable (σ : w342987 K p)
@[reducible] def push {T : w456370 K (w921064 p)} (E : Ext σ.S T) : w342987 K p :=
  ⟨T, σ.X.w386463 E.i, σ.X'.w386463 E.i', E.w619630 σ.w133764, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def v757872 : w342987 K p := ⟨σ.S.v163401 (v918804 p), σ.X.v757872, σ.X'.v757872, σ.w133764.v757872, σ.B.v757872 σ.S.tgt.one⟩
structure v753664 (Y : v287062 σ.S.src.a) (γ : w354910 (p := p)) : Prop where
  compat : v874542 σ.X Y
  w133764 : σ.S.d.w891620 Y (σ.B.w740982 γ)
theorem w807959 (l : ℝ≥0) : σ.v753664 (l • σ.X) (.const l) :=
  ⟨by simpa only [v287062.v660773] using σ.X.w863753.smul 1 l,
    (σ.w133764.smul l).congr ⟨rfl, rfl⟩ ⟨(σ.B.w721083 l).1.symm, (σ.B.w721083 l).2.symm⟩⟩
theorem v753664.push {σ : w342987 K p} {Y γ} (h : σ.v753664 Y γ) {T} (E : Ext σ.S T) : (σ.push E).v753664 (Y.w386463 E.i) γ :=
  ⟨(w592739 E.i).2 h.compat, by rw [w882689.w448779]; exact E.w619630 h.w133764⟩
theorem v753664.v757872 {σ : w342987 K p} {Y γ} (h : σ.v753664 Y γ) : σ.v757872.v753664 Y.v757872 γ :=
  ⟨h.compat.v757872, by rw [w882689.w816955]; exact h.w133764.v757872⟩
theorem v896264 {Y γ} (h : σ.v753664 Y γ) (Φ : v996760 Y 0) (hK : w316019 (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) :
    Y.S ^ 2 = γ.w617790 σ.B.m :=
  w699014.v896264 Φ σ.S.src.one σ.S.tgt.one σ.w133764 σ.B hK h.w133764
theorem w429464 {l : ℝ≥0} (hl : w030636 p σ.B.m l) (Φ : v996760 (l • σ.X) 0) :
    let P := σ.B.w740982 (w354910.const l).v365686
    w225675 (P.f 1) ^ 2 ≤ w530770 (σ.S.d.w392085 Φ.H₀) (P.f 1) ∧
      w225675 (P.f 1) ^ 2 = (p + 1) ^ 2 * w225675 ((l • σ.X).f 0) ^ 2 / 4 + (l • σ.X).S ^ 2 / 2 - (p + 1) * Φ.g := by
  refine w699014.w429464 Φ σ.S.src.one σ.S.tgt.one σ.w133764 σ.B ?_ hl (σ.w807959 l).w133764
  have h := Φ.w403448 2 le_rfl
  rw [w316019, f, v287062.h, w532822, w093968, w659468, w659468, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
theorem w135072 {l : ℝ≥0} (hl : w030636 p σ.B.m l) (Φ : v996760 (l • σ.X) 0) :
    let γ : w354910 (p := p) := .const l
    w225675 Φ.w283160 ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.w392085 Φ.H₀ = σ.S.d.w392085 Φ.b ⊞₂ (σ.B.w740982 γ.v365686).f 1 ∧
      w530770 (σ.S.d.w392085 Φ.H₀) (σ.S.d.w392085 Φ.b) = w530770 Φ.H₀ Φ.b ∧
      σ.S.d.w392085 Φ.sig = σ.S.d.w392085 Φ.w283160 ⊞₂ σ.B.w499190 γ.w929785 γ.w359030 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.w740982 δ).w628572 i (σ.S.d.w392085 Φ.w283160) ∧ w530770 (σ.S.d.w392085 Φ.w283160) ((σ.B.w740982 δ).f i) = 0 := by
  refine w318114.w135072 Φ σ.S.src.one σ.S.tgt.one σ.w133764 (fun i hi => ?_) (σ.w807959 l).w133764
    (σ.w429464 hl Φ).1 (σ.w429464 hl Φ).2
  have h := Φ.w403448 i hi
  rw [w316019, f, v287062.h, w532822, w093968, w659468, w659468, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
end w342987

end w357961.w080701
