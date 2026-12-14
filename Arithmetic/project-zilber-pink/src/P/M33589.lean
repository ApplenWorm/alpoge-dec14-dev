module

public import P.M32292
public import P.M25964
import P.M22460
import P.M31879
import P.M08107
import P.M33384
import P.M90102

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (Is w662836 top)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701.w036615.Is
export _root_.w357961.w080701.w036615.Is (top)
end w357961.w534253.w357961.w080701.w036615.Is
namespace w357961.w534253.w357961.w080701.w036615.w662836
export _root_.w357961.w080701.w036615.w662836 (w590214)
end w357961.w534253.w357961.w080701.w036615.w662836
namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w733382 w240671)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701.v050344
export _root_.w357961.w080701.v050344 (on)
end w357961.w534253.w357961.w080701.v050344
namespace w357961.w534253.w357961.w080701.w368836
export _root_.w357961.w080701.w368836 (w763413)
end w357961.w534253.w357961.w080701.w368836
namespace w357961.w534253.w357961.w080701.w485894
export _root_.w357961.w080701.w485894 (smul v121055)
end w357961.w534253.w357961.w080701.w485894
namespace w357961.w534253.w357961.w080701.Loc
export _root_.w357961.w080701.Loc (comp)
end w357961.w534253.w357961.w080701.Loc
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w112637 w898873 w690612 w996528 w476190 w028698)
export _root_.w357961.w080701 (w494516)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w703576
export _root_.w357961.w080701.w703576 (w191323)
end w357961.w534253.w357961.w080701.w703576
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {η l : ℝ}

theorem w955364 (η l μ : ℝ) : w609296 η l μ = 0 ∨ w609296 η l μ = 1 := by
  unfold w609296
  by_cases h : μ ∈ w247121 η l <;> simp [h]

theorem w970204 (η l : ℝ) : w485894 p (1 - w609296 η l) :=
  w485894.v121055 (p := p) (w485894.const (p := p) 1) (w856684 (p := p) η l).1

omit [Fact p.Prime] in
theorem w485894.v947633 {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : w485894 p γ) (c : Prop) [Decidable c] :
    w485894 p (if c then γ else 0) := by
  split_ifs
  · exact h
  · exact w485894.const 0

variable [W.IsDense]

theorem w245494 {n k : ℕ} (hk : k < n) {L : w131897 → ZMod (p ^ n)} (hL : w369767 L) (γ : ℝ → ℝ≥0) :
    w901719 D n (fun i => if i = k then γ else 0) L = D.w173384 γ (w117678 p k ∘ L) := by
  unfold w901719
  have hz : ∀ i ∈ Finset.range n, D.w173384 (if i = k then γ else 0) (w117678 p i ∘ L) =
      if i = k then D.w173384 γ (w117678 p k ∘ L) else 0 := by
    intro i hi
    split_ifs with h
    · rw [h]
    · exact D.v665726 (hL.comp (w898873 (Finset.mem_range.1 hi)))
  rw [w660159 hz]
  exact w703576.w191323 (Finset.mem_range.2 hk) _

namespace w722661
open w357961.w903466
private noncomputable def w566381 (D : v873289 W) (η l : ℝ) (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (E₁ E₂ : w131897 → ZMod (p ^ (j + 1)))
    (v : OnePoint (ZMod p)) : W.M.F :=
  w901719 D (j + 1) (w662315 η l j ϱ γ) (w644145 E₁ E₂ v) ⊞₂ w901719 D (j + 1) (w662315 η l j ϱ 0)
      (w734374 E₁ E₂ v)

private noncomputable def w210606 (D : v873289 W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0)
    (E₁ E₂ : w131897 → ZMod (p ^ (j + 1)))
    (v : OnePoint (ZMod p)) : W.M.F :=
  D.w173384 (γ * (1 - w609296 η l)) (w339665 (w117678 p 0 ∘ E₁) (w117678 p 0 ∘ E₂) v) ⊞₂
    D.w173384 (γ * w609296 η l) (w339665 (w117678 p j ∘ E₁) (w117678 p j ∘ E₂) v)

variable {j : ℕ} {ϱ : ℝ≥0} {γ : ℝ → ℝ≥0} {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))}

private theorem w986636 (hγ : w485894 p γ) : w485894 p (γ * (1 - w609296 η l)) :=
  hγ.mul (w970204 η l)

private theorem w488924 (hγ : w485894 p γ) : w485894 p (γ * w609296 η l) :=
  hγ.mul (w856684 η l)

private theorem w993788 (hU : w369767 (v908891 E₁ E₂)) (hγ : w485894 p γ)
    (v : OnePoint (ZMod p)) :
    w210606 D η l j γ E₁ E₂ v = w901719 D (j + 1)
      ((fun i => if i = 0 then γ * (1 - w609296 η l) else 0) + fun i => if i = j then γ *
          w609296 η l else 0)
      (w644145 E₁ E₂ v) := by
  have w599514 : w369767 (w644145 E₁ E₂ v) := (w250976.1 (w401204 v hU)).1
  rw [(w625531 (fun i => (w986636 hγ).v947633 (i = 0))
      (fun i => (w488924 hγ).v947633 (i = j)) 1 w599514).1, w245494 (Nat.succ_pos j) w599514,
      w245494 (Nat.lt_succ_self j) w599514,
    w058945 E₁ E₂ v (Nat.succ_pos j), w058945 E₁ E₂ v (Nat.lt_succ_self j)]
  rfl

private theorem w713407 (hU : w369767 (v908891 E₁ E₂)) (hγ : w485894 p γ) (v : OnePoint (ZMod p)) :
    w566381 D η l j ϱ γ E₁ E₂ v = ϱ • w685730 D η l j E₁ E₂ ⊞₂ w210606 D η l j γ E₁ E₂ v := by
  classical
  have w732912 := w401204 v hU
  obtain ⟨w022784, w021495, -⟩ := w250976.1 w732912
  obtain ⟨w058311, w465010, -⟩ := w250976.1 hU
  obtain ⟨𝒦, w209780⟩ := w904035 (E := ![w644145 E₁ E₂ v, w734374 E₁ E₂ v]) D (w644385.2 w732912)
  have hA1 : w485894 p (w609296 η l) := w856684 η l
  set A : ℕ → ℝ → ℝ≥0 := fun i => if i < j then w609296 η l else 0 with w948971
  set B : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then γ * (1 - w609296 η l) else 0 with w332491
  set B' : ℕ → ℝ → ℝ≥0 := fun i => if i = j then γ * w609296 η l else 0 with w162204
  have w626069 : ∀ i, w485894 p (A i) := fun i => hA1.v947633 _
  have w790301 : ∀ i, w485894 p (B i) := fun i => (w986636 hγ).v947633 _
  have w041304 : ∀ i, w485894 p (B' i) := fun i => (w488924 hγ).v947633 _
  have hBB' : ∀ i, w485894 p ((B + B') i) := fun i => w485894.add (w790301 i) (w041304 i)
  have hP : w662315 η l j ϱ γ = ϱ • A + (B + B') := by
    funext i μ
    simp only [w662315, w948971, w332491, w162204, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp [add_assoc]
  have hP0 : w662315 η l j ϱ 0 = ϱ • A := by
    funext i μ
    simp only [w662315, w948971, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have w204962 : ∀ i, w485894 p ((ϱ • A) i) := fun i => w485894.smul (w626069 i) ϱ
  have hsum := w625531 (D := D) w204962 hBB' 0 w022784
  have w239453 : ∀ {E : w131897 → ZMod (p ^ (j + 1))}, w369767 E → w901719 D (j + 1) (ϱ • A) E = ϱ • w901719 D
      (j + 1) A E :=
    fun hE => (w625531 (D := D) w626069 w626069 ϱ hE).2.1
  have w974735 : ∀ {E : w131897 → ZMod (p ^ (j + 1))}, w369767 E → w901719 D (j + 1) A E =
      (w744239 D η l j).up (j + 1) E :=
    fun hE => (w540388 (D := D) (Nat.le_succ j) (γ := fun _ => w609296 η l) (fun _ => hA1) hE).symm
  have w054073 : w901719 D (j + 1) (B + B') (w644145 E₁ E₂ v) = w210606 D η l j γ E₁ E₂ v :=
    (w993788 hU hγ v).symm
  have w734432 : w901719 D (j + 1) (B + B') (w644145 E₁ E₂ v) ∈ 𝒦 :=
      by simpa using w228368.w901719 w209780 hBB' 0
  have w170247 := w209780.flat
  have w622357 := w170247.smul ϱ (w901719 D (j + 1) A (w644145 E₁ E₂ v))
      (by simpa using w228368.w901719 w209780 w626069 0)
  have w689123 := w170247.smul ϱ (w901719 D (j + 1) A (w734374 E₁ E₂ v))
      (by simpa using w228368.w901719 w209780 w626069 1)
  unfold w566381 w685730
  rw [hP, hP0, hsum.1, w239453 w022784, w239453 w021495, w170247.v084743 w622357 w734432 w689123, w661912 _ (ϱ • _),
    ← w170247.v084743 w622357 w689123 w734432, ← w658576, w373925 v hU w626069 (D := D), w974735 w058311, w974735 w465010,
    w054073]


private theorem w668611 (hU : w369767 (v908891 E₁ E₂)) (hγ : w485894 p γ) :
    ∃ n', w560912.w880964 (w685730 D η l j E₁ E₂) n' ∧ w521195 (w685730 D η l j E₁ E₂) ∧
      (∀ x, w610132 x → w560912.w746031 (w685730 D η l j E₁ E₂) n' x ∧ w530770 (w685730 D η l j E₁ E₂) x = 0) ∧
      ∀ v, w560912.w746031 (w685730 D η l j E₁ E₂) n' (w210606 D η l j γ E₁ E₂ v) ∧
        w530770 (w210606 D η l j γ E₁ E₂ v) (w685730 D η l j E₁ E₂) = 0 := by
  classical
  obtain ⟨h₁, h₂, h₁₂⟩ := w250976.1 hU
  have hA : w485894 p (w609296 η l) := w856684 η l
  have w869464 : ∀ μ, w609296 η l μ = 0 ∨ w609296 η l μ = 1 := w955364 η l
  set a : ℕ → ℝ → ℝ≥0 := fun i => if i < j then w609296 η l else 0 with w112074
  set c : ℕ → ℝ → ℝ≥0 := fun i => if i < j then 1 - w609296 η l else 1 with w215133
  have ha : ∀ i, w485894 p (a i) := fun i => hA.v947633 _
  have hc : ∀ i, w485894 p (c i) := fun i => by
    simp only [c]; split_ifs; exacts [w970204 η l, w485894.const 1]
  have hac : a + c = fun _ => 1 := by
    funext i μ
    by_cases h : i < j
    · rcases w869464 μ with e | e <;> simp [a, c, h, e]
    · simp [a, c, h]
  have hV : w685730 D η l j E₁ E₂ = w901719 D (j + 1) a E₁ ⊞₂ w901719 D (j + 1) a E₂ :=
    congrArg₂ (· ⊞₂ ·) (w540388 (Nat.le_succ j) (fun _ => hA) h₁)
        (w540388 (Nat.le_succ j) (fun _ => hA) h₂)
  set w972207 := w901719 D (j + 1) c E₁ ⊞₂ w901719 D (j + 1) c E₂ with w935863
  obtain ⟨B, hB⟩ := w368836.w763413 hU
  obtain ⟨𝒦, w209780⟩ := w904035 (n := j + 1) D (w644385.2 hU)
  have hmem : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, w485894 p (δ i)) →
      w901719 D (j + 1) δ E₁ ⊞₂ w901719 D (j + 1) δ E₂ ∈ 𝒦 := fun hδ =>
    w209780.flat.box _ (w209780.w901719 hδ 0) _ (w209780.w901719 hδ 1)
  have w329077 : B.w901580 (fun ω α => ![E₁, E₂] α ω) := fun {ω ω'} h => by
    rw [← hB] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (show (E₁ ω, E₂ ω) = (E₁ ω', E₂ ω') from h)
    funext α; fin_cases α <;> simp [h1, h2]
  have hon : ∀ x ∈ 𝒦, w521195 x ∧ B.w662836 x := fun x hx =>
    ⟨w209780.w252960 x hx, v050344.on (w209780.fix x hx) w329077⟩
  have m₁ : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, w485894 p (δ i)) → w901719 D (j + 1) δ E₁ ∈ 𝒦 :=
    fun hδ => w209780.w901719 hδ 0
  have m₂ : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, w485894 p (δ i)) → w901719 D (j + 1) δ E₂ ∈ 𝒦 :=
    fun hδ => w209780.w901719 hδ 1
  have hsum : w685730 D η l j E₁ E₂ ⊞₂ w972207 = w036615.top W B := by
    rw [hV, w935863, w209780.flat.w593003 (m₁ ha) (m₂ ha) (m₁ hc) (m₂ hc),
      ← (w625531 ha hc 1 h₁).1, ← (w625531 ha hc 1 h₂).1, hac,
      w918709 h₁, w918709 h₂, ← (w878789 h₁₂).1,
      w036615.Is.top hB]
  have w552039 : w685730 D η l j E₁ E₂ ∈ 𝒦 := hV ▸ hmem ha
  obtain ⟨w339905, w886763, w421333, w854758⟩ := v387518 (hon _ w552039) (hon _ (hmem hc)) hsum
  refine ⟨_, w339905, (hon _ w552039).1, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨k, e, -⟩ := w112637 w339905 ⟨(hon _ w552039).1, w036615.w662836.w590214 (hon _ w552039).2⟩
      ⟨w886763, w036615.w662836.w590214 w421333⟩ hx
    exact ⟨k, e⟩
  have hFG := w401204 v hU
  obtain ⟨hF, hG, w210774⟩ := w250976.1 hFG
  obtain ⟨w065436, w235073⟩ := w904035 (n := j + 1) D (w644385.2 hFG)
  have w036701 : w685730 D η l j E₁ E₂ = w901719 D (j + 1) a (w644145 E₁ E₂ v) ⊞₂ w901719 D (j + 1) a
      (w734374 E₁ E₂ v) :=
    hV.trans (w373925 v hU ha).symm
  have w108657 : w685730 D η l j E₁ E₂ ∈ w065436 := w036701 ▸ w235073.flat.box _ (w235073.w901719 ha 0) _ (w235073.w901719 ha 1)
  have w717081 : w972207 ∈ w065436 := by
    rw [w935863, ← w373925 v hU hc]; exact w235073.flat.box _ (w235073.w901719 hc 0) _ (w235073.w901719 hc 1)
  set b : ℕ → ℝ → ℝ≥0 :=
    (fun i => if i = 0 then γ * (1 - w609296 η l) else 0) + fun i => if i = j then γ * w609296 η l
        else 0 with w749989
  have hb : ∀ i, w485894 p (b i) := fun i => ((w986636 hγ).v947633 _).add
      ((w488924 hγ).v947633 _)
  have hu : w210606 D η l j γ E₁ E₂ v = w901719 D (j + 1) b (w644145 E₁ E₂ v) :=
    w993788 hU hγ v
  have hum : w210606 D η l j γ E₁ E₂ v ∈ w065436 := hu ▸ w235073.w901719 hb 0
  have w625116 : B.w901580 (fun ω α => ![w644145 E₁ E₂ v, w734374 E₁ E₂ v] α ω) := fun {ω ω'} h =>
    (w933111.v569334 (w549847 E₁ E₂ v) ω ω').1 (w329077 h)
  refine ⟨(w854758 _ (v050344.on (w235073.fix _ hum) w625116)).2 (le_of_eq ?_), ?_⟩
  · rw [← hsum]
    exact w235073.flat.add _ w108657 _ w717081 _ hum
  have w486881 : w901719 D (j + 1) a (w644145 E₁ E₂ v) ∈ w065436 := w235073.w901719 ha 0
  have w675723 : w901719 D (j + 1) a (w734374 E₁ E₂ v) ∈ w065436 := w235073.w901719 ha 1
  rw [w036701, w235073.flat.add _ w486881 _ w675723 _ hum, hu]
  have hnb := w309439 (D := D) (j := j + 1) hb
  rw [w145035 w210774 (hnb.w252960 _ hF) (Eqv.v062926 hnb.eqv hF)
      (Eqv.v062926 (w309439 (D := D) (j := j + 1) ha).eqv hG),
    (w625531 hb ha 1 hF).2.2, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : ∀ μ, b i μ * a i μ = 0 := fun μ => by
    by_cases h : i < j
    · have hij : i ≠ j := Nat.ne_of_lt h
      by_cases h0 : i = 0
      · subst h0
        rcases w869464 μ with e | e <;> simp [a, b, h, hij, e]
      · simp [a, b, h, hij, h0]
    · simp [a, h]
  simp [← NNReal.coe_mul, hz]

private theorem w791096 (w484628 : w478944 p η l) (hU : w369767 (v908891 E₁ E₂)) :
    w225675 (w685730 D η l j E₁ E₂) ^ 2 = 2 * (j * v489123 η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := w250976.1 hU
  have hp3 : 3 ≤ p := le_trans (by norm_num) w484628.w868376
  have hA : w485894 p (w609296 η l) := w856684 η l
  have hr₁ : w369767 (v040221 p j ∘ E₁) := w369767.comp h₁ (w884073 (Nat.le_succ j))
  have hr₂ : w369767 (v040221 p j ∘ E₂) := w369767.comp h₂ (w884073 (Nat.le_succ j))
  have w054073 : ∀ i : ℕ, w485894 p ((fun _ : ℕ => w609296 η l) i) := fun _ => hA
  have w894767 := w309439 (D := D) (j := j) w054073
  have hsq : ∀ {E : w131897 → ZMod (p ^ j)}, w369767 E → w225675 (w901719 D j (fun _ => w609296 η l) E) ^ 2 =
      j * v489123 η := by
    intro E hE
    rw [← w206583, (w625531 w054073 w054073 1 hE).2.2, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, v873289.w288990 D hp3, ← (w478944.w172837 w484628).1]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    rcases w955364 η l μ with h | h <;> simp [h]
  have hip : w530770 (w901719 D j (fun _ => w609296 η l) (v040221 p j ∘ E₁))
      (w901719 D j (fun _ => w609296 η l) (v040221 p j ∘ E₂)) = 0 :=
    w145035 (Indep.mono h₁₂ (w063112.w733382 E₁ (v040221 p j))
        (w063112.w733382 E₂ (v040221 p j)))
      (w894767.w252960 _ hr₁) (Eqv.v062926 w894767.eqv hr₁) (Eqv.v062926 w894767.eqv hr₂)
  show w225675 (w901719 D j (fun _ => w609296 η l) (v040221 p j ∘ E₁) ⊞₂ w901719 D j (fun _ => w609296 η l)
      (v040221 p j ∘ E₂)) ^ 2 = _
  rw [w909958, hsq hr₁, hsq hr₂, hip]
  ring

private theorem w962200 (hU : w369767 (v908891 E₁ E₂)) {i : ℕ} (hi : i < j + 1)
    (v : OnePoint (ZMod p)) :
    w369767 (w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v) :=
  (w250976.1 (w418397 (w024589 hU hi) v).1).1

private theorem w830785 {e e' : w131897 → ZMod p} (v : OnePoint (ZMod p)) :
    w704569 (w339665 e e' v) (v908891 e e') := by
  cases v with
  | infty => exact w063112.w240671 e e'
  | coe s => exact w063112.w733382 (v908891 e e') fun x => x.1 + (s.val : ZMod p) * x.2

private theorem w010923 (hU : w369767 (v908891 E₁ E₂)) (hj : 0 < j) :
    Indep (v908891 (w117678 p 0 ∘ E₁) (w117678 p 0 ∘ E₂)) (v908891 (w117678 p j ∘ E₁) (w117678 p j ∘ E₂)) := by
  have h := w775807 (w644385.2 hU)
  exact w133732 h (fun a => (a.2 : ℕ) = 0)
      (fun _ _ hω => Prod.ext (hω (0, 0) rfl) (hω (1, 0) rfl))
    fun _ _ hω => Prod.ext (hω (0, ⟨j, by omega⟩) (by simp; omega))
      (hω (1, ⟨j, by omega⟩) (by simp; omega))

private theorem w306416 (μ : ℝ) : (γ * (1 - w609296 η l)) μ * (γ * w609296 η l) μ = 0 := by
  rcases w955364 η l μ with h | h <;> simp [h]

private theorem w571999 : γ * (1 - w609296 η l) + γ * w609296 η l = γ := by
  funext μ
  rcases w955364 η l μ with h | h <;> simp [h]

omit [w058570.IsDense W] in
private theorem w113535 {n n' : W.M.F} (h : w560912.w880964 n n') {σ : Type} (t : Finset σ)
    (u : σ → W.M.F)
    (hu : ∀ i ∈ t, w560912.w746031 n n' (u i)) : w560912.w746031 n n' (w381257 t u) := by
  simp only [← Finset.mem_toList] at hu; unfold w381257; generalize t.toList = L at hu
  induction L with
  | nil => exact (h.w584887 0).2 (by simp)
  | cons a L ih => exact h.w867545 (hu a (by simp)) (ih fun i hi => hu i (by simp [hi]))

private theorem w873154 {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) : Indep Z fun _ : w131897 => () :=
  ⟨w512847, Loc.comp w512847 fun _ => (), fun c z => by
    rw [w063112.w147101 (fun _ => Subsingleton.elim _ _ : ∀ _ : w131897, () = z), mul_one]
    simp⟩

private theorem w557537 (hU : w369767 (v908891 E₁ E₂)) (hγ : w485894 p γ) :
    ∃ w264715, w560912.w880964 (w075987 W (j + 1) ![E₁, E₂]) w264715 ∧
      (∀ x, w610132 x → w560912.w746031 (w075987 W (j + 1) ![E₁, E₂]) w264715 x ∧ w530770
          (w075987 W (j + 1) ![E₁, E₂]) x = 0) ∧
      ∀ v, w560912.w746031 (w075987 W (j + 1) ![E₁, E₂]) w264715 (w566381 D η l j ϱ γ E₁ E₂ v) := by
  have w315701 : w369767 fun ω α => ![E₁, E₂] α ω := w644385.2 hU
  obtain ⟨B, hB, -⟩ := w369767.w503276 w315701 (w873154 w315701.1)
  obtain ⟨w264715, w339905, ⟨w613879, hXB⟩, ⟨w057199, w441584⟩, -, w430034⟩ := w697326 (W := W) w315701 hB
  refine ⟨w264715, w339905, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨h1, h2, -⟩ := w112637 w339905 ⟨w613879, w036615.w662836.w590214 hXB⟩ ⟨w057199, w036615.w662836.w590214 w441584⟩ hx
    exact ⟨h1, h2⟩
  have w802733 : ∀ i, w704569 (v908891 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂))
      (fun ω α => w117678 p i (![E₁, E₂] α ω)) :=
    fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
  have w174094 : ∀ i < j + 1, ∀ x : W.M.F, v050344 (v908891 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂)) x →
      w560912.w746031 (w075987 W (j + 1) ![E₁, E₂]) w264715 x := fun i hi x hx =>
    w430034 i hi x (v050344.mono hx (w802733 i))
  unfold w566381 w901719
  refine w339905.w867545 (w113535 w339905 _ _ fun i hi => ?_) (w113535 w339905 _ _ fun i hi => ?_)
  · have hi' := Finset.mem_range.1 hi
    rw [w058945 E₁ E₂ v hi']
    exact w174094 i hi' _ (w369288 D (w024589 hU hi') (w935758 hγ i) v)
  · have hi' := Finset.mem_range.1 hi
    obtain ⟨h1, h2, -⟩ := w250976.1 (w024589 hU hi')
    have hP := w935758 (p := p) (η := η) (l := l) (j := j) (ϱ := ϱ) (w485894.const 0) i
    rw [w343518 E₁ E₂ v i]
    rcases v with _ | v
    exacts [w174094 i hi' _ (v050344.mono (Eqv.v062926 (D.eqv _ hP) h1) fun _ _ e => congrArg Prod.fst e),
      w174094 i hi' _ (v050344.mono (Eqv.v062926 (D.eqv _ hP) h2) fun _ _ e => congrArg Prod.snd e)]

end w722661

variable {j : ℕ} {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E₁ E₂))

include hE

open w722661 in
theorem w992937 (h : w478944 p η l) {ϱ : ℝ≥0} {γ} (hγ : w485894 p γ) {q y : w583508 W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (w770535 : ∀ L, w369767 L → w623087 (w532075 W (j + 1) L) (q L) (v201174 D η l j ϱ γ L))
    (ny : ∀ L, w369767 L → w623087 (w532075 W (j + 1) L) (y L) (v201174 D η l j ϱ 0 L))
        (C : Finset (OnePoint (ZMod p))) (s) :
    w225675 (v812354 p C (w501155 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * v489123 η) + ∫ μ, (w047797 C).choose μ (γ μ) ∂w099946 p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * v489123 η) + ∫ μ, (w047797 C).choose μ (γ μ) ∂w099946 p ≤
        w225675 (v812354 p C (w501155 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      w623087 (w075987 W (j + 1) ![E₁, E₂]) (v812354 p C (w501155 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • w685730 D η l j E₁ E₂ ⊞₂ w551518 D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, w521195 (v812354 p C (w501155 q y E₁ E₂) s ⊞₂ t • w075987 W (j + 1) ![E₁, E₂])) := by
  have h1 := w986636 (η := η) (l := l) hγ
  have h2 := w488924 (η := η) (l := l) hγ
  obtain ⟨w264715, w339905, hinv, w028350⟩ := w557537 (D := D) (η := η) (l := l) (ϱ := ϱ) hE hγ
  have hc := w690612 w339905 C (fun v _ => w028350 v) (fun v _ =>
    let ⟨w831488, hL2, _⟩ := w250976.1 (w418397 hE v).1
    w816636 v hE (le_trans (by norm_num) h.w868376) (w935758 hγ)
        (w935758 (w485894.const 0))
      (Eqv.v062926 hq w831488) (Eqv.v062926 hy hL2) (w770535 _ w831488) (ny _ hL2)) s
  obtain ⟨n', w573198, -, w217023, hV⟩ := w668611 (D := D) (η := η) (l := l) (γ := γ) hE hγ
  have w054073 : v812354 p C (w210606 D η l j γ E₁ E₂) s = w551518 D η l j γ C E₁ E₂ s := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have e : w210606 D η l 0 γ E₁ E₂ = fun v =>
          D.w173384 (γ * (1 - w609296 η l) + γ * w609296 η l) (w339665 (w117678 p 0 ∘ E₁) (w117678 p 0 ∘ E₂) v) := by
        funext v
        rw [v873289.add D h1 h2 (w962200 hE (by omega) v)]
        rfl
      rw [e, w551518]
      exact w447661 D (w024589 hE (by omega)) h1 C s h2 (w306416)
    · exact v873289.w075728 D (w024589 hE (by omega))
        (w010923 hE hj) h1 C _ (fun v _ => v050344.mono
          (Eqv.v062926 (D.eqv _ h2) (w962200 hE (by omega) v)) (w830785 v)) s
  have w121828 : v812354 p C (w566381 D η l j ϱ γ E₁ E₂) s =
      w551518 D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • w685730 D η l j E₁ E₂ := by
    rw [w996528 (fun v _ => (w713407 hE hγ v).trans (w661912 _ _)),
      w476190 w573198 (fun v _ => (hV v).1) ϱ s, w054073]
  have w400766 : w560912.w746031 (w685730 D η l j E₁ E₂) n' (w551518 D η l j γ C E₁ E₂ s) :=
    w054073 ▸ w028698 w573198 (fun v _ => (hV v).1) s
  have w227733 : w530770 (w685730 D η l j E₁ E₂) (w551518 D η l j γ C E₁ E₂ s) = 0 := by
    rw [← w054073, w494516 w573198 (fun v _ => (hV v).1) s]
    exact Finset.sum_eq_zero fun v _ => by rw [w044525]; exact (hV v).2
  have w613870 : w225675 (w551518 D η l j γ C E₁ E₂ s) ^ 2 =
      ∫ μ, (w047797 C).choose μ (γ μ) ∂w099946 p := by
    have hm := v873289.w288990 D (by have := h.w868376; omega)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [w551518, ← w447661 D (w024589 hE (by omega)) h1 C s h2 (w306416),
        w571999, w891621 D (w024589 hE (by omega)) hγ C s, hm]
    · rw [w551518, w909958, w145035 (w010923 hE hj)
        (w621420 D (w024589 hE (by omega)) h1 C s)
            (w983175 D (w024589 hE (by omega)) h1 C s)
        (w983175 D (w024589 hE (by omega)) h2 C s), w891621 D
            (w024589 hE (by omega)) h1 C s,
        w891621 D (w024589 hE (by omega)) h2 C s, hm]
      obtain ⟨w307765, hQi, -⟩ := (w047797 C).choose_spec
      have hfin : MeasureTheory.IsFiniteMeasure (w099946 p) := hm ▸ v873289.w894893 D
      have hsupp : w099946 p (Set.Ico 1 (p : ℝ))ᶜ = 0 := hm ▸ v873289.w122488 D
      rw [mul_zero, add_zero, ← MeasureTheory.integral_add (hQi _ h1 _ hfin hsupp)
          (hQi _ h2 _ hfin hsupp)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
      rcases w955364 η l μ with h | h <;> simp [h, w307765]
  have hnorm : w225675 (v812354 p C (w566381 D η l j ϱ γ E₁ E₂) s) ^ 2 =
      2 * ((C.card : ℝ) * ϱ) ^ 2 * (j * v489123 η) +
        ∫ μ, (w047797 C).choose μ (γ μ) ∂w099946 p := by
    rw [w121828, w909958, w889675, w613870,
      w659468, w044525, w227733, mul_pow, w791096 h hE]
    push_cast; ring
  have w419042 : w521195 (w551518 D η l j γ C E₁ E₂ s) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [w551518, ← w447661 D (w024589 hE (by omega)) h1 C s h2 (w306416),
        w571999]
      exact w621420 D (w024589 hE (by omega)) hγ C s
    · exact (w025576 (w010923 hE hj) (w621420 D (w024589 hE (by omega)) h1 C s)
        (w983175 D (w024589 hE (by omega)) h1 C s)
            (w983175 D (w024589 hE (by omega)) h2 C s)).2
        (w621420 D (w024589 hE (by omega)) h2 C s)
  have w424813 : w521195 (v812354 p C (w566381 D η l j ϱ γ E₁ E₂) s) := by
    intro x hx
    rw [w121828, w044525, w357961.w560912.w880964.w388871 w573198 w400766 (w217023 x hx).1, w044525 x
        (w685730 D η l j E₁ E₂),
      (w217023 x hx).2, mul_zero, add_zero, w044525]
    exact w419042 x hx
  refine ⟨?_, fun heq h3 hs => ?_⟩
  · exact hnorm ▸ pow_le_pow_left₀ (w603083 _) hc.1 2
  · rw [← hnorm] at heq
    have hn := hc.2 (le_of_pow_le_pow_left₀ two_ne_zero (w603083 _) heq) h3 hs
    exact ⟨by rw [w121828, w661912] at hn; exact hn, w623087.w252960 w339905
        (w028698 w339905 (fun v _ => w028350 v) s) hn w424813 hinv⟩

end w357961.w534253.w357961.w080701
