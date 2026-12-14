module

public import P.M36799
public import P.M25964

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {η l : ℝ}

theorem w955364 (η l μ : ℝ) : w609296 η l μ = 0 ∨ w609296 η l μ = 1 := by
  by_cases h : μ ∈ w247121 η l <;> simp [w609296, h]
theorem w970204 (η l : ℝ) : w485894 p (1 - w609296 η l) := (w485894.const 1).v121055 (w856684 (p := p) η l).1
omit [Fact p.Prime] in
theorem w485894.v947633 {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : w485894 p γ) (c : Prop) [Decidable c] :
    w485894 p (if c then γ else 0) := by
  split_ifs
  exacts [h, w485894.const 0]
private def w108402 (η l : ℝ) (j i : ℕ) : ℝ → ℝ≥0 := if i < j then w609296 η l else 0
private def w932172 (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  (fun i => if i = 0 then γ * (1 - w609296 η l) else 0) + fun i => if i = j then γ * w609296 η l else 0
private theorem w902644 (j i : ℕ) : w485894 p (w108402 η l j i) := (w856684 η l).v947633 _
private theorem w092216 {γ} (hγ : w485894 p γ) (j i : ℕ) : w485894 p (w932172 η l j γ i) :=
  ((hγ.mul (w970204 η l)).v947633 _).add ((hγ.mul (w856684 η l)).v947633 _)
private theorem w710790 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) :
    w662315 η l j ϱ γ = w932172 η l j γ + ϱ • w108402 η l j := by
  funext i
  simp only [w662315, w932172, w108402, Pi.add_apply, Pi.smul_apply, smul_ite, _root_.smul_zero]
  abel
private theorem w237137 (j : ℕ) (ϱ : ℝ≥0) : w662315 η l j ϱ 0 = ϱ • w108402 η l j := by
  funext i
  simp [w710790, w932172]
private theorem w652483 (j : ℕ) (γ : ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) : w108402 η l j i μ * w932172 η l j γ i μ = 0 := by
  rcases lt_or_ge i j with h | h
  · simp only [w108402, w932172, Pi.add_apply, h, h.ne, ite_true, ite_false]
    rcases w955364 η l μ with e | e <;> split_ifs <;> simp [e]
  · simp [w108402, h.not_gt]
private theorem w587475 (j : ℕ) : (w108402 η l j + fun i => 1 - w108402 η l j i) = fun _ => 1 := by
  funext i μ
  refine add_tsub_cancel_of_le ?_
  rw [w108402]
  split_ifs
  · rcases w955364 η l μ with e | e <;> simp [e]
  · exact zero_le_one

variable [W.IsDense]
theorem w245494 {n k : ℕ} (hk : k < n) {L : w131897 → ZMod (p ^ n)} (hL : w369767 L) (γ : ℝ → ℝ≥0) :
    w901719 D n (fun i => if i = k then γ else 0) L = D.w173384 γ (w117678 p k ∘ L) := by
  have := (w717349 (D.w173384 γ (w117678 p k ∘ L)) 0).w191323
    (u := fun i => D.w173384 (if i = k then γ else 0) (w117678 p i ∘ L)) (Finset.mem_range.2 hk) ⟨1, 0, by simp⟩
    fun i hi ne => by rw [ite_eq_right ne, D.v665726 (hL.comp (w898873 (Finset.mem_range.1 hi)))]
  rwa [ite_eq_left rfl] at this

variable {j : ℕ} {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E₁ E₂))
private def w474057 (D : v873289 W) (η l : ℝ) (γ : ℝ → ℝ≥0) (E₁ E₂ : w131897 → ZMod (p ^ (j + 1))) (v : OnePoint (ZMod p)) :
    W.M.F := w901719 D _ (w932172 η l j γ) (w644145 E₁ E₂ v)
include hE

private theorem w888012 {γ} (hγ : w485894 p γ) (v) : w474057 D η l γ E₁ E₂ v =
    D.w173384 (γ * (1 - w609296 η l)) (w339665 (w117678 p 0 ∘ E₁) (w117678 p 0 ∘ E₂) v) ⊞₂
      D.w173384 (γ * w609296 η l) (w339665 (w117678 p j ∘ E₁) (w117678 p j ∘ E₂) v) := by
  have w405995 := (w250976.1 (w401204 v hE)).1
  rw [w474057, w932172, (w625531 (fun _ => (hγ.mul (w970204 η l)).v947633 _)
    (fun _ => (hγ.mul (w856684 η l)).v947633 _) 0 w405995).1, w245494 j.succ_pos w405995,
    w245494 j.lt_succ_self w405995, w058945 _ _ _ j.succ_pos, w058945 _ _ _ j.lt_succ_self]

private theorem w587468 (v) : w685730 D η l j E₁ E₂ =
    w901719 D _ (w108402 η l j) (w644145 E₁ E₂ v) ⊞₂ w901719 D _ (w108402 η l j) (w734374 E₁ E₂ v) := by
  obtain ⟨h₁, h₂, -⟩ := w250976.1 hE
  rw [w373925 v hE (w902644 j), w685730, w744239, w540388 j.le_succ (fun _ => w856684 η l) h₁,
    w540388 j.le_succ (fun _ => w856684 η l) h₂]
  rfl

private theorem w382571 {γ} (hγ : w485894 p γ) : ∃ V', w560912.w880964 (w685730 D η l j E₁ E₂) V' ∧
    (w521195 (w685730 D η l j E₁ E₂) ∧ w748083 (w685730 D η l j E₁ E₂)) ∧ (w521195 V' ∧ w748083 V') ∧
    ∀ v, w560912.w746031 (w685730 D η l j E₁ E₂) V' (w474057 D η l γ E₁ E₂ v) ∧
      w530770 (w685730 D η l j E₁ E₂) (w474057 D η l γ E₁ E₂ v) = 0 := by
  obtain ⟨T, -, ind⟩ := w264918 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.w503276 ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := w250976.1 hE
  have low := w902644 (p := p) (η := η) (l := l) j
  have compl : ∀ i, w485894 p (1 - w108402 η l j i) := fun i => (w485894.const 1).v121055 (low i).1
  choose 𝒦 w209780 using fun v => w904035 D (w644385.2 (w401204 v hE))
  have on : ∀ v, ∀ z ∈ 𝒦 v, w521195 z ∧ B.w662836 z := fun v z hz => ⟨(w209780 v).w252960 z hz, (((w209780 v).fix z hz).mono
    (Z' := v908891 E₁ E₂) fun ω ω' e => ((w549847 E₁ E₂ v).v569334 ω ω').1 (funext (Fin.forall_fin_two.2
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩))).on hB.ge⟩
  have w284285 : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, w485894 p (δ i)) → ∀ v, w901719 D _ δ E₁ ⊞₂ w901719 D _ δ E₂ ∈ 𝒦 v :=
    fun hδ v => by
      rw [← w373925 v hE hδ]
      exact (w209780 v).flat.box _ ((w209780 v).w788873 hδ).1 _ ((w209780 v).w788873 hδ).2
  have w951878 : w685730 D η l j E₁ E₂ = _ := (w587468 hE OnePoint.infty).trans (w373925 _ hE low)
  have w575652 : ∀ v, w685730 D η l j E₁ E₂ ∈ 𝒦 v := fun v => w951878 ▸ w284285 low v
  have sum : w685730 D η l j E₁ E₂ ⊞₂ (w901719 D _ (fun i => 1 - w108402 η l j i) E₁ ⊞₂
      w901719 D _ (fun i => 1 - w108402 η l j i) E₂) = B.top W := by
    obtain ⟨w900721, h₀⟩ := w904035 D (w644385.2 hE)
    rw [w951878, h₀.flat.w593003 (h₀.w788873 low).1 (h₀.w788873 low).2 (h₀.w788873 compl).1
      (h₀.w788873 compl).2,
      hB.top, (w878789 h₁₂).1, ← w918709 (D := D) h₁, ← w918709 (D := D) h₂, ← w587475 (η := η) (l := l),
      (w625531 low compl 0 h₁).1, (w625531 low compl 0 h₂).1]
  obtain ⟨w224517, w252960, w937026, w990904⟩ := v387518 (on _ _ (w575652 OnePoint.infty)) (on _ _ (w284285 compl OnePoint.infty)) sum
  refine ⟨_, w224517, (on _ _ (w575652 OnePoint.infty)).imp_right w036615.w662836.w590214, ⟨w252960, w937026.w590214⟩, fun v => ⟨?_, ?_⟩⟩
  · have w646542 : w474057 D η l γ E₁ E₂ v ∈ 𝒦 v := (w209780 v).w901719 (w092216 hγ j) 0
    rw [w990904 _ (on v _ w646542).2, ← sum, (w209780 v).flat.add _ (w575652 v) _ (w284285 compl v) _ w646542]
  · obtain ⟨u₁, w188269, u₁₂⟩ := w250976.1 (w401204 v hE)
    have zero : ∀ i μ, (w108402 η l j i μ * w932172 η l j γ i μ : ℝ) = 0 := fun i μ => by
      exact_mod_cast w652483 j γ i μ
    rw [w587468 hE v, w044525, w474057, (w209780 v).flat.add _ ((w209780 v).w788873 low).1 _ ((w209780 v).w788873 low).2 _
      ((w209780 v).w788873 (w092216 hγ j)).1, w044525]
    refine (congrArg₂ (· + ·) (w625531 low (w092216 hγ j) 0 u₁).2.2 (w145035 u₁₂
      ((w309439 (w092216 hγ j)).w252960 _ u₁) ((w309439 (w092216 hγ j)).eqv.v062926 u₁)
      ((w309439 low).eqv.v062926 w188269))).trans ?_
    simp [zero]

private theorem w519306 (h : w478944 p η l) : w225675 (w685730 D η l j E₁ E₂) ^ 2 = 2 * (j * v489123 η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := w250976.1 hE
  have low := w902644 (p := p) (η := η) (l := l) j
  have sq : ∀ L, w369767 L → w225675 (w901719 D (j + 1) (w108402 η l j) L) ^ 2 = j * v489123 η := fun L hL => by
    simpa [v201174, w237137, w206583] using
      w797418 (D := D) h (ϱ := 1) (w457498 := 1) (γ := 0) (γ' := 0) (w485894.const 0) (w485894.const 0) hL
  rw [w587468 hE OnePoint.infty, w373925 _ hE low, w909958, sq _ h₁, sq _ h₂,
    w145035 h₁₂ ((w309439 low).w252960 _ h₁) ((w309439 low).eqv.v062926 h₁) ((w309439 low).eqv.v062926 h₂)]
  ring

private theorem w626319 {γ} (hγ : w485894 p γ) (C : Finset (OnePoint (ZMod p))) (s) :
    v812354 p C (w474057 D η l γ E₁ E₂) s = w551518 D η l j γ C E₁ E₂ s ∧ w521195 (w551518 D η l j γ C E₁ E₂ s) ∧
      w225675 (w551518 D η l j γ C E₁ E₂ s) ^ 2 = ∫ μ, (w047797 C).choose μ (γ μ) ∂D.m := by
  have hA := hγ.mul (w856684 η l)
  have hC := hγ.mul (w970204 η l)
  have first := w024589 hE j.succ_pos
  have last := w024589 hE j.lt_succ_self
  rw [w996528 (fun v _ => w888012 hE hγ v), w551518]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have sum : γ * (1 - w609296 η l) + γ * w609296 η l = γ := funext fun μ => by
      rcases w955364 η l μ with e | e <;> simp [e]
    rw [← w447661 D first hC C s hA fun μ => by rcases w955364 η l μ with e | e <;> simp [e],
      w996528 fun v _ => (D.add hC hA (w250976.1 (w418397 first v).1).1).symm, sum]
    exact ⟨rfl, w621420 D first hγ C s, w891621 D first hγ C s⟩
  · have ind : Indep (v908891 (w117678 p 0 ∘ E₁) (w117678 p 0 ∘ E₂)) (v908891 (w117678 p j ∘ E₁) (w117678 p j ∘ E₂)) :=
      w133732 (w775807 (w644385.2 hE)) (fun a => a.2 = 0)
        (fun _ _ e => Prod.ext (e (0, 0) rfl) (e (1, 0) rfl)) fun _ _ e =>
          Prod.ext (e (0, Fin.last j) (Fin.ne_of_val_ne hj.ne')) (e (1, Fin.last j) (Fin.ne_of_val_ne hj.ne'))
    have w252960 := w621420 D first hC C s
    have fix := w983175 D first hC C s
    have fix' := w983175 D last hA C s
    obtain ⟨w828684, int, -⟩ := (w047797 C).choose_spec
    refine ⟨D.w075728 first ind hC C _ (fun v _ => w369288 D last hA v) s,
      (w025576 ind w252960 fix fix').2 (w621420 D last hA C s), ?_⟩
    rw [w909958, w145035 ind w252960 fix fix', w891621 D first hC, w891621 D last hA, mul_zero, add_zero,
      ← integral_add (int _ hC _ D.w550038.1 D.w550038.2.1) (int _ hA _ D.w550038.1 D.w550038.2.1)]
    refine integral_congr_ae (.of_forall fun μ => ?_)
    rcases w955364 η l μ with e | e <;> simp [e, w828684]

theorem w992937 (h : w478944 p η l) {ϱ : ℝ≥0} {γ} (hγ : w485894 p γ) {q y : w583508 W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (w770535 : ∀ L, w369767 L → w623087 (w532075 W (j + 1) L) (q L) (v201174 D η l j ϱ γ L))
    (ny : ∀ L, w369767 L → w623087 (w532075 W (j + 1) L) (y L) (v201174 D η l j ϱ 0 L)) (C : Finset (OnePoint (ZMod p))) (s) :
    w225675 (v812354 p C (w501155 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * v489123 η) + ∫ μ, (w047797 C).choose μ (γ μ) ∂w099946 p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * v489123 η) + ∫ μ, (w047797 C).choose μ (γ μ) ∂w099946 p ≤
        w225675 (v812354 p C (w501155 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      w623087 (w075987 W (j + 1) ![E₁, E₂]) (v812354 p C (w501155 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • w685730 D η l j E₁ E₂ ⊞₂ w551518 D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, w521195 (v812354 p C (w501155 q y E₁ E₂) s ⊞₂ t • w075987 W (j + 1) ![E₁, E₂])) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.w868376
  have low := w902644 (p := p) (η := η) (l := l) j
  obtain ⟨T, -, ind⟩ := w264918 Unit (w644385.2 hE).1
  obtain ⟨B, hB, -⟩ := (w644385.2 hE).w503276 ind.symm
  obtain ⟨w264715, w224517, w523740, w768052, -, keep⟩ := w697326 (W := W) (w644385.2 hE) hB
  obtain ⟨V', w621595, w899990, w139056, w402734⟩ := w382571 (D := D) (η := η) (l := l) hE hγ
  obtain ⟨w482450, w252960, w618808⟩ := w626319 (D := D) (η := η) (l := l) hE hγ C s
  have w305471 : ∀ v ∈ C, w623087 (w075987 W (j + 1) ![E₁, E₂]) (w501155 q y E₁ E₂ v)
      (w474057 D η l γ E₁ E₂ v ⊞₂ ϱ • w685730 D η l j E₁ E₂) := fun v _ => by
    obtain ⟨u₁, w188269, -⟩ := w250976.1 (w418397 hE v).1
    obtain ⟨w₁, w₂, -⟩ := w250976.1 (w401204 v hE)
    obtain ⟨𝒦, w209780⟩ := w904035 D (w644385.2 (w401204 v hE))
    have := w816636 v hE hp (w935758 hγ) (w935758 (γ := 0) (w485894.const 0)) (hq.v062926 u₁) (hy.v062926 w188269)
      (w770535 _ u₁) (ny _ w188269)
    rw [w710790, w237137,
      (w625531 (γ' := ϱ • w108402 η l j) (w092216 hγ j) (fun i => (low i).smul ϱ) 0 w₁).1,
      (w625531 low low ϱ w₁).2.1, (w625531 low low ϱ w₂).2.1] at this
    rwa [w587468 hE v, w658576, ← w209780.flat.v084743 (x := w474057 D η l γ E₁ E₂ v) (w209780.w788873 (w092216 hγ j)).1
      (w209780.flat.smul ϱ _ (w209780.w788873 low).1) (w209780.flat.smul ϱ _ (w209780.w788873 low).2)]
  have cone := (w015067 W.mass w224517).cone
  have w403448 : ∀ v ∈ C, w560912.w746031 (w075987 W (j + 1) ![E₁, E₂]) w264715 (w474057 D η l γ E₁ E₂ v ⊞₂ ϱ • w685730 D η l j E₁ E₂) := by
    intro v _
    have pr : ∀ i, w704569 (v908891 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂)) fun ω α => w117678 p i (![E₁, E₂] α ω) :=
      fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
    have line : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, w485894 p (δ i)) → ∀ v, w901719 D _ δ (w644145 E₁ E₂ v) ∈
        {x | w560912.w746031 (w075987 W (j + 1) ![E₁, E₂]) w264715 x} := fun hδ v => cone.w381257 fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [w058945 _ _ _ hi]
      exact keep i hi _ ((w369288 D (w024589 hE hi) (hδ i) v).mono (pr i))
    refine cone.box _ (line (w092216 hγ j) v) _ (cone.smul _ _ ?_)
    rw [w587468 hE OnePoint.infty]
    refine cone.box _ (line low _) _ (cone.w381257 fun i hi => keep i (Finset.mem_range.1 hi) _ ?_)
    exact ((D.eqv _ (low i)).v062926 ((w250976.1 hE).1.comp (w898873 (Finset.mem_range.1 hi)))).mono
      fun _ _ e => congrFun e 0
  have eq : v812354 p C (fun v => w474057 D η l γ E₁ E₂ v ⊞₂ ϱ • w685730 D η l j E₁ E₂) s =
      w551518 D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • w685730 D η l j E₁ E₂ := by
    rw [w476190 w621595 fun v _ => (w402734 v).1, w482450]
  have sq : w225675 (w551518 D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • w685730 D η l j E₁ E₂) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * v489123 η) + ∫ μ, (w047797 C).choose μ (γ μ) ∂w099946 p := by
    have w775305 : w530770 (w551518 D η l j γ C E₁ E₂ s) (w685730 D η l j E₁ E₂) = 0 := by
      rw [← w482450, w044525, w494516 w621595 fun v _ => (w402734 v).1]
      exact Finset.sum_eq_zero fun v _ => (w402734 v).2
    rw [w909958, w659468, w775305, w618808, w889675, mul_pow, w519306 hE h, D.w288990 hp]
    push_cast
    ring
  obtain ⟨le, w040689⟩ := w690612 w224517 C w403448 w305471 s
  have w850112 := w028698 w224517 w403448 s
  rw [eq] at le w040689 w850112
  rw [← sq, w661912 (_ • _)]
  refine ⟨pow_le_pow_left₀ (w603083 _) le 2, fun ge h3 hs => ?_⟩
  have w186188 := w040689 ((sq_le_sq₀ (w603083 _) (w603083 _)).1 ge) h3 hs
  refine ⟨w186188, w186188.w252960 w224517 w850112 (w524001 w621595 w899990 w139056 w252960 (w482450 ▸ w028698 w621595 (fun v _ => (w402734 v).1) s) _).1
    fun u hu => ?_⟩
  exact (w112637 w224517 (w523740.imp_right w036615.w662836.w590214) (w768052.imp_right w036615.w662836.w590214) hu).imp_right And.left

end w357961.w080701
