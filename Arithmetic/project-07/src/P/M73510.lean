module

public import P.M63145
public import P.M26407
import P.M31879

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

abbrev w583508 (W : w630197 p) (j : ℕ) : Type := (w131897 → ZMod (p ^ j)) → W.M.F
def w532075 (W : w630197 p) (j : ℕ) : w583508 W j := fun E => w381257 (Finset.range j) fun i => w851296 W (v040221 p i ∘ E)
def w735784 (W : w630197 p) (j : ℕ) (B : w036615) : w583508 W j := fun E =>
  w381257 (Finset.range j) fun i => w851296 W (fun ω => (E ω).val / p ^ i) ⊞₂ B.v480196 W
def w901719 (D : v873289 W) (j : ℕ) (γ : ℕ → ℝ → ℝ≥0) : w583508 W j := fun E =>
  w381257 (Finset.range j) fun i => D.w173384 (γ i) (w117678 p i ∘ E)
abbrev w583508.up {j : ℕ} (n : ℕ) (x : w583508 W j) : w583508 W n := fun E => x (v040221 p j ∘ E)
def w419586 {j : ℕ} (G : w583508 W j) : w583508 W (j + 1) := fun L => w851296 W (w117678 p 0 ∘ L) ⊞₂ G (w467582 p j ∘ L)
variable (D : v873289 W) (η l : ℝ)
def w744239 (j : ℕ) : w583508 W j := w901719 D j fun _ => w609296 η l
def w688233 (j : ℕ) : w583508 W j := w901719 D j fun _ => 1 - w609296 η l
def w686899 (j : ℕ) : w583508 W (j + 1) := fun L => w688233 D η l j (w467582 p j ∘ L)
def w662315 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (i : ℕ) : ℝ → ℝ≥0 :=
  (if i < j then ϱ • w609296 η l else 0) + (if i = 0 then γ * (1 - w609296 η l) else 0) + if i = j then γ * w609296 η l else 0
def v201174 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : w583508 W (j + 1) := w901719 D (j + 1) (w662315 η l j ϱ γ)

structure w767388 (j : ℕ) (G : w583508 W j) : Prop where
  w228972 : w762319 G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, w369767 E → G (fun ω => β * E ω) = G E
  flat : Le G G
  w305471 : ∀ E, w369767 E → w623087 (w532075 W j E) (G E) (w744239 D η l j E)
  mass : ∀ E, w369767 E → w530770 (w851296 W E) (G E) = j * v489123 η
  w246753 : Le (G.up (j + 1)) (w419586 G)

variable {D η l} [W.IsDense]
set_option linter.unusedSectionVars false
open w368836
private theorem w211486 {i j : ℕ} (h : i ∈ Finset.range j) : Finset.range i ⊆ Finset.range j :=
  Finset.range_subset_range.2 (Finset.mem_range.1 h).le
omit [W.IsDense] in
private theorem w858387 {j i : ℕ} {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : w485894 p γ) : v050344 (w117678 p i ∘ E) (D.w173384 γ (w117678 p i ∘ E)) := (D.eqv γ hγ).v062926 (w143573 hE hi)
omit [W.IsDense] in
private theorem w806627 {j : ℕ} {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : v050344 E (w532075 W j E) :=
  (w140289 E).1.w381257 fun _ _ => (w866599 (hE.1.comp _)).mono (w733382 _ E)

theorem w802348 {j : ℕ} {B : w036615} {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) (hB : B.Is E) :
    w560912.w880964 (w532075 W j E) (w735784 W j B E) ∧ (w521195 (w532075 W j E) ∧ v050344 E (w532075 W j E)) ∧
      (w521195 (w735784 W j B E) ∧ B.w662836 (w735784 W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, w485894 p (γ i)) → w560912.w746031 (w532075 W j E) (w735784 W j B E) (w901719 D j γ E)) ∧
      ∀ y, B.w932892 W y → w560912.w746031 (w532075 W j E) (w735784 W j B E) y := by
  have w779923 := fun i (hi : i ∈ Finset.range j) => w650511 (W := W) hE hB (w211486 hi)
    (w788366 (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.v480196 W) (w807515 (Finset.mem_range.1 hi).le))
  obtain ⟨w224517, w252960, w350471, w990904⟩ := w666157 (Finset.range j) (fun i hi => (w779923 i hi).1)
    (fun i hi k hk => by
      obtain ⟨w224517, -, -, digit, neg, -⟩ := w779923 i hi
      have mem := fun s => w981935 hE (s := s) (w488738 w224517) fun a ha => digit a ha _ (w866599 (hE.1.comp _))
      rw [w788366 (Finset.mem_range.1 hk).le, w807515 (Finset.mem_range.1 hk).le]
      exact ⟨mem _ (w211486 hk), w478944.box w224517 (mem _ Finset.sdiff_subset) neg⟩)
    (fun i hi => (w779923 i hi).2.1) fun i hi => (w779923 i hi).2.2.1
  have w066619 : w560912.w880964 (w532075 W j E) (w735784 W j B E) := w224517
  refine ⟨w224517, ⟨w252960, w806627 hE⟩, ⟨w350471, (w607628 B).1.w381257 fun i _ => (w607628 B).1.box _ ?_ _ B.w208856.2⟩,
    fun γ hγ => (w066619.w584887 _).2 (w990904 _ fun i hi => ?_),
    fun y hy => (w066619.w584887 _).2 (w990904 _ fun i hi => (w779923 i hi).2.2.2.2.2 y hy)⟩
  · have fn := w733382 (fun x : ZMod (p ^ j) => x.val / p ^ i) E
    exact ((w866599 (hE.1.w966344 fn)).mono fn).on hB.ge
  · exact (w488738 (w779923 i hi).1).w381257 fun a ha => (w779923 i hi).2.2.2.1 a (Finset.mem_range.1 ha) _
      (w858387 hE (Finset.mem_range.1 ha) (hγ a))
theorem w077661 (j : ℕ) : Eqv (w532075 W j) := fun g E hE => by
  rw [w532075, w093033]
  exact w660159 fun i _ => w700113 g (hE.1.comp _)

private theorem w246462 {j : ℕ} {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w369767 (w117678 p 0 ∘ L) ∧ w369767 (w467582 p j ∘ L) ∧ Indep (w117678 p 0 ∘ L) (w467582 p j ∘ L) :=
  w250976.1 (w879404 hL (w660867 j))
private theorem w895673 {j : ℕ} (i : ℕ) (L : w131897 → ZMod (p ^ (j + 1))) :
    w117678 p i ∘ w467582 p j ∘ L = w117678 p (i + 1) ∘ L := funext fun _ => w935323 i j _
omit [W.IsDense] in
private theorem w101945 {i j : ℕ} (hi : i ≤ j) {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w851296 W (v040221 p (i + 1) ∘ L) = w851296 W (w117678 p 0 ∘ L) ⊞₂ w851296 W (v040221 p i ∘ w467582 p j ∘ L) := by
  rw [← (w878789 ((w246462 hL).2.2.mono (fun _ _ e => e) (w733382 _ _))).1]
  refine w715882 (fun _ _ e => (w925359 (by omega)).2 fun a ha => ?_) fun _ _ e => ?_
  · rcases a with _ | a
    · exact congrArg Prod.fst e
    · simpa only [Function.comp, w935323] using (w925359 hi).1 (congrArg Prod.snd e) a (by omega)
  · have e := (w925359 (by omega)).1 e
    exact Prod.ext (e 0 (by omega)) ((w925359 hi).2 fun a ha => by
      simpa only [Function.comp, w935323] using e (a + 1) (by omega))
omit [W.IsDense] in
private theorem w632034 {j : ℕ} {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w851296 W L = w851296 W (w117678 p 0 ∘ L) ⊞₂ w851296 W (w467582 p j ∘ L) := by
  simpa only [Function.comp_def, w517652] using w101945 (W := W) le_rfl hL

theorem w760382 {j : ℕ} {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w532075 W (j + 1) L = (j : ℝ≥0) • w851296 W (w117678 p 0 ∘ L) ⊞₂ w532075 W j (w467582 p j ∘ L) ∧
    w532075 W (j + 1) L = w532075 W j (v040221 p j ∘ L) ⊞₂ w851296 W (v040221 p j ∘ L) := by
  obtain ⟨𝒦, flat, digit⟩ := w669390 (W := W) hL
  have low : ∀ i < j + 1, w851296 W (v040221 p i ∘ L) ∈ 𝒦 := fun i hi =>
    w788366 (W := W) (E := L) hi.le ▸ w981935 hL (w734597 flat) digit (Finset.range_subset_range.2 hi.le)
  have high : ∀ i ∈ Finset.range j, w851296 W (v040221 p i ∘ w467582 p j ∘ L) ∈ 𝒦 := fun i hi => by
    rw [w788366 (Finset.mem_range.1 hi).le]
    exact w981935 (w246462 hL).2.1 (w734597 flat)
      (fun a ha => w895673 a L ▸ digit (a + 1) (by omega)) (w211486 hi)
  constructor
  · rw [w532075, w179350 flat low, w788366 (Nat.zero_le _), Finset.range_zero, w703353, w305512,
      w660159 fun i hi => w101945 (Finset.mem_range.1 hi).le hL,
      w761187 flat (fun _ _ => digit 0 (by omega)) high, w975095 flat (digit 0 (by omega)), Finset.card_range]
    rfl
  · rw [w532075, w447227 flat low]
    refine congrArg (· ⊞₂ _) (w660159 fun i hi => congrArg _ (funext fun ω => ?_))
    exact (w619936 (Finset.mem_range.1 hi).le j.le_succ _).symm

private theorem w376419 (D : v873289 W) {j : ℕ} {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ (∀ γ, w485894 p γ → ∀ i < j, D.w173384 γ (w117678 p i ∘ E) ∈ 𝒦) ∧ ∀ x ∈ 𝒦, w521195 x :=
  let ⟨𝒦, flat, mem, w252960, _⟩ := D.flat (w775807 hE)
  ⟨𝒦, flat, fun γ hγ i hi => mem γ ⟨i, hi⟩ hγ, fun x hx => (w252960 x hx).1⟩

theorem w309439 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, w485894 p (γ i)) : w762319 (w901719 D j γ) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · rw [w901719, w093033]
    exact w660159 fun i hi => D.eqv _ (h i) g _ (w143573 hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, flat, mem, w252960⟩ := w376419 D hE
    exact w252960 _ ((w734597 flat).w381257 fun i hi => mem _ (h i) i (Finset.mem_range.1 hi))
theorem w625531 {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, w485894 p (γ i)) (h' : ∀ i, w485894 p (γ' i)) (c : ℝ≥0)
    {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : w901719 D j (γ + γ') E = w901719 D j γ E ⊞₂ w901719 D j γ' E ∧
      w901719 D j (c • γ) E = c • w901719 D j γ E ∧
      w530770 (w901719 D j γ E) (w901719 D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := w376419 D hE
  have m := fun i (hi : i ∈ Finset.range j) => mem _ (h i) i (Finset.mem_range.1 hi)
  have m' := fun i (hi : i ∈ Finset.range j) => mem _ (h' i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) => w143573 hE (Finset.mem_range.1 hi)
  unfold w901719
  refine ⟨?_, ?_, ?_⟩
  · rw [← w761187 flat m m']
    exact w660159 fun i hi => D.add (h i) (h' i) (u i hi)
  · rw [w024786]
    exact w660159 fun i hi => D.smul (h i) (u i hi) c
  · rw [w862793 flat ((w734597 flat).w381257 m) m']
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [w044525, w862793 flat (m' i hi) m, Finset.sum_eq_single_of_mem i hi, w044525, D.w360990 (h i) (h' i) (u i hi)]
    intro k hk hki
    exact w145035 (w417161 hE (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hki.symm)
      ((D.w228972 (h' i)).w252960 _ (u i hi)) ((D.eqv _ (h' i)).v062926 (u i hi)) ((D.eqv _ (h k)).v062926 (u k hk))
theorem w918709 {j : ℕ} {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : w901719 D j (fun _ => 1) E = w851296 W E := by
  obtain ⟨𝒦, flat, digit⟩ := w669390 (W := W) hE
  rw [w982088, w066704 hE flat digit subset_rfl]
  exact w660159 fun i hi => D.one _ (w143573 hE (Finset.mem_range.1 hi))
theorem w540388 {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) {E : w131897 → ZMod (p ^ n)}
    (hE : w369767 E) : (w901719 D j γ).up n E = w901719 D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, flat, mem, -⟩ := w376419 D hE
  unfold w583508.up w901719
  beta_reduce
  rw [w060105 flat h (fun i hi => by rw [ite_eq_left hi]; exact mem _ (hγ i) i (hi.trans_le h))
    fun i hi hi' => by rw [ite_eq_right hi.not_gt, D.v665726 (w143573 hE hi')]]
  refine w660159 fun i hi => ?_
  rw [ite_eq_left (Finset.mem_range.1 hi)]
  exact congrArg _ (funext fun ω => w480008 (Finset.mem_range.1 hi) h _)
private theorem w359072 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) {L : w131897 → ZMod (p ^ (j + 1))}
    (hL : w369767 L) : w901719 D (j + 1) γ L =
      D.w173384 (γ 0) (w117678 p 0 ∘ L) ⊞₂ w901719 D j (fun i => γ (i + 1)) (w467582 p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := w376419 D hL
  unfold w901719
  simp only [w895673]
  exact w179350 flat fun i hi => mem _ (hγ i) i hi
theorem w611913 {j n : ℕ} (h : j ≤ n) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) {x x' : W.M.F}
    (hx : v050344 (v040221 p j ∘ E) x) (hx' : v050344 (v040221 p j ∘ E) x') (hn : w623087 (w532075 W j (v040221 p j ∘ E)) x x') :
    w623087 (w532075 W n E) x x' := by
  induction n, h using Nat.le_induction with
  | base => simpa only [Function.comp_def, w517652] using hn
  | succ n h ih =>
    have w745764 : w369767 (v040221 p n ∘ E) := hE.comp (w884073 n.le_succ)
    have e : v040221 p j ∘ E = v040221 p j ∘ v040221 p n ∘ E := funext fun ω => (w619936 h n.le_succ _).symm
    rw [e] at hx hx' hn
    obtain ⟨B, hB⟩ := w763413 w745764
    have w990904 : ∀ {y : W.M.F}, v050344 (v040221 p n ∘ E) y → w560912.w746031 (B.top W) (B.v480196 W) y := fun hy =>
      w036615.w626181 (hy.on hB.ge)
    rw [(w760382 hE).2, ← hB.top]
    exact w723075 (ih w745764 hx hx' hn) B.w224517 B.w224517 (w990904 (hx.mono (w733382 _ _))) (w990904 (w806627 w745764))
      (w990904 (hx'.mono (w733382 _ _))) (w990904 (w806627 w745764))
theorem w623087.w117678 {j : ℕ} {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, w485894 p (γ i)) {x : W.M.F} (h : w623087 (w532075 W j E) x (w901719 D j γ E)) :
    (∀ t : ℝ≥0, w521195 (x ⊞₂ t • w532075 W j E)) ∧ w523772 x := by
  obtain ⟨B, hB⟩ := w763413 hE
  obtain ⟨w224517, n, n', w990904, -⟩ := w802348 (D := D) hE hB
  refine ⟨w623087.w252960 w224517 (w990904 γ hγ) h ((w309439 hγ).w252960 E hE) fun q hq => ?_, ?_⟩
  · exact (w112637 w224517 ⟨n.1, n.2.w590214 hE.1⟩ ⟨n'.1, n'.2.w590214⟩ hq).imp_right And.left
  · obtain ⟨𝒦, flat, mem, -⟩ := w376419 D hE
    have sub := D.w997410 hp (w775807 hE) (fun i => γ i) fun i => hγ i
    rw [← w593050 flat fun i hi => mem _ (hγ i) i hi] at sub
    rw [w523772, h.v008408.1, h.v008408.2.1]
    exact sub

omit [Fact p.Prime] in
private theorem w955364 (η l μ : ℝ) : w609296 η l μ = 0 ∨ w609296 η l μ = 1 := by
  by_cases h : μ ∈ w247121 η l <;> simp [w609296, h]
private theorem w735187 : w485894 p 1 := w485894.const 1
private theorem w728609 (η l : ℝ) : w485894 p (1 - w609296 η l) := w735187.v121055 (w856684 (p := p) η l).1
private theorem w398757 (η l : ℝ) : w609296 η l + (1 - w609296 η l) = 1 :=
  funext fun μ => by rcases w955364 η l μ with h | h <;> simp [h]
theorem w935758 {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : w485894 p γ) (i : ℕ) : w485894 p (w662315 η l j ϱ γ i) := by
  have ite : ∀ (c : Prop) [Decidable c] {γ : ℝ → ℝ≥0}, w485894 p γ → w485894 p (if c then γ else 0) := fun c _ γ h => by
    split_ifs
    exacts [h, w485894.const 0]
  exact ((ite _ ((w856684 η l).smul ϱ)).add (ite _ (hγ.mul (w728609 η l)))).add
    (ite _ (hγ.mul (w856684 η l)))
private theorem w897326 (D : v873289 W) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨fin, supp, -⟩ := D.w550038
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from supp] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem v154376 (D : v873289 W) {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := w897326 D (hγ.mul hγ')
private theorem w926350 (j : ℕ) (ϱ w457498 : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (w662315 η l j ϱ γ i μ * w662315 η l j w457498 γ' i μ : ℝ) =
      ϱ * w457498 * (j * w609296 η l μ) + γ μ * γ' μ := by
  rcases w955364 η l μ with h | h
  · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun i _ hi => by simp [w662315, ite_apply, h, hi]]
    simp [w662315, ite_apply, h]
  · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ => (ϱ * w457498 : ℝ)) fun i hi => by
      simp [w662315, ite_apply, h, Finset.mem_range.1 hi, (Finset.mem_range.1 hi).ne]]
    simp [w662315, ite_apply, h, mul_comm]
omit [Fact p.Prime] in
private theorem w478944.v395425 (h : w478944 p η l) : 3 ≤ p := le_trans (by norm_num) h.w868376
theorem w797418 (h : w478944 p η l) {j : ℕ} {ϱ w457498 : ℝ≥0} {γ γ'} (hγ : w485894 p γ) (hγ' : w485894 p γ')
    {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) : w530770 (v201174 D η l j ϱ γ L) (v201174 D η l j w457498 γ' L) =
      ϱ * w457498 * (j * v489123 η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂w099946 p := by
  rw [v201174, v201174, (w625531 (w935758 hγ) (w935758 hγ') 0 hL).2.2, ← integral_finsetSum _ fun i _ =>
    v154376 D (w935758 hγ i) (w935758 hγ' i)]
  simp only [w926350]
  rw [integral_add (((w897326 D (w856684 η l)).const_mul _).const_mul _) (v154376 D hγ hγ'),
    integral_const_mul, integral_const_mul, D.w288990 h.v395425, h.w172837.1]

section w180501
variable {j : ℕ} {E : w131897 → ZMod (p ^ j)}
private theorem w124694 : w762319 (w744239 D η l j) := w309439 fun _ => w856684 η l
private theorem w826317 : w762319 (w688233 D η l j) := w309439 fun _ => w728609 η l
private theorem w745563 (hE : w369767 E) : w744239 D η l j E ⊞₂ w688233 D η l j E = w851296 W E := by
  rw [← w918709 (D := D) hE, ← w398757 η l]
  exact (w625531 (fun _ => w856684 η l) (fun _ => w728609 η l) 0 hE).1.symm
private theorem w674919 (hE : w369767 E) : w530770 (w744239 D η l j E) (w688233 D η l j E) = 0 := by
  rw [w744239, w688233, (w625531 (fun _ => w856684 η l) (fun _ => w728609 η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  rcases w955364 η l μ with h | h <;> simp [h]
private theorem w427984 (h : w478944 p η l) (hE : w369767 E) : w225675 (w744239 D η l j E) ^ 2 = j * v489123 η := by
  have sq : ∀ μ, (w609296 η l μ * w609296 η l μ : ℝ) = w609296 η l μ := fun μ => by
    rcases w955364 η l μ with h | h <;> simp [h]
  rw [← w206583, w744239, (w625531 (fun _ => w856684 η l) (fun _ => w856684 η l) 0 hE).2.2]
  simp [sq, D.w288990 h.v395425, h.w172837.1]
private theorem w012943 (hE : w369767 E) : w530770 (w851296 W E) (w688233 D η l j E) = w225675 (w688233 D η l j E) ^ 2 := by
  have compl := fun _ : ℕ => w728609 (p := p) η l
  rw [← w206583, ← w918709 (D := D) hE, w688233, (w625531 (fun _ => w735187) compl 0 hE).2.2,
    (w625531 compl compl 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun μ => ?_)
  rcases w955364 η l μ with h | h <;> simp [h]
end w180501

section F
variable {j : ℕ} {A A' : w583508 W j}
private theorem w422537 (hA : w762319 A) : w762319 (w419586 A) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := w246462 hL
  · rw [w419586, w497732, w700113 g e.1, hA.eqv g _ L₁]
    rfl
  · exact (w025576 ind (w386961 e.1) (w866599 e.1) (hA.eqv.v062926 L₁)).2 (hA.w252960 _ L₁)
omit [W.IsDense] in
private theorem w064650 {n : ℕ} (h : j ≤ n) (A : w583508 W j) : (w419586 A).up (n + 1) = w419586 (A.up n) := funext fun L => by
  have e₁ : w117678 p 0 ∘ v040221 p (j + 1) ∘ L = w117678 p 0 ∘ L := funext fun ω => w480008 (by omega) (by omega) _
  have e₂ : w467582 p j ∘ v040221 p (j + 1) ∘ L = v040221 p j ∘ w467582 p n ∘ L := funext fun ω => (w612643 h _).symm
  simp only [w583508.up, w419586, e₁, e₂]
private theorem w933912 {L L' : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 (v908891 L L')) {x y : W.M.F}
    (hx : v050344 (w467582 p j ∘ L) x) (hy : v050344 (w467582 p j ∘ L') y) :
    (w851296 W (w117678 p 0 ∘ L) ⊞₂ x) ⊞₂ (w851296 W (w117678 p 0 ∘ L') ⊞₂ y) = w851296 W (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    w851296 W (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) = (w851296 W (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) ⊞₂ x) ⊞₂ y ∧
    w369767 (v908891 (w467582 p j ∘ L) (w467582 p j ∘ L')) ∧
    Indep (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) (v908891 (w467582 p j ∘ L) (w467582 p j ∘ L')) := by
  have all : w369767 (v908891 (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) (v908891 (w467582 p j ∘ L) (w467582 p j ∘ L'))) :=
    (w879404 hL ((w660867 j).prodMap (w660867 j))).comp
      (w546029 (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨low, high, ind⟩ := w250976.1 all
  obtain ⟨e, e', w545244⟩ := w250976.1 low
  have hx := hx.mono (w918754 _ (w467582 p j ∘ L'))
  have hy := hy.mono (w240671 (w467582 p j ∘ L) _)
  refine ⟨?_, (w408906 ind (w386961 low.1) (w866599 low.1) hx hy).2, high, ind⟩
  rw [(w878789 w545244).1]
  exact (w986775 ind (w386961 e.1) (w386961 e'.1) ((w878789 (W := W) w545244).1 ▸ w386961 low.1)
    ((w866599 e.1).mono (w918754 _ _)) ((w866599 e'.1).mono (w240671 _ _)) hx hy).2.2
private theorem w958317 (hA : Eqv A) (hF : Le A (w851296 W)) (hA' : Eqv A') (h : Le A A') : Le (w419586 A) (w419586 A') := by
  intro L L' hL
  obtain ⟨κ, hκ⟩ := w055889 (p := p) j
  have hS := w082672 hL
  have high := fun {M : w131897 → ZMod (p ^ (j + 1))} (hM : w369767 (v908891 M L')) =>
    w250976.1 (w536229 hM (w628907 j) (w628907 j))
  have fix' := hA'.v062926 (high hL).2.1
  obtain ⟨s₁, s₂, -, -⟩ := w933912 hS (hA.v062926 (high hS).1) fix'
  obtain ⟨t₁, -, u, ind⟩ := w933912 hL (hA.v062926 (high hL).1) fix'
  have sum := (w250976.1 (w082672 u)).1
  have fn : w704569 (fun ω => (w467582 p j ∘ L) ω + (w467582 p j ∘ L') ω) (v908891 (w467582 p j ∘ L) (w467582 p j ∘ L')) :=
    w733382 (fun c : _ × _ => c.1 + c.2) _
  have low : w851296 W (v908891 (w117678 p 0 ∘ fun ω => L ω + L' ω) (w117678 p 0 ∘ L')) = w851296 W (v908891 (w117678 p 0 ∘ L) (w117678 p 0 ∘ L')) := by
    refine w715882 (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Prod.mk.injEq, Function.comp, w142077] at e ⊢
    exacts [⟨by rw [e.1, e.2], e.2⟩, ⟨add_right_cancel (e.2 ▸ e.1), e.2⟩]
  have carry := w411522 hA hF sum (ind.symm.mono fn fun _ _ e => e) fun c => κ c.1 c.2
  have loc := ind.1
  rw [w419586, w419586, w419586, s₁, s₂, t₁, low, ← h _ _ u, (w408906 ind (w386961 loc) (w866599 loc)
    ((hA.v062926 sum).mono fn) (fix'.mono (w240671 _ _))).2, ← carry]
  simp only [Function.comp_def, hκ]
end F

set_option linter.unusedVariables false in
theorem w081718 (h : w478944 p η l) : w767388 D η l 0 fun _ => 0 where
  w228972 := ⟨fun g _ _ => w834850 g, fun _ _ => w019281⟩
  unit _ _ _ := rfl
  flat _ _ _ := rfl
  w305471 _ _ := w922032 (t := 0) (congrArg (· ⊞₂ _) (w715694 _).symm)
  mass _ _ := by simp
  w246753 _ _ _ := rfl
namespace w767388
variable (h : w478944 p η l) {j : ℕ} {G : w583508 W j} (hG : w767388 D η l j G)
include h hG
theorem w803044 {E} (hE : w369767 E) : w225675 (G E) ^ 2 = j * v489123 η := by rw [(hG.w305471 E hE).v008408.2.1, w427984 h hE]
theorem v774571 {E} (hE : w369767 E) : G E ⊞₂ w688233 D η l j E = w851296 W E ∧ w530770 (G E) (w688233 D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := w763413 hE
  obtain ⟨w224517, -, -, w990904, -⟩ := w802348 (D := D) hE hB
  have le := w664046 (x := G E) w224517 (w990904 _ fun _ => w856684 η l) (w990904 _ fun _ => w728609 η l)
  change w530770 (G E) (w688233 D η l j E) ≤ w530770 (w744239 D η l j E) (w688233 D η l j E) + w831518 _ _ (w744239 D η l j E) * _ at le
  rw [hG.w305471 E hE, zero_mul, add_zero, w674919 hE] at le
  have top := w909958 (w744239 D η l j E) (w688233 D η l j E)
  rw [w745563 hE, w674919 hE, w427984 h hE] at top
  have sq := v758105 (w851296 W E) (G E ⊞₂ w688233 D η l j E)
  rw [w326123 hE (hG.w228972.eqv.v062926 hE) (w826317.eqv.v062926 hE), w909958, hG.w803044 h hE, hG.mass E hE, w012943 hE,
    top] at sq
  have nonneg := sq_nonneg (dist (w851296 W E) (G E ⊞₂ w688233 D η l j E))
  exact ⟨(dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))).symm, by linarith⟩
theorem w963061 : Le G (w851296 W) :=
  w995287 (w503721 hG.w228972 hG.w228972.eqv w826317.eqv hG.flat) (fun _ _ => rfl) fun _ hE => (hG.v774571 h hE).1
theorem w649889 {n : ℕ} (hn : j ≤ n) : w762319 (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (w851296 W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, w369767 E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, w369767 E → w530770 (w851296 W E) (G.up n E) = j * v489123 η) ∧
    ∀ E, w369767 E → w623087 (w532075 W n E) (G.up n E) (w901719 D n (fun i => if i < j then w609296 η l else 0) E) := by
  have low := fun {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) => hE.comp (w884073 hn)
  refine ⟨w598051 hG.w228972 (w884073 hn), w172352 hG.flat (w884073 hn) (w315292 hn), fun E E' hE => ?_,
    fun β E hE => ?_, fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨u, -, ind⟩ := w250976.1 hE
    have := w411522 hG.w228972.eqv (hG.w963061 h) (low u) (ind.mono (w733382 _ _) fun _ _ e => e) (v040221 p j)
    rw [w661912, w661912 (G.up n E)]
    simpa only [w583508.up, Function.comp_def, w315292 hn] using this
  · obtain ⟨β', hβ⟩ := w385424 hn β.isUnit
    simpa only [w583508.up, Function.comp_def, w574632 hn, hβ] using hG.unit β' _ (low hE)
  · obtain ⟨B, hB⟩ := w763413 hE
    obtain ⟨B₁, B₂, split, h₁, h₂⟩ := w097402 hE hB (Finset.range_subset_range.2 hn)
    obtain ⟨u, u', ind⟩ := w250976.1 (w261625 hE (Finset.range_subset_range.2 hn))
    have fix : v050344 (w697364 p (Finset.range j) E) (G.up n E) := (hG.w228972.eqv.v062926 (low hE)).mono
      (w800284 fun _ _ e => (w925359 hn).2 (by simpa using e))
    rw [← hB.top, split.w076362.1, h₁.top, h₂.top, w661912, w627729 ind.symm (w386961 u'.1) (w866599 u'.1)
      (w866599 u.1) fix, ← w788366 hn, hG.mass _ (low hE)]
  · rw [← w540388 hn (fun _ => w856684 η l) hE]
    exact w611913 hn hE (hG.w228972.eqv.v062926 (low hE)) (w124694.eqv.v062926 (low hE)) (hG.w305471 _ (low hE))
theorem w628497 : w762319 (w419586 G) := w422537 hG.w228972
theorem w427619 {L} (hL : w369767 L) : w419586 G L ⊞₂ w686899 D η l j L = w851296 W L := by
  obtain ⟨e, L₁, ind⟩ := w246462 hL
  rw [w419586, w686899, ← (w408906 ind (w386961 e.1) (w866599 e.1) (hG.w228972.eqv.v062926 L₁) (w826317.eqv.v062926 L₁)).2,
    (hG.v774571 h L₁).1, w632034 hL]
theorem w990956 {L} (hL : w369767 L) : w530770 (w851296 W L) (w419586 G L) = Real.log p + j * v489123 η ∧
    w225675 (w419586 G L) ^ 2 = Real.log p + j * v489123 η := by
  obtain ⟨e, L₁, ind⟩ := w246462 hL
  have prod := fun {y : W.M.F} (hy : v050344 (w467582 p j ∘ L) y) =>
    (w375557 ind (w386961 e.1) (w866599 e.1) hy (hG.w228972.eqv.v062926 L₁) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul, w761826 e.1, e.H, ZMod.card] at prod
  rw [w632034 hL, ← w206583, w419586, prod (w866599 L₁.1), prod (hG.w228972.eqv.v062926 L₁), hG.mass _ L₁, w206583,
    hG.w803044 h L₁]
  exact ⟨rfl, rfl⟩
theorem w665601 (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : w369767 L) : w419586 G (fun ω => β * L ω) = w419586 G L := by
  obtain ⟨e, L₁, ind⟩ := w246462 hL
  obtain ⟨κ, hκ⟩ := w632204 j (β : ZMod (p ^ (j + 1)))
  obtain ⟨β', hβ⟩ := w385424 j.le_succ β.isUnit
  obtain ⟨u, w545244⟩ := ind.symm.w381272 L₁ fun _ => β'.mulLeft
  have low : w851296 W (w117678 p 0 ∘ fun ω => (β : ZMod (p ^ (j + 1))) * L ω) = w851296 W (w117678 p 0 ∘ L) := by
    refine w715882 (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Function.comp, w197875] at e ⊢
    exacts [by rw [e], mul_left_cancel₀ ((w791363 _).1 β.isUnit) e]
  have carry := w411522 hG.w228972.eqv (hG.w963061 h) u w545244 κ
  rw [w419586, w419586, low, ← hG.unit β' _ L₁]
  simpa only [Function.comp_def, hκ, ← hβ, Units.mulLeft_apply] using carry
theorem w792557 : Le (w419586 G) (w419586 G) := w958317 hG.w228972.eqv (hG.w963061 h) hG.w228972.eqv hG.flat
theorem w310133 : Le (w419586 G) (w851296 W) :=
  w995287 (w958317 hG.w228972.eqv (hG.w963061 h) w401404 (hG.w963061 h)) (fun _ _ => rfl) fun _ hL => (w632034 hL).symm
theorem w167717 {L L' : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 (v908891 L L')) :
    w419586 G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' = w419586 G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨u, -, w211100⟩ := w250976.1 hL
  obtain ⟨e, L₁, ind⟩ := w246462 u
  have high := w536229 hL (w628907 j) (w884073 j.le_succ)
  obtain ⟨-, low, w545244⟩ := w250976.1 high
  have w163403 : Indep (w117678 p 0 ∘ L) (v908891 (w467582 p j ∘ L) (v040221 p j ∘ L')) :=
    ((w211100.symm.mono (w733382 (v040221 p j) L') (w733382 (fun x => (w117678 p 0 x, w467582 p j x)) L)).v084743 ind).2.mono
      (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have cancel := fun {y : W.M.F} hy => (w408906 (y := y) w163403 (w386961 e.1) (w866599 e.1) hy
    ((hG.w228972.eqv.v062926 low).mono (w240671 _ _))).2
  have shift : w419586 G (fun ω => L ω + p * L' ω) =
      w851296 W (w117678 p 0 ∘ L) ⊞₂ G fun ω => (w467582 p j ∘ L) ω + (v040221 p j ∘ L') ω := by
    simp only [w419586, Function.comp_def, ← w364590, w202074]
  rw [shift, w419586, w583508.up, ← cancel ((hG.w228972.eqv.v062926 L₁).mono (w918754 _ _)), ← hG.flat _ _ high,
    cancel ((hG.w228972.eqv.v062926 (w250976.1 (w082672 high)).1).mono (w733382 (fun c : _ × _ => c.1 + c.2) _))]
omit h hG in
private theorem w755476 : w762319 (w686899 D η l j) := w598051 w826317 (w628907 j)
theorem w351929 {L} (hL : w369767 L) : w530770 (w419586 G L) (G.up (j + 1) L) = j * v489123 η ∧
    w530770 (w686899 D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, w521195 (a • w419586 G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨w228972, flat, le, -, mass, -⟩ := hG.w649889 h j.le_succ
  have fix := (hG.w628497 h).eqv.v062926 hL
  have w986581 := (w755476 (D := D) (η := η) (l := l)).eqv.v062926 hL
  have h₂ := w504155 w228972 (ϱ := 1) (by simpa only [one_smul] using le) hL.1 (f := id) hL fix (w926649 hG.w246753 hL)
  rw [Function.id_comp, zero_mul, sub_zero, w583508.up, hG.w803044 h (hL.comp (w884073 j.le_succ))] at h₂
  have h₀ := w398690 w228972 flat hL (w986581.w982659 hL.1)
  have h₁ := w828581 (G.up (j + 1) L) (w419586 G L) (w686899 D η l j L)
  rw [hG.w427619 h hL, w044525 _ (w851296 W L), mass L hL] at h₁
  have e₁ : w530770 (G.up (j + 1) L) (w419586 G L) = j * v489123 η := by linarith
  have e₂ : w530770 (G.up (j + 1) L) (w686899 D η l j L) = 0 := by linarith
  refine ⟨(w044525 _ _).trans e₁, (w044525 _ _).trans e₂, fun a b => ?_⟩
  obtain ⟨B, hB⟩ := w763413 hL
  obtain ⟨w224517, w252960, on, w990904⟩ := v387518 ⟨(hG.w628497 h).w252960 L hL, fix.on hB.ge⟩ ⟨w755476.w252960 L hL, w986581.on hB.ge⟩
    ((hG.w427619 h hL).trans hB.top.symm)
  have w403448 := (w990904 _ ((w228972.eqv.v062926 hL).on hB.ge)).2 (by rw [hB.top, w044525, mass L hL, e₁, e₂, add_zero])
  rw [w661912]
  exact (w524001 w224517 ⟨(hG.w628497 h).w252960 L hL, fix.w590214 hL.1⟩ ⟨w252960, on.w590214⟩ ((w228972.w252960 L hL).smul b)
    ((w224517.w584887 _).2 (w478944.smul ((w224517.w584887 _).1 w403448) b)) a).1
theorem w955512 : w762319 (w686899 D η l j) := w755476
theorem w368337 {L} (hL : w369767 L) : w623087 (w532075 W (j + 1) L) (w419586 G L) (v201174 D η l j 1 1 L) ∧
    w623087 (w532075 W (j + 1) L) (G.up (j + 1) L) (v201174 D η l j 1 0 L) := by
  obtain ⟨e, L₁, ind⟩ := w246462 hL
  constructor
  · have first : w662315 η l j 1 1 0 = 1 := by
      refine Eq.trans ?_ (w398757 η l)
      rcases j with _ | j <;> simp [w662315, add_comm]
    have w433116 : w901719 D j (fun i => w662315 η l j 1 1 (i + 1)) (w467582 p j ∘ L) = w744239 D η l j (w467582 p j ∘ L) := by
      refine w660159 fun i hi => congrArg (D.w173384 · _) ?_
      rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hi)).lt_or_eq with hj | hj
      · simp [w662315, hj, hj.ne]
      · simp [w662315, ← hj]
    rw [v201174, w359072 (w935758 w735187) hL, first, w433116, D.one _ e, (w760382 hL).1]
    exact w433596 ind (w386961 e.1) (w866599 e.1) (w806627 L₁) (hG.w228972.eqv.v062926 L₁) (w124694.eqv.v062926 L₁) j
      (hG.w305471 _ L₁)
  · have w740982 : w662315 η l j 1 0 = fun i => if i < j then w609296 η l else 0 := funext fun i => by simp [w662315]
    rw [v201174, w740982]
    exact (hG.w649889 h j.le_succ).2.2.2.2.2 L hL
set_option linter.unusedVariables false in
theorem w497475 {G' : w583508 W (j + 1)} (hG' : w762319 G') (hF : Le G' (w851296 W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (w419586 G)) : Le (G'.up (j + 2)) (w419586 G') := by
  obtain ⟨w228972, -, le, -⟩ := hG.w649889 h j.le_succ
  have up : Le (G'.up (j + 2)) ((w419586 G).up (j + 2)) :=
    w172352 h₂ (w884073 (j + 1).le_succ) (w315292 (j + 1).le_succ)
  rw [w064650 j.le_succ] at up
  exact Le.trans (hG'.eqv.comp (w884073 (j + 1).le_succ)) (w422537 w228972) (w422537 hG').eqv up
    (w958317 w228972.eqv le hG'.eqv h₁)
end w767388

end w357961.w080701
